open System
open System.IO

type Expr =
    | Int of int
    | Bool of bool
    | Nil
    | Var of string
    | Lambda of string list * Expr
    | Let of string * Expr * Expr
    | LetRec of string * string list * Expr * Expr
    | If of Expr * Expr * Expr
    | Do of Expr list
    | Apply of Expr * Expr list

module ResultEx =
    let traverseList f items =
        let rec loop acc rest =
            match rest with
            | [] -> Ok (List.rev acc)
            | item :: tail ->
                match f item with
                | Ok value -> loop (value :: acc) tail
                | Error err -> Error err

        loop [] items

module Parser =
    type Token =
        | OpenParen
        | CloseParen
        | Symbol of string

    type SExpr =
        | SAtom of string
        | SList of SExpr list

    let private isDelimiter ch =
        Char.IsWhiteSpace ch || ch = '(' || ch = ')' || ch = ';'

    let private tokenize (source: string) =
        let length = source.Length

        let rec skipComment index =
            if index >= length || source[index] = '\n' then
                index
            else
                skipComment (index + 1)

        let rec readSymbol index =
            if index < length && not (isDelimiter source[index]) then
                readSymbol (index + 1)
            else
                index

        let rec loop index tokens =
            if index >= length then
                List.rev tokens
            else
                match source[index] with
                | ch when Char.IsWhiteSpace ch -> loop (index + 1) tokens
                | ';' -> loop (skipComment (index + 1)) tokens
                | '(' -> loop (index + 1) (OpenParen :: tokens)
                | ')' -> loop (index + 1) (CloseParen :: tokens)
                | _ ->
                    let stop = readSymbol index
                    let symbol = source.Substring(index, stop - index)
                    loop stop (Symbol symbol :: tokens)

        loop 0 []

    let rec private parseOne tokens =
        match tokens with
        | [] -> Error "Unexpected end of input."
        | Symbol atom :: rest -> Ok (SAtom atom, rest)
        | OpenParen :: rest ->
            let rec collect acc remaining =
                match remaining with
                | [] -> Error "Missing closing ')'."
                | CloseParen :: tail -> Ok (SList(List.rev acc), tail)
                | _ ->
                    match parseOne remaining with
                    | Ok (node, tail) -> collect (node :: acc) tail
                    | Error err -> Error err

            collect [] rest
        | CloseParen :: _ -> Error "Unexpected ')'."

    let private parseAll tokens =
        let rec loop acc remaining =
            match remaining with
            | [] -> Ok (List.rev acc)
            | _ ->
                match parseOne remaining with
                | Ok (node, tail) -> loop (node :: acc) tail
                | Error err -> Error err

        loop [] tokens

    let private parseParameters nodes =
        let parseName node =
            match node with
            | SAtom name -> Ok name
            | _ -> Error "Function parameters must be plain names."

        ResultEx.traverseList parseName nodes

    let rec private lower node =
        match node with
        | SAtom "true" -> Ok (Bool true)
        | SAtom "false" -> Ok (Bool false)
        | SAtom "nil" -> Ok Nil
        | SAtom atom ->
            match Int32.TryParse atom with
            | true, value -> Ok (Int value)
            | _ -> Ok (Var atom)
        | SList [] -> Error "Empty form is not allowed."
        | SList [ SAtom "fun"; SList parameters; body ] ->
            match parseParameters parameters, lower body with
            | Ok names, Ok loweredBody -> Ok (Lambda(names, loweredBody))
            | Error err, _ -> Error err
            | _, Error err -> Error err
        | SList [ SAtom "let"; SAtom name; valueExpr; body ] ->
            match lower valueExpr, lower body with
            | Ok loweredValue, Ok loweredBody -> Ok (Let(name, loweredValue, loweredBody))
            | Error err, _ -> Error err
            | _, Error err -> Error err
        | SList [ SAtom "letrec"; SAtom name; SList parameters; fnBody; body ] ->
            match parseParameters parameters, lower fnBody, lower body with
            | Ok names, Ok loweredFnBody, Ok loweredBody -> Ok (LetRec(name, names, loweredFnBody, loweredBody))
            | Error err, _, _ -> Error err
            | _, Error err, _ -> Error err
            | _, _, Error err -> Error err
        | SList [ SAtom "if"; condition; whenTrue; whenFalse ] ->
            match lower condition, lower whenTrue, lower whenFalse with
            | Ok loweredCondition, Ok loweredWhenTrue, Ok loweredWhenFalse ->
                Ok (If(loweredCondition, loweredWhenTrue, loweredWhenFalse))
            | Error err, _, _ -> Error err
            | _, Error err, _ -> Error err
            | _, _, Error err -> Error err
        | SList (SAtom "do" :: expressions) ->
            if List.isEmpty expressions then
                Error "`do` expects at least one expression."
            else
                ResultEx.traverseList lower expressions |> Result.map Do
        | SList (head :: tail) ->
            match lower head, ResultEx.traverseList lower tail with
            | Ok loweredHead, Ok loweredTail -> Ok (Apply(loweredHead, loweredTail))
            | Error err, _ -> Error err
            | _, Error err -> Error err

    let parse (source: string) =
        let tokens = tokenize source

        match parseAll tokens with
        | Error err -> Error err
        | Ok [] -> Error "Source is empty."
        | Ok nodes ->
            match ResultEx.traverseList lower nodes with
            | Error err -> Error err
            | Ok [ expression ] -> Ok expression
            | Ok expressions -> Ok (Do expressions)

type Value =
    | VInt of int
    | VBool of bool
    | VList of Value list
    | VClosure of string list * Expr * Env
    | VBuiltin of string * (Value list -> Result<Value, string>)
    | VUnit
and Env = Map<string, Value ref>

module Interpreter =
    let rec formatValue value =
        match value with
        | VInt number -> string number
        | VBool true -> "true"
        | VBool false -> "false"
        | VList items ->
            items
            |> List.map formatValue
            |> String.concat " "
            |> sprintf "[%s]"
        | VClosure _ -> "<closure>"
        | VBuiltin(name, _) -> $"<builtin:{name}>"
        | VUnit -> "()"

    let rec private valueEquals left right =
        match left, right with
        | VInt a, VInt b -> a = b
        | VBool a, VBool b -> a = b
        | VList xs, VList ys ->
            List.length xs = List.length ys && List.forall2 valueEquals xs ys
        | VUnit, VUnit -> true
        | _ -> false

    let private bindValue (env: Env) name value : Env =
        env.Add(name, ref value)

    let private lookup (env: Env) name : Result<Value, string> =
        match Map.tryFind name env with
        | Some cell -> Ok cell.Value
        | None -> Error $"Unknown name: {name}"

    let private expectInt name value =
        match value with
        | VInt number -> Ok number
        | other -> Error $"{name} expected an integer, got {formatValue other}"

    let private expectBool name value =
        match value with
        | VBool flag -> Ok flag
        | other -> Error $"{name} expected a boolean, got {formatValue other}"

    let private expectList name value =
        match value with
        | VList items -> Ok items
        | other -> Error $"{name} expected a list, got {formatValue other}"

    let private unary name action args =
        match args with
        | [ value ] -> action value
        | _ -> Error $"{name} expects 1 argument, got {List.length args}"

    let private binary name action args =
        match args with
        | [ left; right ] -> action left right
        | _ -> Error $"{name} expects 2 arguments, got {List.length args}"

    let rec private applyValue (fnValue: Value) (argValues: Value list) : Result<Value, string> =
        match fnValue with
        | VClosure(parameters, body, closureEnv) ->
            if List.length parameters <> List.length argValues then
                Error $"Function expected {List.length parameters} arguments, got {List.length argValues}"
            else
                let nextEnv =
                    List.zip parameters argValues
                    |> List.fold (fun state (name, value) -> bindValue state name value) closureEnv

                eval nextEnv body
        | VBuiltin(_, implementation) -> implementation argValues
        | other -> Error $"Trying to call a non-function: {formatValue other}"

    and private evalMany (env: Env) expressions =
        ResultEx.traverseList (eval env) expressions

    and private eval (env: Env) expression : Result<Value, string> =
        match expression with
        | Int number -> Ok (VInt number)
        | Bool flag -> Ok (VBool flag)
        | Nil -> Ok (VList [])
        | Var name -> lookup env name
        | Lambda(parameters, body) -> Ok (VClosure(parameters, body, env))
        | Let(name, valueExpr, body) ->
            match eval env valueExpr with
            | Ok value -> eval (bindValue env name value) body
            | Error err -> Error err
        | LetRec(name, parameters, fnBody, body) ->
            let cell = ref VUnit
            let recursiveEnv = env.Add(name, cell)
            cell.Value <- VClosure(parameters, fnBody, recursiveEnv)
            eval recursiveEnv body
        | If(condition, whenTrue, whenFalse) ->
            match eval env condition with
            | Ok (VBool true) -> eval env whenTrue
            | Ok (VBool false) -> eval env whenFalse
            | Ok other -> Error $"`if` expected a boolean, got {formatValue other}"
            | Error err -> Error err
        | Do expressions ->
            let rec run remaining =
                match remaining with
                | [] -> Ok VUnit
                | [ last ] -> eval env last
                | next :: tail ->
                    match eval env next with
                    | Ok _ -> run tail
                    | Error err -> Error err

            run expressions
        | Apply(fnExpr, argExprs) ->
            match eval env fnExpr, evalMany env argExprs with
            | Ok fnValue, Ok argValues -> applyValue fnValue argValues
            | Error err, _ -> Error err
            | _, Error err -> Error err

    let private prelude () =
        let intBinary name operation args =
            binary name
                (fun left right ->
                    match expectInt name left, expectInt name right with
                    | Ok a, Ok b -> Ok (VInt(operation a b))
                    | Error err, _ -> Error err
                    | _, Error err -> Error err)
                args

        let intCompare name operation args =
            binary name
                (fun left right ->
                    match expectInt name left, expectInt name right with
                    | Ok a, Ok b -> Ok (VBool(operation a b))
                    | Error err, _ -> Error err
                    | _, Error err -> Error err)
                args

        let boolBinary name operation args =
            binary name
                (fun left right ->
                    match expectBool name left, expectBool name right with
                    | Ok a, Ok b -> Ok (VBool(operation a b))
                    | Error err, _ -> Error err
                    | _, Error err -> Error err)
                args

        let division args =
            binary "/"
                (fun left right ->
                    match expectInt "/" left, expectInt "/" right with
                    | Ok _, Ok 0 -> Error "Division by zero."
                    | Ok a, Ok b -> Ok (VInt(a / b))
                    | Error err, _ -> Error err
                    | _, Error err -> Error err)
                args

        let modulo args =
            binary "%"
                (fun left right ->
                    match expectInt "%" left, expectInt "%" right with
                    | Ok _, Ok 0 -> Error "Modulo by zero."
                    | Ok a, Ok b -> Ok (VInt(a % b))
                    | Error err, _ -> Error err
                    | _, Error err -> Error err)
                args

        let equals args =
            binary "=" (fun left right -> Ok (VBool(valueEquals left right))) args

        let listBuiltin args = Ok (VList args)

        let consBuiltin args =
            binary "cons"
                (fun head tail ->
                    match tail with
                    | VList items -> Ok (VList(head :: items))
                    | other -> Error $"cons expected a list as the second argument, got {formatValue other}")
                args

        let headBuiltin args =
            unary "head"
                (fun value ->
                    match value with
                    | VList (head :: _) -> Ok head
                    | VList [] -> Error "head cannot read an empty list."
                    | other -> Error $"head expected a list, got {formatValue other}")
                args

        let tailBuiltin args =
            unary "tail"
                (fun value ->
                    match value with
                    | VList (_ :: tail) -> Ok (VList tail)
                    | VList [] -> Error "tail cannot read an empty list."
                    | other -> Error $"tail expected a list, got {formatValue other}")
                args

        let isEmptyBuiltin args =
            unary "is-empty"
                (fun value ->
                    match expectList "is-empty" value with
                    | Ok items -> Ok (VBool(List.isEmpty items))
                    | Error err -> Error err)
                args

        let lengthBuiltin args =
            unary "length"
                (fun value ->
                    match expectList "length" value with
                    | Ok items -> Ok (VInt(List.length items))
                    | Error err -> Error err)
                args

        let rangeBuiltin args =
            binary "range"
                (fun startValue finishValue ->
                    match expectInt "range" startValue, expectInt "range" finishValue with
                    | Ok startNumber, Ok finishNumber ->
                        let items =
                            if startNumber <= finishNumber then
                                [ startNumber .. finishNumber ]
                            else
                                [ startNumber .. -1 .. finishNumber ]

                        items |> List.map VInt |> VList |> Ok
                    | Error err, _ -> Error err
                    | _, Error err -> Error err)
                args

        let mapBuiltin args =
            match args with
            | [ fnValue; VList items ] ->
                let rec loop acc remaining =
                    match remaining with
                    | [] -> Ok (VList(List.rev acc))
                    | item :: tail ->
                        match applyValue fnValue [ item ] with
                        | Ok mapped -> loop (mapped :: acc) tail
                        | Error err -> Error err

                loop [] items
            | [ _; other ] -> Error $"map expected a list as the second argument, got {formatValue other}"
            | _ -> Error $"map expects 2 arguments, got {List.length args}"

        let foldBuiltin args =
            match args with
            | [ fnValue; initialState; VList items ] ->
                let rec loop state remaining =
                    match remaining with
                    | [] -> Ok state
                    | item :: tail ->
                        match applyValue fnValue [ state; item ] with
                        | Ok nextState -> loop nextState tail
                        | Error err -> Error err

                loop initialState items
            | [ _; _; other ] -> Error $"fold expected a list as the third argument, got {formatValue other}"
            | _ -> Error $"fold expects 3 arguments, got {List.length args}"

        let notBuiltin args =
            unary "not"
                (fun value ->
                    match expectBool "not" value with
                    | Ok flag -> Ok (VBool(not flag))
                    | Error err -> Error err)
                args

        let printBuiltin args =
            unary "print"
                (fun value ->
                    printfn "%s" (formatValue value)
                    Ok VUnit)
                args

        let pipeBuiltin args =
            match args with
            | [] -> Error "|> expects at least 1 argument."
            | startValue :: functions ->
                let rec loop current remaining =
                    match remaining with
                    | [] -> Ok current
                    | fnValue :: tail ->
                        match applyValue fnValue [ current ] with
                        | Ok next -> loop next tail
                        | Error err -> Error err

                loop startValue functions

        let builtin name implementation =
            name, ref (VBuiltin(name, implementation))

        [
            builtin "+" (intBinary "+" (+))
            builtin "-" (intBinary "-" (-))
            builtin "*" (intBinary "*" (*))
            builtin "/" division
            builtin "%" modulo
            builtin "=" equals
            builtin "<" (intCompare "<" (<))
            builtin "<=" (intCompare "<=" (<=))
            builtin ">" (intCompare ">" (>))
            builtin ">=" (intCompare ">=" (>=))
            builtin "and" (boolBinary "and" (&&))
            builtin "or" (boolBinary "or" (||))
            builtin "not" notBuiltin
            builtin "list" listBuiltin
            builtin "cons" consBuiltin
            builtin "head" headBuiltin
            builtin "tail" tailBuiltin
            builtin "is-empty" isEmptyBuiltin
            builtin "length" lengthBuiltin
            builtin "range" rangeBuiltin
            builtin "map" mapBuiltin
            builtin "fold" foldBuiltin
            builtin "print" printBuiltin
            builtin "|>" pipeBuiltin
        ]
        |> Map.ofList

    let run source =
        Parser.parse source |> Result.bind (eval (prelude ()))

[<EntryPoint>]
let main argv =
    match argv with
    | [| filePath |] ->
        try
            let fullPath = Path.GetFullPath filePath

            if not (File.Exists fullPath) then
                eprintfn "File not found: %s" fullPath
                1
            else
                let source = File.ReadAllText fullPath

                match Interpreter.run source with
                | Ok VUnit -> 0
                | Ok value ->
                    printfn "%s" (Interpreter.formatValue value)
                    0
                | Error err ->
                    eprintfn "Error: %s" err
                    1
        with ex ->
            eprintfn "Fatal: %s" ex.Message
            1
    | _ ->
        eprintfn "Usage: dotnet run --project .\\src\\Iskra\\Iskra.fsproj -- .\\examples\\factorial.isk"
        1
