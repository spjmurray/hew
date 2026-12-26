# hew — grammar

The concrete syntax, as the parser accepts it. EBNF: `|` alternation,
`[x]` optional, `{x}` zero or more, `"x"` literal.

This is a **specification of the surface only.** What a well-formed
program *means*, and what the checker demands of it, is in `DESIGN.md`;
most of what makes a hew program legal is not expressible here. The
grammar is deliberately boring, and the interesting rules are all static
checks — which is the design, not an omission.

`tests/run_tests.py` asserts that every keyword, operator and node type in
this document matches the parser, so the two cannot drift silently.

## Lexical

```ebnf
token       = ws | comment | float | int | string | name | keyword | op
ws          = ( " " | "\t" | "\r" | "\n" )+
comment     = "//" { any - "\n" }
int         = digit { digit | "_" }
float       = int "." int                 (* lexed, then REFUSED: see below *)
string      = '"' { any - '"' | "\\" any } '"'
name        = ( letter | "_" ) { letter | digit | "_" }
digit       = "0".."9"
letter      = "A".."Z" | "a".."z"
```

A **decimal literal is lexed and then refused.** hew has no float type,
for reasons in `DESIGN.md` §14: floating-point addition is not
associative, `NaN` breaks trichotomy so ordinary refinements stop
holding, and a solver's floating-point theory is far slower than the
arithmetic hew's obligations are confined to. Recognising the token
matters because `0.5` previously lexed as `0`, `.`, `5` and parsed as a
field access on an integer, silently. A sequence the lexer does not model
must not be reinterpreted as one it does.

### Keywords

```
all      any      assume   because   budget    count     decreases
discharged_by     effect   else      ensures   fact      fails
fn       if       in       invariant lemmas    let       linear
match    mut      one      raise     refutes   requires  return
the      true     false    type      uses      when      where
together while    with     within
```

### Operators, loosest to tightest

| level | operators |
|---|---|
| 1 | `==>` (implication) |
| 2 | `\|\|` |
| 3 | `&&` |
| 4 | `==` `!=` `<` `>` `<=` `>=` `in` |
| 5 | `\|` |
| 6 | `^` |
| 7 | `&` |
| 8 | `+` `-` |
| 9 | `*` `/` `%` |

Prefix `!` and `-`. Postfix `.` (field), `[]` (index), `(...)` (call).
There is no `?`: it was deleted when error rows became checked at every
call, marked or not, so it said nothing the call did not already say.

## Declarations

```ebnf
program     = { decl }
decl        = use-decl | type-decl | fn-decl | effect-decl

use-decl    = "use" name "{" import { "," import } "}"
import      = name [ "as" name ]

type-decl   = [ "linear" ] "type" name "=" type-body
              [ "discharged_by" name ] [ "where" expr { "," expr } ]
type-body   = "{" field-list "}"                     (* record *)
            | "|" variant { "|" variant }            (* sum *)
            | type-ref                               (* alias *)
variant     = name [ "(" type-ref { "," type-ref } ")" ]
field-list  = [ field { "," field } [ "," ] ]
field       = name ":" type-ref

type-ref    = [ "&" [ "mut" ] ] name [ "<" type-ref { "," type-ref } ">" ]

effect-decl = "effect" name "{" { effect-op [ "," ] } "}"
effect-op   = name "(" field-list ")" [ "->" type-ref ]
              { "requires" expr { "," expr } }

fn-decl     = ( "fn" | "fact" ) name "(" field-list ")" "->" type-ref
              { clause } [ block ]
clause      = "requires"  expr { "," expr }
            | "ensures"   expr { "," expr }
            | "decreases" expr
            | "uses"      "{" [ op-name { "," op-name } ] "}"
            | "fails"     "{" [ variant-spec { "," variant-spec } ] "}"
            | "budget"    int
            | "lemmas"    "{" [ name { "," name } ] "}"
op-name     = name { "." name }
variant-spec = name [ "{" field-list "}" ] [ "when" expr ]
```

Three things the grammar states and the checker enforces:

- **Clauses come in the order above.** Out of order or duplicated is a
  parse error. One canonical form per meaning.
- **A `fact` declares `ensures` and nothing else**, and must have a body.
  Each refused clause is refused with its reason.
- **A `fn` with no body is host-provided** — the trusted surface, written
  in the source where a reader can find it.

## Statements and expressions

```ebnf
block       = "{" { ( stmt | together | hold | serve ) [ ";" ] } "}"
together    = "together" "{" task { "," task } [ "," ] "}"
task        = name "=" expr [ "else" block ]
hold        = "hold" "{" name "=" expr { "," name "=" expr } [ "," ] "}"
                                           (* `hold` is a name anywhere else *)
serve       = "serve" expr block "else" block
                                           (* and so is `serve` *)
stmt        = "let" name "=" expr [ "else" arms ]
            | "return" expr                (* only as the last thing done *)
            | "raise" raise-tail
            | while-stmt
            | expr [ "=" expr ]            (* assignment *)
            | expr "else" arms             (* boundary translation *)

while-stmt  = "while" expr { "invariant" expr { "," expr }
                           | "decreases" expr } block

arms        = "{" { name [ binds ] "=>" expr [ "," ] } "}"
binds       = "{" name { "," name } "}" | "(" name { "," name } ")"

expr        = binary
binary      = unary { binop unary }        (* by the table above *)
unary       = [ "!" | "-" ] postfix
postfix     = primary { "." name | "[" expr "]" | "(" [ args ] ")" }
args        = expr { "," expr }

primary     = quantifier | match-expr | if-expr | within-expr
            | raise-expr | int | string | "true" | "false"
            | "(" expr ")" | block | list-lit | record-lit | name
quantifier  = ( "all" | "any" | "one" | "the" | "count" )
              name ( "in" quant-src | ":" type-ref ) "::" expr
quant-src   = expr [ ".." expr ]           (* a collection, or a range *)
match-expr  = "match" expr arms
if-expr     = "if" expr block [ "else" ( block | expr ) ]
within-expr = "within" expr block "else" block
raise-expr  = "raise" name [ "{" name ":" expr { "," name ":" expr } "}" ]
list-lit    = "[" [ expr { "," expr } ] "]"
record-lit  = Name "{" [ name ":" expr { "," name ":" expr } ] "}"
```

Two ambiguities the grammar resolves, both found by writing programs
rather than by reasoning:

- **`::` separates a quantifier from its predicate**, not `.`, which was
  ambiguous with field access. The parser found that, not the design.
- **A record literal is not allowed in condition position** — the
  scrutinee of `match`, or the condition of `if` or `while` — without
  parentheses, because `if x == Conflict {` otherwise reads `Conflict {`
  as the start of a record. Rust's rule, for Rust's reason.

A field name may not be a number: `x.5` is a parse error, which is the
other half of refusing `0.5`.

**A range is half-open.** `lo .. hi` is the integers from `lo` up to but
NOT including `hi`, so `all i in 0 .. len(xs)` covers every element and
`all i in 2 .. n` stops one short of `n`. It exists because quantifying
over a collection's elements says nothing about where a value sits, and
the ordering property of an array-backed structure is a claim about
positions. Only `all` and `any` take a range.

**There is no arrow type, no lambda and no function value**, and that is
a decision rather than an omission (`DESIGN.md` §14). Every call's callee
is known statically, which is what makes the effect row strictly more
informative than reading the body — the one property the execution model
has tested positive on. A combinator is written out per row it accepts.

## What this grammar does not say

Everything that matters. A program is legal only if it also satisfies the
static rules in `DESIGN.md`:

| | |
|---|---|
| types | every type written and checked; no holes, no `any` |
| effect rows | a call's effects are in the caller's row |
| error rows | a call's failures are declared or handled, at **every** call |
| specifications | an allow-list of total, pure constructs; may call a `fact`, never a `fn` |
| termination | every back-edge — loop or recursive call — names a measure |
| imports | every imported name exists, no two bind the same local name, and what another module declares is not used without importing it |
| interruptibility | anything reaching a back-edge declares `clock.deadline` |
| linearity | a linear value is consumed exactly once, on every path |
| cycles | no cycle through a specification |
