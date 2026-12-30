$( tests/elaborator/a-claims-letter-already-introduced/a-square-of-every-number, elaborated from tests/elaborator/a-claims-letter-already-introduced.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.a-claims-letter-already-introduced.a-square-of-every-number $p |- ( A e. CC -> A. x e. RR 0 <_ ( x ^ 2 ) ) $=
    ( cc wcel cc0 cv c2 cexp co cle wbr cr wa simpr sqge0 syl ralrimiva ) BCDZEAFZGHIZJKZALRSLDZMUBUARUBNSOPQ $.
$}
