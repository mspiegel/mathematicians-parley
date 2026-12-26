$( tests/elaborator/a-part-counted-said-back/a-part-with-a-size, elaborated from tests/elaborator/a-part-counted-said-back.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  tests.elaborator.a-part-counted-said-back.a-part-with-a-size $p |- ( ( A e. _V /\ E. m e. ~P A 1 <_ ( # ` m ) ) -> E. m e. ~P A 1 <_ ( # ` m ) ) $=
    ( cvv wcel c1 cv chash cfv cle wbr cpw wrex simpr ) ACDEBFGHIJBAKLM $.
$}
