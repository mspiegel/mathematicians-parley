$( tests/stdlib/sets/product-set-members, elaborated from tests/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d x y $.
  $d A x y $.
  tests.stdlib.sets.product-set-members $p |- ( A e. ( ZZ X. ZZ ) -> E. x e. ZZ E. y e. ZZ A = <. x , y >. ) $=
    ( cz cxp wcel cv cop wceq wrex id elxp2 sylib ) CDDEZFZOCAGBGHIBDJADJOKABCDDLM $.
$}
