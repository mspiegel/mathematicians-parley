$( tests/stdlib/logarithms/exp-positive, elaborated from tests/stdlib/logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.logarithms.exp-positive $p |- ( A e. RR -> 0 < ( exp ` A ) ) $=
    ( cr wcel cc0 ce cfv clt wbr id efgt0 syl ) ABCZLDAEFGHLIAJK $.
$}
