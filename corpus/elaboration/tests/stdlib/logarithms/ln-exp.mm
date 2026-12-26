$( tests/stdlib/logarithms/ln-exp, elaborated from tests/stdlib/logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.logarithms.ln-exp $p |- ( A e. RR -> ( log ` ( exp ` A ) ) = A ) $=
    ( cr wcel cc0 ce cfv clt wbr clog wceq id efgt0 syl relogef jca simprd ) ABCZDAEFZGHZRIFZAJZQSUAQQSQKZALMQQUAUBANMOP $.
$}
