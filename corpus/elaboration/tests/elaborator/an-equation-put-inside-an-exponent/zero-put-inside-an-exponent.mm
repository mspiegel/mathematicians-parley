$( tests/elaborator/an-equation-put-inside-an-exponent/zero-put-inside-an-exponent, elaborated from tests/elaborator/an-equation-put-inside-an-exponent.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-equation-put-inside-an-exponent.zero-put-inside-an-exponent $p |- ( ( ( ( A e. NN0 /\ B e. NN0 ) /\ A = 0 ) /\ ( -u 1 ^ ( 0 x. B ) ) = 1 ) -> ( -u 1 ^ ( A x. B ) ) = 1 ) $=
    ( cn0 wcel wa cc0 wceq c1 cneg cmul co cexp simpl simpr syl oveq1d oveq2d eqtrd ) ACDZBCDZEZAFGZEZHIZFBJKZLKZHGZEZUDABJKZLKUFHUHUIUEUDLUHAFBJUHUCUBUCUGMUAUBNOPQUCUGNR $.
$}
