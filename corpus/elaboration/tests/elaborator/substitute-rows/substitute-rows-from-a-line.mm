$( tests/elaborator/substitute-rows/substitute-rows-from-a-line, elaborated from tests/elaborator/substitute-rows.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.substitute-rows.substitute-rows-from-a-line $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ A = 3 ) /\ ( ( A x. A ) + A ) < B ) -> ; 1 2 < B ) $=
    ( cr wcel wa c3 wceq cmul co caddc clt wbr c1 c2 cdc simpr simpl syl oveq12d breq1d mpbid c9 eqid oveq12i 3t3e9 eqtri 9p3e12 eqtr4i a1i ) ACDZBCDZEZAFGZEZAAHIZAJIZBKLZEZFFHIZFJIZBKLZMNOZBKLURUQVAUNUQPURUPUTBKURUOUSAFJURAFAFHURUNUMUNUQQZULUMPZRZVESVESTUAURUTVBBKUTVBGURUTVBVBUTUBFJIVBUSUBFFJUSUSUBFFFFHFUCZVFUDUEUFVFUDUGUFVBUCUHUITUA $.
$}
