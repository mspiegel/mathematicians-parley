$( tests/elaborator/a-phrase-whose-slots-commute/near-or-between-either-way, elaborated from tests/elaborator/a-phrase-whose-slots-commute.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.a-phrase-whose-slots-commute.near-or-between-either-way $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( A =/= C /\ ( ( B - C ) / ( A - C ) ) e. RR /\ ( ( B - C ) / ( A - C ) ) < 0 ) \/ ( abs ` ( A - C ) ) = ( abs ` ( C - B ) ) ) ) -> ( ( B =/= C /\ ( ( A - C ) / ( B - C ) ) e. RR /\ ( ( A - C ) / ( B - C ) ) < 0 ) \/ ( abs ` ( B - C ) ) = ( abs ` ( C - A ) ) ) ) $=
    ( cc wcel wa wne cmin co cdiv cr cc0 clt wbr w3a cabs cfv wceq wo simpr simpl syl id gbetcomd abssubd eqeq2d wb eqcom a1i bitrd bicomd orbi12d mpbid ) ADEZBDEZFZCDEZFZACGZBCHIZACHIZJIZKEZVBLMNZOZVAPQZCBHIZPQZRZSZFZVJBCGZVAUTJIZKEZVMLMNZOZUTPQZCAHIZPQZRZSURVJTVKVEVPVIVTVKCABVKURUQURVJUAZUPUQTZUBZVKURUNWAURUPUNUPUQUAZUPUNUNUNUOUAZUNUCZUBZUBZUBZVKURUOWAURUPUOWDUNUOTZUBZUBZUDVKVIVFVQRZVTVKVHVQVFVKCBWCWLUEUFVKVTWMVKVTVQVFRZWMVKVSVFVQVKCAWCWIUEUFWNWMUGVKVQVFUHUIUJUKUJULUM $.
$}
