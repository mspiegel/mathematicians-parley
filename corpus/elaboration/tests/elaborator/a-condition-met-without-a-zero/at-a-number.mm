$( tests/elaborator/a-condition-met-without-a-zero/at-a-number, elaborated from tests/elaborator/a-condition-met-without-a-zero.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  $d C x $.
  tests.elaborator.a-condition-met-without-a-zero.at-a-number $p |- ( ( ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) /\ A. x e. RR ( ( abs ` ( x - 0 ) ) < B -> ( A ` x ) < 1 ) ) /\ ( abs ` C ) < B ) -> ( A ` C ) < 1 ) $=
    ( cr wf wcel wa cv cc0 cmin co cabs cfv clt wbr c1 wi wral simpr cc wceq simpl syl recn subid1 eqcomd fveq2d breq1d mpbid id oveq1d imbi12d rspcv mpd ) EEBFZCEGZHZDEGZHZAIZJKLZMNZCOPZVABNZQOPZRZAESZHZDMNZCOPZHZDJKLZMNZCOPZDBNZQOPZVLVKVOVIVKTVLVJVNCOVLDVMMVLVMDVLDUAGZVMDUBVLUSVRVLVIUSVIVKUCZVIUTUSUTVHUCZURUSTZUDZUDZDUEUDDUFUDUGUHUIUJVLVHVOVQRZVLVIVHVSUTVHTUDVLUSVHWDRWCVGWDADEVADUBZVDVOVFVQWEVCVNCOWEVBVMMWEVADJKWEUKZULUHUIWEVEVPQOWEVADBWFUHUIUMUNUDUOUO $.
$}
