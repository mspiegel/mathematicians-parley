$( tests/elaborator/a-size-from-a-pairing/a-size-from-a-pairing, elaborated from tests/elaborator/a-size-from-a-pairing.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.a-size-from-a-pairing.a-size-from-a-pairing $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. NN0 ) /\ ( # ` A ) = ( C + 1 ) ) /\ A ~~ B ) -> ( # ` B ) = ( C + 1 ) ) $=
    ( cvv wcel wa cn0 chash cfv c1 caddc co wceq cen wbr cfn simpl simpr syl wi id 1nn0 a1i nn0addcld jca hashvnfin mpd gcardeq eqcomd eqtrd ) ADEZBDEZFZCGEZFZAHIZCJKLZMZFZABNOZFZBHIZUPUQVAUPVBVAAPEZUTFUPVBMVAVCUTVAURVCVAUSURUSUTQZUOURRZSZVAUKUQGEZFURVCTVAUKVGVAUSUKVDUSUOUKUOURQZUOUMUKUMUNQUMUKUKUKULQUKUASSSSVACJVAUSUNVDUSUOUNVHUMUNRSSJGEVAUBUCUDUEAUQDUFSUGUSUTRUEABUHSUIVFUJ $.
$}
