$( tests/elaborator/ring-identities/identities/a-calculation-that-ends-in-zero, elaborated from tests/elaborator/ring-identities/identities.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.ring-identities.identities.a-calculation-that-ends-in-zero $p |- ( ( ( A e. Grp /\ B e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) /\ C e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) -> ( ( B ( .r ` ( ( Z/nZ ` 2 ) MndRing A ) ) C ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( B ( .r ` ( ( Z/nZ ` 2 ) MndRing A ) ) C ) ) = ( 0g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) $=
    ( cgrp wcel c2 czn cfv cmnring co cbs wa cmulr cplusg c0g eqidd id simpld simprd rwsum eqtrd oveq12d rwzero rwadd rwnone2 rwmul eqcomd rwright rwnone1 rwleft rwsum0 rwsame eqtr4d ) ADEZBFGHZAIJZKHZEZLZCUQEZLZBCUPMHZJZVCUPNHZJZUPOHZBVBJZVFVAVEVFVGVAVEVFVFVAVEVCVFVDJZVHVDJVFVAVCVHVCVHVDVAVCBVFVDJZCVFVDJZVBJZVHVABVICVJVBVABBVIVABPZVAABVAUNURVAUSUTVAQZRZRZVAUNURVNSZTZUAZVACCVJVACPZVAACVOVAUSUTVMSZTZUAZUBZVABVHVFVJAVFVHVOVPVAAVOUCZVACAVFVOVTWDUDZVACVCVFBAVFVHVOVTWDVPVAVCPZVAABVOVPUEZVAVHVHVFVDJZVAAVHVOVAVCAVFVOVABACVOVPVTUFZWDUDZTZUGZUHZVAAVJVOWEUIZWLUJZUAZWPUBVAVCVFVFAVFVOWIWDWDVAAVFVOWDUKULUAVAVFPZUAVAVGVFVIVBJZVFVAVFVFBVIVBWQVRUBZVAAVIVOVABAVFVOVPWDUDZUIZUAZUMVAVGVFVFVAVGVFVFXBWQUAWQUMUA $.
$}
