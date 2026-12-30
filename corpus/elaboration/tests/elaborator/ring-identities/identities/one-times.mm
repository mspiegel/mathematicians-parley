$( tests/elaborator/ring-identities/identities/one-times, elaborated from tests/elaborator/ring-identities/identities.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.ring-identities.identities.one-times $p |- ( ( A e. Grp /\ B e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) -> ( ( 1r ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( .r ` ( ( Z/nZ ` 2 ) MndRing A ) ) B ) = B ) $=
    ( cgrp wcel c2 czn cfv cmnring co cbs wa cur cmulr c0g cplusg cuvc id simpld rwone eqid grpidcld rwel rwsum eqtrd eqidd simprd oveq12d rwzero rwadd rwid1 rwnone2 eqcomd rwright rwnone1 rwleft eqtr4d ) ACDZBEFGZAHIZJGZDZKZUSLGZBUSMGZIZBUSNGZUSOGZIZBVBVEVHVHVBVEANGZURAJGZPIZGZVFVGIZVHVDIVHVBVCVMBVHVDVBVCVLVMVBAVBUQVAVBQZRZSVBAVLVOVBVIAVOVBVJAVIVJTZVITZVOUAZUBZUCUDVBBBVHVBBUEZVBABVOVBUQVAVNUFZUCZUDZUGVBVLVHVFVHAVFVHVOVSVBAVOUHZVBBAVFVOWAWDUIZVBBBVFVLAVFVHVOWAWDVSVBABVOWAUJVBAVLVOVSUKVBVHVHVFVGIZVBAVHVOWEUCZULZUMVBAVHVOWEUNWHUOUDVBVHUEUDWCUP $.
$}
