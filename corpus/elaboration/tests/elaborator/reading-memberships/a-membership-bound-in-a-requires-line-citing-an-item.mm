$( tests/elaborator/reading-memberships/a-membership-bound-in-a-requires-line-citing-an-item, elaborated from tests/elaborator/reading-memberships.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-memberships.a-membership-bound-in-a-requires-line-citing-an-item $p |- ( ( ( A e. RR /\ -. A = 0 ) /\ B e. NN ) -> 0 < ( ( A x. B ) ^ 2 ) ) $=
    ( cr wcel cc0 wceq wn wa cn cmul co wne c2 cexp clt wbr simpl id syl simpr nnre remulcld cc recn wb df-ne a1i mpbird jca nncn nnne0 neneqd mulne0 mpbid sqgt0 ) ACDZAEFZGZHZBIDZHZABJKZCDZVBELZHEVBMNKOPVAVCVDVAABVAUSUPUSUTQZUSUPUPUPURQZUPRZSZSZVAUTBCDUSUTTZBUASUBVAVDVBEFZGZVAVDVLVAAUCDZAELZHZBUCDZBELZHZHVDVAVOVRVAVMVNVAUPVMVIAUDSVAVNURVAUSURVEUPURTSVNURUEVAAEUFUGUHUIVAVPVQVAUTVPVJBUJSVAVQBEFZGZVABEVAUTVQVJBUKSULVQVTUEVABEUFUGUHUIUIABUMSVDVLUEZVAVBEUFZUGZUNWCUHUIVBUOS $.
$}
