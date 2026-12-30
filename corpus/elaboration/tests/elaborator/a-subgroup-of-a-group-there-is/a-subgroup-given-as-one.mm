$( tests/elaborator/a-subgroup-of-a-group-there-is/a-subgroup-given-as-one, elaborated from tests/elaborator/a-subgroup-of-a-group-there-is.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  tests.elaborator.a-subgroup-of-a-group-there-is.a-subgroup-given-as-one $p |- ( ( ( A e. Grp /\ A. m e. ~P ( Base ` A ) ( m e. ( SubGrp ` A ) -> ( ( 0g ` A ) ( +g ` A ) ( 0g ` A ) ) e. m ) ) /\ B e. ( SubGrp ` A ) ) -> ( ( 0g ` A ) ( +g ` A ) ( 0g ` A ) ) e. B ) $=
    ( cgrp wcel cv csubg cfv c0g cplusg co wi cbs cpw wral wa simpr simpl syl cvv wss fvex a1i eqid subgss jca gsspw wceq id eleq1d eleq2d imbi12d rspcv mpd ) ADEZCFZAGHZEZAIHZUSAJHZKZUPEZLZCAMHZNZOZPZBUQEZPZVHVABEZVGVHQZVIVFVHVJLZVIVGVFVGVHRUOVFQSVIBVEEZVFVLLVIVDTEZBVDUAZPVMVIVNVOVNVIAMUBUCVIVHVOVKVDBAVDUDUESUFBVDTUGSVCVLCBVEUPBUHZURVHVBVJVPUPBUQVPUIZUJVPUPBVAVQUKULUMSUNUN $.
$}
