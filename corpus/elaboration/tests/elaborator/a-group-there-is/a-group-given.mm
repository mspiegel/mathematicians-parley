$( tests/elaborator/a-group-there-is/a-group-given, elaborated from tests/elaborator/a-group-there-is.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d g m $.
  $d A g m $.
  tests.elaborator.a-group-there-is.a-group-given $p |- ( ( A e. Grp /\ A. g e. ( Base ` A ) ( 2 ( .g ` A ) g ) = ( 0g ` A ) ) -> E. m e. Grp A. g e. ( Base ` m ) ( 2 ( .g ` m ) g ) = ( 0g ` m ) ) $=
    ( cgrp wcel c2 cv cmg cfv co c0g wceq cbs wral wa wrex simpl id syl simpr jca fveq2d oveqd eqeq12d raleqbidv rspcev ) ADEZFBGZAHIZJZAKIZLZBAMIZNZOZUOFUHCGZHIZJZUPKIZLZBUPMIZNZCDPUOUGUNUOUGUGUGUNQUGRSUGUNTUAVBUNCADUPALZUTULBVAUMVCUPAMVCRZUBVCURUJUSUKVCUQUIFUHVCUPAHVDUBUCVCUPAKVDUBUDUEUFS $.
$}
