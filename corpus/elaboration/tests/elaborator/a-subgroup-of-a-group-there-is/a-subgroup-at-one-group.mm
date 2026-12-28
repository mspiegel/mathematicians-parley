$( tests/elaborator/a-subgroup-of-a-group-there-is/a-subgroup-at-one-group, elaborated from tests/elaborator/a-subgroup-of-a-group-there-is.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m $.
  $d A j k m $.
  $d B j k m $.
  tests.elaborator.a-subgroup-of-a-group-there-is.a-subgroup-at-one-group $p |- ( ( ( ( A e. Grp /\ A. m e. Grp A. k e. ~P ( Base ` m ) ( k e. ( SubGrp ` m ) -> ( 0g ` m ) e. k ) ) /\ B e. ~P ( Base ` A ) ) /\ B e. ( SubGrp ` A ) ) -> ( 0g ` A ) e. B ) $=
    ( cgrp wcel cv csubg cfv c0g wi cbs cpw wral wa simpr vj simpl syl id wceq fveq2d pweqd eleq2d eleq1d imbi12d raleqbidv rspcv mpd ralrimiva cbvralvw sylib ) AEFZCGZDGZHIZFZUOJIZUNFZKZCUOLIZMZNZDENZOZBALIZMZFZOZBAHIZFZOZVKAJIZBFZVIVKPVLUNVJFZVMUNFZKZCVGNZVKVNKZVLQGZVJFZVMVTFZKZQVGNVRVLWCQVGVLVTVGFZOZVRWCWEVDVRWEVLVDVLWDRZVLVIVDVIVKRZVIVEVDVEVHRZUMVDPSSSWEUMVDVRKWEVLUMWFVLVIUMWGVIVEUMWHVEUMUMUMVDRUMTSSSSVCVRDAEUOAUAZUTVQCVBVGWIVAVFWIUOALWITZUBUCWIUQVOUSVPWIUPVJUNWIUOAHWJUBUDWIURVMUNWIUOAJWJUBUEUFUGUHSUIWEWDVRWCKVLWDPVQWCCVTVGUNVTUAZVOWAVPWBWKUNVTVJWKTZUEWKUNVTVMWLUDUFUHSUIUJWCVQQCVGVTUNUAZWAVOWBVPWMVTUNVJWMTZUEWMVTUNVMWNUDUFUKULVLVHVRVSKVLVIVHWGVEVHPSVQVSCBVGUNBUAZVOVKVPVNWOUNBVJWOTZUEWOUNBVMWPUDUFUHSUIUI $.
$}
