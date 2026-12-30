$( tests/elaborator/a-lemma-about-an-assumed-subgroup/a-square-in-one-subgroup, elaborated from tests/elaborator/a-lemma-about-an-assumed-subgroup.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ tests/elaborator/a-lemma-about-an-assumed-subgroup/a-square-in-a-subgroup.mm $]

${
  tests.elaborator.a-lemma-about-an-assumed-subgroup.a-square-in-one-subgroup $p |- ( ( ( A e. Grp /\ B e. ( SubGrp ` A ) ) /\ C e. B ) -> ( C ( +g ` A ) C ) e. B ) $=
    ( cgrp wcel csubg cfv wa cplusg co simpl id syl simpr jca tests.elaborator.a-lemma-about-an-assumed-subgroup.a-square-in-a-subgroup ) ADEZBAFGZEZHZCBEZHZUBCCAIGJBEUBTUAUBQSUBTQTUAKZTQQQSKQLMMUBTSUCQSNMOTUANOABCPM $.
$}
