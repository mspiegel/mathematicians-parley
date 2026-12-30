$( tests/elaborator/two-groups/a-theorem-cited-at-the-second-group, elaborated from tests/elaborator/two-groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ tests/elaborator/two-groups/of-one-group.mm $]

${
  tests.elaborator.two-groups.a-theorem-cited-at-the-second-group $p |- ( ( ( ( A e. Grp /\ B e. Grp ) /\ C : ( Base ` A ) --> ( Base ` B ) ) /\ D e. ( Base ` A ) ) -> ( ( C ` D ) ( +g ` B ) ( 0g ` B ) ) = ( C ` D ) ) $=
    ( cgrp wcel wa cbs cfv wf c0g cplusg co wceq simpl simpr syl ffvelcdm syl2anc jca tests.elaborator.two-groups.of-one-group ) AEFZBEFZGZAHIZBHIZCJZGZDUEFZGZUCDCIZUFFZGUKBKIBLIMUKNUJUCULUJUHUCUHUIOZUHUDUCUDUGOUBUCPQQUJUGUIULUJUHUGUMUDUGPQUHUIPUEUFDCRSTBUKUAQ $.
$}
