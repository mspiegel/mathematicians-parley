$( tests/notations/groups/a-subgroup-test, elaborated from tests/notations/groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.groups.a-subgroup-test $p |- ( ( ( ( A e. Grp /\ B e. ( SubGrp ` A ) ) /\ C e. B ) /\ D e. B ) -> ( C ( +g ` A ) ( ( invg ` A ) ` D ) ) e. B ) $=
    ( cgrp wcel csubg cfv wa cminusg w3a cplusg co simpl simpr syl jca eqid subginvcl 3jca subgcl ) AEFZBAGHZFZIZCBFZIZDBFZIZUDUFDAJHZHZBFZKCUKALHZMBFUIUDUFULUIUGUDUGUHNZUGUEUDUEUFNZUBUDOZPZPZUIUGUFUNUEUFOPUIUDUHIULUIUDUHURUGUHOQBAUJDUJRSPTUMBACUKUMRUAP $.
$}
