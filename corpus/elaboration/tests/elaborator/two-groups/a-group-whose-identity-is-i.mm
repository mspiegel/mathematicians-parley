$( tests/elaborator/two-groups/a-group-whose-identity-is-i, elaborated from tests/elaborator/two-groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.two-groups.a-group-whose-identity-is-i $p |- ( ( A e. Grp /\ B e. ( Base ` A ) ) -> ( B ( +g ` A ) ( 0g ` A ) ) = B ) $=
    ( cgrp wcel cbs cfv wa c0g cplusg co wceq simpl id syl simpr jca eqid grprid ) ACDZBAEFZDZGZUBBAHFZAIFZJBKUBSUAUBSSSUALSMNSUAOPTUDABUCTQUDQUCQRN $.
$}
