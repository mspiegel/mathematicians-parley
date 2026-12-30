$( tests/elaborator/two-groups/the-law-at-each-group, elaborated from tests/elaborator/two-groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.two-groups.the-law-at-each-group $p |- ( ( ( ( A e. Grp /\ B e. Grp ) /\ C e. ( Base ` A ) ) /\ D e. ( Base ` B ) ) -> ( ( C ( +g ` A ) ( 0g ` A ) ) = C /\ ( D ( +g ` B ) ( 0g ` B ) ) = D ) ) $=
    ( cgrp wcel wa cbs cfv c0g cplusg co wceq simpl id syl simpr jca eqid grprid ) AEFZBEFZGZCAHIZFZGZDBHIZFZGZCAJIZAKIZLZCMZDBJIZBKIZLZDMZUIUAUEGUMUIUAUEUIUFUAUFUHNZUFUCUAUCUENZUCUAUAUAUBNUAOPPPUIUFUEURUCUEQPRUDUKACUJUDSUKSUJSTPUIUBUHGUQUIUBUHUIUFUBURUFUCUBUSUAUBQPPUFUHQRUGUOBDUNUGSUOSUNSTPR $.
$}
