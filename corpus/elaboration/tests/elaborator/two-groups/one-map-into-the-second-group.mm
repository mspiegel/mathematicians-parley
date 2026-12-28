$( tests/elaborator/two-groups/one-map-into-the-second-group, elaborated from tests/elaborator/two-groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.two-groups.one-map-into-the-second-group $p |- ( ( ( ( ( ( A e. Grp /\ B e. Grp ) /\ C : ( Base ` A ) --> ( Base ` B ) ) /\ D e. ( Base ` A ) ) /\ ( 3 ( .g ` B ) ( C ` D ) ) = ( 0g ` B ) ) /\ ( 3 ( .g ` A ) D ) = ( 0g ` A ) ) -> ( ( 3 ( .g ` B ) ( C ` D ) ) = ( 0g ` B ) /\ ( 3 ( .g ` A ) D ) = ( 0g ` A ) ) ) $=
    ( cgrp wcel wa cbs cfv wf c3 cmg co c0g wceq simpl simpr syl jca ) AEFZBEFZGZAHIZBHIZCJZGZDUCFZGZKDCIZBLIZMZBNIZOZGZKDALIZMZANIZOZGZUMURUSUNUMUNURPUHUMQRUNURQS $.
$}
