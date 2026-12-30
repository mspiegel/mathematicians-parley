$( tests/elaborator/group-membership/a-function-value-in-a-product, elaborated from tests/elaborator/group-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.group-membership.a-function-value-in-a-product $p |- ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C : ( Base ` A ) --> ( Base ` A ) ) /\ ( C ` B ) e. ( Base ` A ) ) -> ( ( C ` B ) ( +g ` A ) B ) e. ( Base ` A ) ) $=
    ( cgrp wcel cbs cfv wa wf id simpld simprd gwcl ) ADEZBAFGZEZHZOOCIZHZBCGZOEZHZATBUBNPUBQRUBSUAUBJZKZKZKUBSUAUCLUBNPUELM $.
$}
