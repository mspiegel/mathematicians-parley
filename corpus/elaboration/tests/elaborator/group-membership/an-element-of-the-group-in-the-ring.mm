$( tests/elaborator/group-membership/an-element-of-the-group-in-the-ring, elaborated from tests/elaborator/group-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.group-membership.an-element-of-the-group-in-the-ring $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) -> ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` ( B ( +g ` A ) C ) ) e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) $=
    ( cgrp wcel cbs cfv wa cplusg co id simpld simprd gwcl rwel ) ADEZBAFGZEZHZCQEZHZBCAIGJAUAPRUASTUAKZLZLZUAABCUDUAPRUCMUASTUBMNO $.
$}
