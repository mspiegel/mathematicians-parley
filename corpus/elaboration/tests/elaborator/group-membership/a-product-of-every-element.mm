$( tests/elaborator/group-membership/a-product-of-every-element, elaborated from tests/elaborator/group-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A y $.
  $d B y $.
  tests.elaborator.group-membership.a-product-of-every-element $p |- ( ( A e. Grp /\ B e. ( Base ` A ) ) -> A. y e. ( Base ` A ) ( B ( +g ` A ) y ) e. ( Base ` A ) ) $=
    ( cgrp wcel cbs cfv wa cv cplusg co id simpld simprd gwcl ralrimiva ) BDEZCBFGZEZHZCAIZBJGKREARTUAREZHZBCUAUCQSUCTUBUCLZMZMUCQSUENUCTUBUDNOP $.
$}
