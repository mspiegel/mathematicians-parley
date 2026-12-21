$( tests/elaborator/conditions-shown-through-absolute-values/a-divisor-under-its-own-binder, elaborated from tests/elaborator/conditions-shown-through-absolute-values.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.conditions-shown-through-absolute-values.a-divisor-under-its-own-binder $p |- ( ( A e. RR /\ A. x e. RR ( ( 0 < ( abs ` ( x - A ) ) /\ ( abs ` ( x - A ) ) < 1 ) -> ( ( x - A ) / ( x - A ) ) = 1 ) ) -> A. x e. RR ( ( 0 < ( abs ` ( x - A ) ) /\ ( abs ` ( x - A ) ) < 1 ) -> ( ( x - A ) / ( x - A ) ) = 1 ) ) $=
    ( cr wcel cc0 cv cmin co cabs cfv clt wbr c1 wa cdiv wceq wi wral simpr ) BCDEAFZBGHZIJZKLUBMKLNUAUAOHMPQACRS $.
$}
