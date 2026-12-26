$( tests/elaborator/conditions-shown-through-absolute-values/a-divisor-under-its-own-binder, elaborated from tests/elaborator/conditions-shown-through-absolute-values.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.conditions-shown-through-absolute-values.a-divisor-under-its-own-binder $p |- ( ( A e. RR /\ A. x e. RR ( ( 0 < ( abs ` ( x - A ) ) /\ ( abs ` ( x - A ) ) < 1 ) -> ( ( x - A ) / ( x - A ) ) = 1 ) ) -> A. x e. RR ( ( 0 < ( abs ` ( x - A ) ) /\ ( abs ` ( x - A ) ) < 1 ) -> ( ( x - A ) / ( x - A ) ) = 1 ) ) $=
    ( cr wcel cc0 cv cmin co cabs cfv clt wbr c1 wa cdiv wceq wi wral simpr ) BCDEAFZBGHZIJZKLUBMKLNUAUAOHMPQACRS $.
$}
