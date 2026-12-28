$( tests/elaborator/a-bound-letter-is-its-binders/a-number-and-then-an-element, elaborated from tests/elaborator/a-bound-letter-is-its-binders.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  tests.elaborator.a-bound-letter-is-its-binders.a-number-and-then-an-element $p |- ( ( ( ( A e. Grp /\ A. x e. RR 0 <_ ( x x. x ) ) /\ B e. ( Base ` A ) ) /\ ( B ( +g ` A ) B ) = ( 0g ` A ) ) -> ( B ( +g ` A ) B ) = ( 0g ` A ) ) $=
    ( cgrp wcel cc0 cv cmul co cle wbr cr wral wa cbs cfv cplusg c0g wceq simpr ) BDEFAGZUAHIJKALMNCBOPENCCBQPIBRPST $.
$}
