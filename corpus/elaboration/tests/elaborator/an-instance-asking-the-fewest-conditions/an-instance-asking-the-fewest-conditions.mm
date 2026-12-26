$( tests/elaborator/an-instance-asking-the-fewest-conditions/an-instance-asking-the-fewest-conditions, elaborated from tests/elaborator/an-instance-asking-the-fewest-conditions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.an-instance-asking-the-fewest-conditions.an-instance-asking-the-fewest-conditions $p |- ( ( ( A. x e. RR ( 0 < x -> ( x + 0 ) = x ) /\ A. x e. RR ( x + 0 ) = x ) /\ A e. RR ) -> ( A + 0 ) = A ) $=
    ( cc0 cv clt wbr caddc co wceq wi cr wral wa wcel simpl id syl simpr oveq1d eqeq12d rspcv mpd ) CADZEFZUCCGHZUCIZJZAKLZUFAKLZMZBKNZMZUIBCGHZBIZULUJUIULUJUJUJUKOUJPQUHUIRQULUKUIUNJUJUKRUFUNABKUCBIZUEUMUCBUOUCBCGUOPZSUPTUAQUB $.
$}
