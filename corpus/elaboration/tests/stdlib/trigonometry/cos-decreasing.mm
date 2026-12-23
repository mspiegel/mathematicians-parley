$( tests/stdlib/trigonometry/cos-decreasing, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.trigonometry.cos-decreasing $p |- ( ( A e. ( 0 [,] _pi ) /\ B e. ( 0 [,] _pi ) ) -> ( A < B <-> ( cos ` B ) < ( cos ` A ) ) ) $=
    ( cc0 cpi cicc co wcel wa clt wbr ccos cfv wb simpl id syl simpr jca cosord ) ACDEFZGZBTGZHZUCABIJBKLAKLIJMUCUAUBUCUAUAUAUBNUAOPUAUBQRABSP $.
$}
