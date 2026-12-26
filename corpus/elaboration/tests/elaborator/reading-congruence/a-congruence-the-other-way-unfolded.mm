$( tests/elaborator/reading-congruence/a-congruence-the-other-way-unfolded, elaborated from tests/elaborator/reading-congruence.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.reading-congruence.a-congruence-the-other-way-unfolded $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. NN ) /\ C || ( B - A ) ) -> C || ( A - B ) ) $=
    ( cz wcel wa cn cmin co cdvds wbr simpr simpl syl nnz id gcongcomd mpbid ) ADEZBDEZFZCGEZFZCBAHIZJKZFZUECABHIJKUCUELUFBACUFUBCDEUFUCUBUCUEMZUAUBLNCONUFUCTUGUCUATUAUBMZSTLNNUFUCSUGUCUASUHUASSSTMSPNNNQR $.
$}
