$( tests/notations/powers/the-cube-root-of-a-cube, elaborated from tests/notations/powers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.notations.powers.the-cube-root-of-a-cube $p |- ( A e. RR -> if ( 0 <_ ( A ^ 3 ) , ( ( A ^ 3 ) ^c ( 1 / 3 ) ) , -u ( -u ( A ^ 3 ) ^c ( 1 / 3 ) ) ) = A ) $=
    ( cr wcel cc0 c3 cexp co cle wbr c1 cdiv ccxp cneg cif wceq id gcbrtcube syl ) ABCZSDAEFGZHITJEKGZLGTMUALGMNAOSPAQR $.
$}
