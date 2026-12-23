$( tests/notations/powers/a-cube-root-as-a-power, elaborated from tests/notations/powers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.notations.powers.a-cube-root-as-a-power $p |- ( ( A e. RR /\ 0 <_ A ) -> if ( 0 <_ A , ( A ^c ( 1 / 3 ) ) , -u ( -u A ^c ( 1 / 3 ) ) ) = ( A ^c ( 1 / 3 ) ) ) $=
    ( cr wcel cc0 cle wbr wa c1 c3 cdiv co ccxp cneg cif wceq simpl id syl simpr jca gcbrtpw ) ABCZDAEFZGZUDUCAHIJKZLKZAMUELKMNUFOUDUBUCUDUBUBUBUCPUBQRUBUCSTAUAR $.
$}
