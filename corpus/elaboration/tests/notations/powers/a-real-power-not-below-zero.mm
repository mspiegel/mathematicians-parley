$( tests/notations/powers/a-real-power-not-below-zero, elaborated from tests/notations/powers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.powers.a-real-power-not-below-zero $p |- ( ( A e. RR /\ 0 <_ A ) -> 0 <_ ( A ^c ( 1 / 3 ) ) ) $=
    ( cr wcel cc0 cle wbr wa c1 c3 cdiv co w3a ccxp simpl id syl simpr cq cz cn 1z a1i 3nn znq syl2anc qre 3jca cxpge0 ) ABCZDAEFZGZUIUJHIJKZBCZLDAULMKEFUKUIUJUMUKUIUIUIUJNUIOPUIUJQUKULRCZUMUKHSCZITCZUNUOUKUAUBUPUKUCUBHIUDUEULUFPUGAULUHP $.
$}
