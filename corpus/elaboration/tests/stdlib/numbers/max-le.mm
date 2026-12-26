$( tests/stdlib/numbers/max-le, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.max-le $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) -> ( if ( A <_ B , B , A ) <_ C <-> ( A <_ C /\ B <_ C ) ) ) $=
    ( cr wcel wa w3a cle wbr cif wb simpl id syl simpr 3jca maxle ) ADEZBDEZFZCDEZFZRSUAGABHIBAJCHIACHIBCHIFKUBRSUAUBTRTUALZTRRRSLRMNNUBTSUCRSONTUAOPABCQN $.
$}
