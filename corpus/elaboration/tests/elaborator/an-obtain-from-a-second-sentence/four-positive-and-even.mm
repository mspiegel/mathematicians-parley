$( tests/elaborator/an-obtain-from-a-second-sentence/four-positive-and-even, elaborated from tests/elaborator/an-obtain-from-a-second-sentence.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-obtain-from-a-second-sentence.four-positive-and-even $p |- ( 0 < 4 /\ E. k e. ZZ 4 = ( 2 x. k ) ) $=
    ( cc0 c4 clt wbr c2 cv cmul co wceq cz wrex wa wtru 4pos a1i wcel 2z eqid oveq12i 2t2e4 eqtri eqtr4i jca id oveq2d eqeq2d rspcev syl mptru ) BCDEZCFAGZHIZJZAKLZMNUKUOUKNOPNFKQZCFFHIZJZMUONUPURUPNRPURNCCUQCSUQUQCFFFFHFSZUSTUAUBUCPUDUNURAFKULFJZUMUQCUTULFFHUTUEUFUGUHUIUDUJ $.
$}
