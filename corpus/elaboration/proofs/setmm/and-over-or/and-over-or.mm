$( proofs/setmm/and-over-or/and-over-or, elaborated from proofs/setmm/and-over-or.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.and-over-or.and-over-or $p |- ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) -> ( ( A = 0 /\ ( B = 0 \/ C = 0 ) ) <-> ( ( A = 0 /\ B = 0 ) \/ ( A = 0 /\ C = 0 ) ) ) ) $=
    ( cr wcel wa cc0 wceq wo simpl simpr syl simpld jca orc olc simprd mpjaodan impbida ) ADEZBDEZFZCDEZFZAGHZBGHZCGHZIZFZUEUFFZUEUGFZIZUDUIFZUFULUGUMUFFZUJULUNUEUFUNUEUHUNUMUIUMUFJUDUIKZLMUMUFKNUJUKOLUMUGFZUKULUPUEUGUPUEUHUPUMUIUMUGJUOLMUMUGKNUKUJPLUMUEUHUOQRUDULFZUJUIUKUQUJFZUEUHURUEUFUQUJKZMURUFUHURUJUFUSUEUFKLUFUGOLNUQUKFZUEUHUTUEUGUQUKKZMUTUGUHUTUKUGVAUEUGKLUGUFPLNUDULKRS $.
$}
