$( tests/stdlib/numbers/cross-multiplied-order, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.cross-multiplied-order $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ 0 < B ) /\ C e. RR ) /\ D e. RR ) /\ 0 < D ) -> ( ( A x. B ) < ( C x. D ) <-> ( A / D ) < ( C / B ) ) ) $=
    ( cr wcel wa cc0 clt wbr cmul co cdiv wb simpl id syl simpr jca lt2mul2div ) AEFZBEFZGZHBIJZGZCEFZGZDEFZGZHDIJZGZUAUBUDGZGZUFUHUJGZGZGABKLCDKLIJADMLCBMLIJNUKUMUOUKUAULUKUIUAUIUJOZUIUGUAUGUHOZUGUEUAUEUFOZUEUCUAUCUDOZUCUAUAUAUBOUAPQQQQQUKUBUDUKUIUBUPUIUGUBUQUGUEUBURUEUCUBUSUAUBRQQQQUKUIUDUPUIUGUDUQUGUEUDURUCUDRQQQSSUKUFUNUKUIUFUPUIUGUFUQUEUFRQQUKUHUJUKUIUHUPUGUHRQUIUJRSSSABCDTQ $.
$}
