$( tests/docs/syntax/triangle-by-cases, elaborated from tests/docs/syntax.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ tests/docs/syntax/sum-nonneg-bounded.mm $]
$[ tests/docs/syntax/sum-neg-bounded.mm $]

${
  tests.docs.syntax.triangle-by-cases $p |- ( ( A e. RR /\ B e. RR ) -> ( abs ` ( A + B ) ) <_ ( ( abs ` A ) + ( abs ` B ) ) ) $=
    ( cr wcel wa cc0 caddc co cle wbr cabs cfv clt simpl id syl simpr jca tests.docs.syntax.sum-nonneg-bounded tests.docs.syntax.sum-neg-bounded wo 0re a1i readdcld lelttric mpjaodan ) ACDZBCDZEZFABGHZIJZUJKLZAKLZBKLZGHZIJZUJFMJZUIUKEZURUPURUIUKURUGUHURUIUGUIUKNZUIUGUGUGUHNZUGOZPZPURUIUHUSUGUHQZPRUIUKQRABSPUIUQEZVDUPVDUIUQVDUGUHVDUIUGUIUQNZVBPVDUIUHVEVCPRUIUQQRABTPUIFCDZUJCDZEUKUQUAUIVFVGVFUIUBUCUIABVBVCUDRFUJUEPUF $.
$}
