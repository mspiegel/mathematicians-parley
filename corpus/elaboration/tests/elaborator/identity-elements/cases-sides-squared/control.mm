$( tests/elaborator/identity-elements/cases-sides-squared/control, elaborated from tests/elaborator/identity-elements/cases-sides-squared.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.cases-sides-squared.control $p |- ( ( A e. RR /\ ( ( A ^ 2 ) = 1 \/ ( A ^ 2 ) = 4 ) ) -> ( A ^ 2 ) <_ ( A ^ 2 ) ) $=
    ( cr wcel c2 cexp co c1 wceq c4 wo wa cle wbr simpl id syl cn0 2nn0 a1i reexpcld leidd simpr mpjaodan ) ABCZADEFZGHZUEIHZJZKZUFUEUELMUGUIUFKZUEUJADUJUIUDUIUFNUIUDUDUDUHNZUDOZPZPDQCZUJRSTUAUIUGKZUEUOADUOUIUDUIUGNUMPUNUORSTUAUDUHUBUC $.
$}
