$( tests/elaborator/identity-elements/cases-sides-squared/control, elaborated from tests/elaborator/identity-elements/cases-sides-squared.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.cases-sides-squared.control $p |- ( ( A e. RR /\ ( ( A ^ 2 ) = 1 \/ ( A ^ 2 ) = 4 ) ) -> ( A ^ 2 ) <_ ( A ^ 2 ) ) $=
    ( cr wcel c2 cexp co c1 wceq c4 wo wa cle wbr simpl id syl cn0 2nn0 a1i reexpcld leidd simpr mpjaodan ) ABCZADEFZGHZUEIHZJZKZUFUEUELMUGUIUFKZUEUJADUJUIUDUIUFNUIUDUDUDUHNZUDOZPZPDQCZUJRSTUAUIUGKZUEUOADUOUIUDUIUGNUMPUNUORSTUAUDUHUBUC $.
$}
