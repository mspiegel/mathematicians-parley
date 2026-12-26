$( tests/stdlib/sums/range-between, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.sums.range-between $p |- ( ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ B <_ A ) /\ A <_ C ) -> A e. ( B ... C ) ) $=
    ( cz wcel wa cle wbr cfz co simpl simpr syl jca w3a wb id 3jca elfz mpbird ) ADEZBDEZFZCDEZFZBAGHZFZACGHZFZABCIJZEZUFUHFZUIUFUHUIUGUFUGUHKZUEUFLMUGUHLNUIUAUBUDOUKULPUIUAUBUDUIUGUAUMUGUEUAUEUFKZUEUCUAUCUDKZUCUAUAUAUBKUAQMMMMUIUGUBUMUGUEUBUNUEUCUBUOUAUBLMMMUIUGUDUMUGUEUDUNUCUDLMMRABCSMT $.
$}
