$( tests/stdlib/geometry/same-side-turned, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.same-side-turned $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ 0 < ( ( Im ` ( ( C - A ) / ( B - A ) ) ) x. ( Im ` ( ( D - A ) / ( B - A ) ) ) ) ) -> 0 < ( ( Im ` ( ( D - A ) / ( B - A ) ) ) x. ( Im ` ( ( C - A ) / ( B - A ) ) ) ) ) $=
    ( cc wcel wa cc0 cmin co cdiv cim cfv cmul clt wbr simpl id syl simpr jca gsameturn ) AEFZBEFZGZCEFZGZDEFZGZHCAIJZBAIJZKJZLMZDAIJZUKKJZLMZNJZOPZGZUSHUPUMNJOPUSUIURUSUGUHUSUEUFUSUCUDUSUIUCUIURQZUIUGUCUGUHQZUGUEUCUEUFQZUEUCUCUCUDQUCRSSSSUSUIUDUTUIUGUDVAUGUEUDVBUCUDTSSSUAUSUIUFUTUIUGUFVAUEUFTSSUAUSUIUHUTUGUHTSUAUIURTUAABCDUBS $.
$}
