$( tests/elaborator/a-cited-codomain/a-cited-codomain, elaborated from tests/elaborator/a-cited-codomain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m s t x y $.
  $d A k m s t x y $.
  $d B k m s t x y $.
  $d C k m s t x y $.
  $d D k m s t x y $.
  tests.elaborator.a-cited-codomain.a-cited-codomain $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ D : A --> { C } ) -> ( D : A -1-1-> B -> A. s e. A A. t e. A ( ( D ` s ) = ( D ` t ) -> s = t ) ) ) $=
    ( cvv wcel wa csn wf wf1 cv cfv wceq wi wral vx vy simpr wb dff13 a1i mpbid simprd vk vm id fveq2d eqeq2d imbi12d cbvralvw ralbii simpl syl eqeq1d ralbidva bitri bitr4i ex ) BGHZCGHZIZDGHZIZBDJZEKZIZBCELZFMZENZAMZENZOZVJVLOZPZABQZFBQZVHVIIZRMZENZSMZENZOZVTWBOZPZSBQZRBQZVRVSBCEKZWHVSVIWIWHIZVHVITVIWJUAVSRSBCEUBUCUDUEWHVRUAVSWHUFMZENZUGMZENZOZWKWMOZPZUGBQZUFBQZVRWHWAWNOZVTWMOZPZUGBQZRBQWSWGXCRBWFXBSUGBWBWMOZWDWTWEXAXDWCWNWAXDWBWMEXDUHZUIUJXDWBWMVTXEUJUKULUMXCWRRUFBVTWKOZXBWQUGBXFWMBHZIZWTWOXAWPXHWAWLWNXHVTWKEXHXFXFXFXGUNZXFUHZUOZUIUPXHVTWKWMXKUPUKUQULURVRVKWNOZVJWMOZPZUGBQZFBQWSVQXOFBVPXNAUGBVLWMOZVNXLVOXMXPVMWNVKXPVLWMEXPUHZUIUJXPVLWMVJXQUJUKULUMXOWRFUFBVJWKOZXNWQUGBXRXGIZXLWOXMWPXSVKWLWNXSVJWKEXSXRXRXRXGUNZXRUHZUOZUIUPXSVJWKWMYBUPUKUQULURUSUCUDUT $.
$}
