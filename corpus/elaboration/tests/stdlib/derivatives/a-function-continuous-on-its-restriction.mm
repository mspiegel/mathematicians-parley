$( tests/stdlib/derivatives/a-function-continuous-on-its-restriction, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/derivatives/continuous-restricted.mm $]

${
  $d c j k m p x y $.
  $d A c j k m p x y $.
  $d B c j k m p x y $.
  $d C c j k m p x y $.
  $d D c j k m p x y $.
  tests.stdlib.derivatives.a-function-continuous-on-its-restriction $p |- ( ( ( ( ( ( A e. ~P RR /\ B e. ~P A ) /\ C : A --> RR ) /\ ( B C_ dom C /\ A. c e. B A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. B ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( C ` x ) - ( C ` c ) ) ) < k ) ) ) ) ) /\ D : B --> RR ) /\ A. y e. B ( D ` y ) = ( C ` y ) ) -> ( B C_ dom D /\ A. c e. B A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. B ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( D ` x ) - ( D ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wa wf cdm wss cc0 cv clt wbr cmin co cabs cfv wi wral wrex wceq vj simpl id syl simpr jca wb vp fveq2d eqeq12d cbvralvw bitr4i a1i mpbid stdlib.derivatives.continuous-restricted ) CJKZLZDCKZLZMZCJENZMZDEOZPZQGRZSTZQHRZSTZARZIRZUAUBZUCUDZVOSTZVQEUDZVREUDZUAUBZUCUDZVMSTZUEZADUFZMZHJUGZUEZGJUFZIDUFZMZMZDJFNZMZBRZFUDZWREUDZUHZBDUFZMZVJWPMZUIRZFUDZXEEUDZUHZUIDUFZMZWNMDFOPVNVPWAVQFUDVRFUDUAUBUCUDVMSTUEADUFMHJUGUEGJUFIDUFMXCXJWNXCXDXIXCVJWPXCVHVIXCVEVGXCWQVEWQXBUJZWQWOVEWOWPUJZWOVJVEVJWNUJZVJVHVEVHVIUJZVHVEVEVEVGUJVEUKULULULULULXCWQVGXKWQWOVGXLWOVJVGXMVJVHVGXNVEVGUMULULULULUNXCWQVIXKWQWOVIXLWOVJVIXMVHVIUMULULULUNXCWQWPXKWOWPUMULUNXCXBXIWQXBUMXBXIUOXCXBUPRZFUDZXOEUDZUHZUPDUFXIXAXRBUPDWRXOUHZWSXPWTXQXSWRXOFXSUKZUQXSWRXOEXTUQURUSXHXRUIUPDXEXOUHZXFXPXGXQYAXEXOFYAUKZUQYAXEXOEYBUQURUSUTVAVBUNXCWQWNXKWQWOWNXLVJWNUMULULUNACDEFUIGHIVCUL $.
$}
