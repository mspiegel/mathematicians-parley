$( tests/elaborator/equations-turned/one-sentence-of-an-instance-turned, elaborated from tests/elaborator/equations-turned.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  $d C x $.
  $d D x $.
  $d E x $.
  $d F x $.
  tests.elaborator.equations-turned.one-sentence-of-an-instance-turned $p |- ( ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ D : B --> A ) /\ E e. ~P B ) /\ A. x e. A ( ( C ` x ) e. E /\ ( D ` ( C ` x ) ) = x ) ) /\ F e. A ) -> ( ( C ` F ) e. E /\ F = ( D ` ( C ` F ) ) ) ) $=
    ( cvv wcel wa wf cpw cv cfv wceq wral simpl simpr syl wi id fveq2d eleq1d eqeq12d anbi12d rspcv mpd wb eqcom a1i anbi2d mpbid ) BHIZCHIZJZBCDKZJZCBEKZJZFCLZIZJZAMZDNZFIZVDENZVCOZJZABPZJZGBIZJZGDNZFIZVMENZGOZJZVNGVOOZJVLVIVQVLVJVIVJVKQVBVIRSVLVKVIVQTVJVKRVHVQAGBVCGOZVEVNVGVPVSVDVMFVSVCGDVSUAZUBZUCVSVFVOVCGVSVDVMEWAUBVTUDUEUFSUGVLVPVRVNVPVRUHVLVOGUIUJUKUL $.
$}
