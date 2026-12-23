$( tests/elaborator/reading-block-letters/a-for-all-line-instantiated, elaborated from tests/elaborator/reading-block-letters.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x y z $.
  tests.elaborator.reading-block-letters.a-for-all-line-instantiated $p |- ( A. x e. RR A. z e. RR ( x x. z ) = ( z x. x ) -> A. y e. RR ( y x. 2 ) = ( 2 x. y ) ) $=
    ( cv cmul co wceq cr wral vm c2 wcel wa simpl id syl wi simpr oveq1d oveq2d eqeq12d ralbidva rspcv mpd jca 2re a1i ralrimiva wb vk cbvralvw bitr4i mpbid ) ADZCDZEFZUOUNEFZGZCHIZAHIZJDZKEFZKVAEFZGZJHIZBDZKEFZKVFEFZGZBHIZUTVDJHUTVAHLZMZVAUOEFZUOVAEFZGZCHIZVDVLUTVPVLUTVPMUTVLUTVPVLUTUTUTVKNZUTOZPZVLUTVPVSVLVKUTVPQZUTVKRZUSVPAVAHUNVAGZURVOCHWBUOHLZMZUPVMUQVNWDUNVAUOEWDWBWBWBWCNZWBOZPZSZWDUNVAUOEWGTZUAZUBZUCZPZUDUEUTVPNPWMUDVLKHLZVPVDQWNVLUFUGVOVDCKHUOKGZVMVBVNVCWOUOKVAEWOOZTWOUOKVAEWPSUAUCPUDUHVEVJUIUTVEUJDZKEFZKWQEFZGZUJHIVJVDWTJUJHVAWQGZVBWRVCWSXAVAWQKEXAOZSXAVAWQKEXBTUAUKVIWTBUJHVFWQGZVGWRVHWSXCVFWQKEXCOZSXCVFWQKEXDTUAUKULUGUM $.
$}
