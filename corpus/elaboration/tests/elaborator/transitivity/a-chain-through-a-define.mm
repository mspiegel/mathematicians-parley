$( tests/elaborator/transitivity/a-chain-through-a-define, elaborated from tests/elaborator/transitivity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  tests.elaborator.transitivity.a-chain-through-a-define $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ ( A + 1 ) <_ B ) /\ B < C ) -> ( A + 1 ) < C ) $=
    ( cr wcel wa c1 caddc co cle wbr clt vm cv wceq wex cvv ovex a1i elisset syl simpr simpl id 1re readdcld eqeltrd jca eqbrtrd lelttrd breq1d mpbid ex exlimdv mpd ) ADEZBDEZFZCDEZFZAGHIZBJKZFZBCLKZFZMNZVAOZMPZVACLKZVEVAQEZVHVJVEAGHRSMVAQTUAVEVGVIMVEVGVIVEVGFZVFCLKVIVKVFBCVKVFVADVEVGUBZVKAGVKVEUPVEVGUCZVEVCUPVCVDUCZVCUTUPUTVBUCZUTURUPURUSUCZURUPUPUPUQUCZUPUDZUAZUAZUAZUAZUAZGDEZVKUESZUFZUGZVKVEUQVMVEVCUQVNVCUTUQVOUTURUQVPUPUQUBUAUAUAUAVKVEUSVMVEVCUSVNVCUTUSVOURUSUBUAUAUAVKVFVABJVKVGVFDEZFVGVKVGWHVLWGUHVGWHUCUAVKVEVBVMVEVCVBVNUTVBUBUAUAUIVKVEVDVMVCVDUBUAUJVKVFVACLVLUKULUMUNUO $.
$}
