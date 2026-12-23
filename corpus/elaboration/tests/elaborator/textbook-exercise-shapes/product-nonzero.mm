$( tests/elaborator/textbook-exercise-shapes/product-nonzero, elaborated from tests/elaborator/textbook-exercise-shapes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.textbook-exercise-shapes.product-nonzero $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ -. A = 0 ) /\ -. B = 0 ) -> -. ( A x. B ) = 0 ) $=
    ( cr wcel wa cc0 wceq wn cmul co cc simpl id syl recn 0re a1i simpr wne wb df-ne mpbird c1 cexp eqidd exp1 eqcomd cn0 1nn0 expcld mullid eqtrd oveq12d ax-1cn mulcld mul02 eqtr4d mulcan2ad pm2.21dd ex pm2.01d ) ACDZBCDZEZAFGZHZEZBFGZHZEZABIJZFGZVJVLVLHZVJVLEZVEVMVNAFBVNVBAKDVNVJVBVJVLLZVJVGVBVGVILZVGVDVBVDVFLZVDVBVBVBVCLVBMNNNNAONVNFCDZFKDVRVNPQFONVNVCBKDZVNVJVCVOVJVGVCVPVGVDVCVQVBVCRZNZNZNZBOZNZVNBFSZVIVNVJVIVOVGVIRNWFVITVNBFUAQUBVNVKFFBIJZVJVLRVNWGFVNWGFFVNWGFUCBUCUDJZIJZIJZFVNFFBWIIVNFUEZVNBWHWIVNWHBVNVSWHBGWEBUFNUGVNWIWHVNWHKDWIWHGVNBUCWEUCUHDZVNUIQZUJZWHUKNUGULUMVNWIKDWJFGVNUCWHUCKDVNUNQWNUOWIUPNULWKUQUGULURVNVJVFVOVJVGVFVPVDVFRNNUSUTVA $.
$}
