$( tests/stdlib/polynomials/a-polynomial-differentiable-on-the-reals, elaborated from tests/stdlib/polynomials.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/polynomials/polynomial-on-the-reals.mm $]

${
  $d a c i j k m n p q x z $.
  $d A a c i j k m n p q x z $.
  $d B a c i j k m n p q x z $.
  tests.stdlib.polynomials.a-polynomial-differentiable-on-the-reals $p |- ( ( ( ( A : CC --> CC /\ E. n e. NN0 E. a e. ( ZZ ^m ( 0 ... n ) ) A. z e. CC ( A ` z ) = sum_ k e. ( 0 ... n ) ( ( a ` k ) x. ( z ^ k ) ) ) /\ B : RR --> RR ) /\ A. p e. RR ( B ` p ) = ( A ` p ) ) -> A. c e. RR E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) $=
    ( cc wf cv cfv cc0 cfz co cexp cmul csu wceq wral cz cmap wrex cn0 wa cr cdm wss clt wbr cmin cabs wi caddc cioo cdiv vq crab vi crio cmpt simpl id syl simpr jca stdlib.polynomials.polynomial-on-the-reals simpld simprd ) LLCMZBNZCOZPHNZQRZFNZJNZOZVNVRSRZTRZFUAZUBZBLUCZJUDVQUERZUFZHUGUFZUHZUIUIDMZUHZINZDOZWLCOZUBZIUIUCZUHZUIDUJZUKZPVRULUMZPGNZULUMZANZKNZUNRZUOOZXAULUMZXCDOZXDDOZUNRZUOOZVRULUMZUPZAUIUCZUHZGUIUFZUPZFUIUCZKUIUCZUHZWTXBXDXAUNRZXDXAUQRZURRZWRUKZUHZPXFULUMZXGUHZXJXEUSRZENZUNRZUOOZVRULUMZUPZAUIUCZUHZGUIUFZUPZFUIUCZEUIUFZKUIUCZWQXTYTUHZUIUIUTYSKUIVAZWTXBUTNZXAUNRZUUCXAUQRZURRZWRUKZUHZPXCUUCUNRZUOOZULUMZUUJXAULUMZUHZXHUUCDOZUNRZUUIUSRZVBNZUNRZUOOZVRULUMZUPZAUIUCZUHZGUIUFZUPZFUIUCZVBUIVCZVDZMZWQUUAUVIUHZUIUVHUJZUKZWTXBXGXCUVHOZXDUVHOZUNRZUOOZVRULUMZUPZAUIUCZUHZGUIUFZUPZFUIUCZKUIUCZUHZWQWQUVJUWEUHWQWKWPWQWIWJWQVMWHWQWKVMWKWPVEZWKWIVMWIWJVEZWIVMVMVMWHVEVMVFVGVGVGWQWKWHUWFWKWIWHUWGVMWHVHVGVGVIWQWKWJUWFWIWJVHVGVIWKWPVHVIABCDVBEFGHUTIJKVJVGVKVKVL $.
$}
