$( tests/elaborator/polynomials-with-integer-coefficients/a-polynomial-of-degree-three, elaborated from tests/elaborator/polynomials-with-integer-coefficients.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d a k n z $.
  $d A a k n z $.
  tests.elaborator.polynomials-with-integer-coefficients.a-polynomial-of-degree-three $p |- ( ( ( A : CC --> CC /\ E. n e. NN0 E. a e. ( ZZ ^m ( 0 ... n ) ) A. z e. CC ( A ` z ) = sum_ k e. ( 0 ... n ) ( ( a ` k ) x. ( z ^ k ) ) ) /\ ( deg ` A ) = 3 ) -> ( deg ` A ) = 3 ) $=
    ( cc wf cv cfv cc0 cfz co cexp cmul csu wceq wral cz cmap wrex cn0 wa cdgr c3 simpr ) FFBGAHZBIJDHZKLZCHZEHIUFUIMLNLCOPAFQERUHSLTDUATUBBUCIUDPUE $.
$}
