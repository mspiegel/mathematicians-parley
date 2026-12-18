$( tests/elaborator/identity-elements/range-from-zero-plus-one/control, elaborated from tests/elaborator/identity-elements/range-from-zero-plus-one.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.range-from-zero-plus-one.control $p |- ( ( ( A e. NN /\ B e. ZZ ) /\ B e. ( 1 ... A ) ) -> ( B + 1 ) e. NN ) $=
    ( cn wcel cz wa c1 cfz co simpr elfznn syl 1nn a1i nnaddcld ) ACDZBEDZFZBGAHIZDZFZBGUATBCDRTJBAKLGCDUAMNO $.
$}
