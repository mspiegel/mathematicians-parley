$( tests/elaborator/identity-elements/range-from-zero-plus-one/control, elaborated from tests/elaborator/identity-elements/range-from-zero-plus-one.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.range-from-zero-plus-one.control $p |- ( ( ( A e. NN /\ B e. ZZ ) /\ B e. ( 1 ... A ) ) -> ( B + 1 ) e. NN ) $=
    ( cn wcel cz wa c1 cfz co simpr elfznn syl 1nn a1i nnaddcld ) ACDZBEDZFZBGAHIZDZFZBGUATBCDRTJBAKLGCDUAMNO $.
$}
