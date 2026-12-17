$( tests/elaborator/identity-elements/range-from-zero-plus-one/dropped, elaborated from tests/elaborator/identity-elements/range-from-zero-plus-one.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.range-from-zero-plus-one.dropped $p |- ( ( ( A e. NN /\ B e. ZZ ) /\ B e. ( ( 0 + 1 ) ... A ) ) -> ( B + 1 ) e. NN ) $=
    ( cn wcel cz wa cc0 c1 caddc co cfz simpr cc wceq ax-1cn a1i addlid syl oveq1d eleq2d mpbid elfznn 1nn nnaddcld ) ACDZBEDZFZBGHIJZAKJZDZFZBHUKBHAKJZDZBCDUKUJUMUGUJLUKUIULBUKUHHAKUKHMDZUHHNUNUKOPHQRSTUABAUBRHCDUKUCPUD $.
$}
