$( tests/elaborator/identity-elements/range-from-zero-plus-one/dropped, elaborated from tests/elaborator/identity-elements/range-from-zero-plus-one.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.range-from-zero-plus-one.dropped $p |- ( ( ( A e. NN /\ B e. ZZ ) /\ B e. ( ( 0 + 1 ) ... A ) ) -> ( B + 1 ) e. NN ) $=
    ( cn wcel cz wa cc0 c1 caddc co cfz simpr cc wceq ax-1cn a1i addlid syl oveq1d eleq2d mpbid elfznn 1nn nnaddcld ) ACDZBEDZFZBGHIJZAKJZDZFZBHUKBHAKJZDZBCDUKUJUMUGUJLUKUIULBUKUHHAKUKHMDZUHHNUNUKOPHQRSTUABAUBRHCDUKUCPUD $.
$}
