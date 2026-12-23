$( tests/stdlib/sums/range, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.sums.range $p |- ( ( ( A e. ZZ /\ B e. RR ) /\ B e. ( 1 ... A ) ) -> ( B e. NN /\ B <_ A ) ) $=
    ( cz wcel cr wa c1 cfz co cn cle wbr simpr wb simpl id syl fznn mpbid ) ACDZBEDZFZBGAHIZDZFZUDBJDZBAKLZFZUBUDMUETUDUHNUEUBTUBUDOUBTTTUAOTPQQBARQS $.
$}
