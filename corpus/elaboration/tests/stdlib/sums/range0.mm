$( tests/stdlib/sums/range0, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.sums.range0 $p |- ( ( ( A e. NN0 /\ B e. RR ) /\ B e. ( 0 ... A ) ) -> ( B e. NN0 /\ B <_ A ) ) $=
    ( cn0 wcel cr wa cc0 cfz co cle wbr simpr wb simpl id syl fznn0 mpbid ) ACDZBEDZFZBGAHIZDZFZUCBCDZBAJKZFZUAUCLUDSUCUGMUDUASUAUCNUASSSTNSOPPBAQPR $.
$}
