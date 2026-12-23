$( tests/stdlib/counting/binomial-coefficient, elaborated from tests/stdlib/counting.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.counting.binomial-coefficient $p |- ( ( ( A e. NN0 /\ B e. ZZ ) /\ B e. ( 0 ... A ) ) -> ( A _C B ) = ( ( ! ` A ) / ( ( ! ` ( A - B ) ) x. ( ! ` B ) ) ) ) $=
    ( cn0 wcel cz wa cc0 cfz co cmin cbc cfa cfv cmul cdiv wceq simpr fznn0sub syl bcval2 jca simprd ) ACDZBEDZFZBGAHIZDZFZABJIZCDZABKIZALMZUILMZBLMZNIZOIZPZUHUJUQUHUGUJUEUGQZBGARSUHUGUQURBATSUAUB $.
$}
