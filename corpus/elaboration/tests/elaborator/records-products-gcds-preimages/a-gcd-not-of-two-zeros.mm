$( tests/elaborator/records-products-gcds-preimages/a-gcd-not-of-two-zeros, elaborated from tests/elaborator/records-products-gcds-preimages.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.records-products-gcds-preimages.a-gcd-not-of-two-zeros $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ -. ( A = 0 /\ B = 0 ) ) -> ( A gcd B ) e. NN ) $=
    ( cz wcel wa cc0 wceq wn cgcd co cn simpl id syl simpr jca gcdn0cl ) ACDZBCDZEZAFGZBFGZEZHZEZUEABIJKDUETUDUERSUETRTUDLZTRRRSLRMNNUETSUFRSONPTUDOPABQN $.
$}
