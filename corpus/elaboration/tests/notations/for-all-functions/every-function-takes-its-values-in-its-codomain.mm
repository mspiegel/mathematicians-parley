$( tests/notations/for-all-functions/every-function-takes-its-values-in-its-codomain, elaborated from tests/notations/for-all-functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d f k m $.
  $d A f k m $.
  $d B f k m $.
  $d C f k m $.
  tests.notations.for-all-functions.every-function-takes-its-values-in-its-codomain $p |- ( ( ( A e. _V /\ B e. _V ) /\ C e. A ) -> A. f e. ( B ^m A ) ( f ` C ) e. B ) $=
    ( cvv wcel wa vm cv cfv cmap co wral wf simpr elmapi syl simpl jca ffvelcdm ralrimiva wb vk wceq id fveq1d eleq1d cbvralvw bitr4i a1i mpbid ) AEFZBEFZGZCAFZGZCHIZJZBFZHBAKLZMZCDIZJZBFZDUTMZUPUSHUTUPUQUTFZGZABUQNZUOGUSVGVHUOVGVFVHUPVFOUQBAPQVGUPUOUPVFRUNUOOQSABCUQTQUAVAVEUBUPVACUCIZJZBFZUCUTMVEUSVKHUCUTUQVIUDZURVJBVLCUQVIVLUEUFUGUHVDVKDUCUTVBVIUDZVCVJBVMCVBVIVMUEUFUGUHUIUJUK $.
$}
