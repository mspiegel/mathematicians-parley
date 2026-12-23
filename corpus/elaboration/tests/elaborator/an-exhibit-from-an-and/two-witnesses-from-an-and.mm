$( tests/elaborator/an-exhibit-from-an-and/two-witnesses-from-an-and, elaborated from tests/elaborator/an-exhibit-from-an-and.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d x y $.
  $d A x y $.
  $d B x y $.
  $d C x y $.
  tests.elaborator.an-exhibit-from-an-and.two-witnesses-from-an-and $p |- ( ( ( A e. _V /\ B e. A ) /\ C e. ( A \ { B } ) ) -> E. x e. A E. y e. A -. x = y ) $=
    ( cvv wcel wa csn cdif cv wceq wn wrex simpl simpr syl wne eldifsn sylib wb df-ne a1i anbi2d mpbid simpld simprd jca neqcomd id eqeq2d notbid rspcev eqeq1d rexbidva ) CFGZDCGZHZECDIZJZGZHZUQDBKZLZMZBCNZHAKZVCLZMZBCNZACNVBUQVFVBURUQURVAOUPUQPQVBECGZDELZMZHVFVBVKVMVBVKEDLZMZHZVKVBVKVOVBVKVOVBVKEDRZHZVPVBVAVRURVAPZECDSZTZVBVQVOVKVQVOUAZVBEDUBZUCZUDZUEZUFZVBVKVOWFUGZUHZVKVOOQVBEDVBVPVOWIVKVOPQUIUHVEVMBECVCELZVDVLWJVCEDWJUJUKULUMQUHVJVFADCVGDLZVIVEBCWKVCCGZHZVHVDWMVGDVCWMWKWKWKWLOWKUJQUNULUOUMQ $.
$}
