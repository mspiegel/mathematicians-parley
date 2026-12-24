$( tests/elaborator/a-claim-followed-by-is-also/an-even-square-written-out, elaborated from tests/elaborator/a-claim-followed-by-is-also.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k p $.
  $d A j k p $.
  tests.elaborator.a-claim-followed-by-is-also.an-even-square-written-out $p |- ( ( A e. NN /\ ( A e. NN /\ E. k e. NN A = ( ( 2 x. k ) ^ 2 ) ) ) -> E. j e. NN A = ( ( 2 x. j ) ^ 2 ) ) $=
    ( cn wcel c2 cv cmul co cexp wceq wrex wa simpr wb biid a1i mpbid simpld simprd vp id oveq2d oveq1d eqeq2d cbvrexvw bitr4i jca ) ADEZUIAFCGZHIZFJIZKZCDLZMZMZUIAFBGZHIZFJIZKZBDLZUPUIVAUPUIUNUPUOUOUIUONZUOUOOZUPUOPZQZRZSUPUNVAUPUIUNVFTUNVAOUPUNAFUAGZHIZFJIZKZUADLVAUMVJCUADUJVGKZULVIAVKUKVHFJVKUJVGFHVKUBUCUDUEUFUTVJBUADUQVGKZUSVIAVLURVHFJVLUQVGFHVLUBUCUDUEUFUGQRUHT $.
$}
