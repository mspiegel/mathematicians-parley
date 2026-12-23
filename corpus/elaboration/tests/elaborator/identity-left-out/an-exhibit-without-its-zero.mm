$( tests/elaborator/identity-left-out/an-exhibit-without-its-zero, elaborated from tests/elaborator/identity-left-out.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A q $.
  $d B q $.
  $d C q $.
  tests.elaborator.identity-left-out.an-exhibit-without-its-zero $p |- ( ( ( ( A e. ZZ /\ B e. NN ) /\ C e. ZZ ) /\ ( C x. B ) = A ) -> E. q e. ZZ ( ( q x. B ) + 0 ) = A ) $=
    ( cz wcel cn wa cmul co wceq cc0 caddc cv wrex simpl simpr syl cc zcn nncn mulcld addrid eqcomd eqeq1d mpbid jca id oveq1d rspcev ) AEFZBGFZHZCEFZHZCBIJZAKZHZUNUPLMJZAKZHDNZBIJZLMJZAKZDEOURUNUTURUOUNUOUQPZUMUNQZRZURUQUTUOUQQURUPUSAURUSUPURUPSFUSUPKURCBURUNCSFVGCTRURULBSFURUOULVEUOUMULUMUNPUKULQRRBUARUBUPUCRUDUEUFUGVDUTDCEVACKZVCUSAVHVBUPLMVHVACBIVHUHUIUIUEUJR $.
$}
