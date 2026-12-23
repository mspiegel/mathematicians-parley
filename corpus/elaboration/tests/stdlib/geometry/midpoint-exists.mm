$( tests/stdlib/geometry/midpoint-exists, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  tests.stdlib.geometry.midpoint-exists $p |- ( ( ( A e. CC /\ B e. CC ) /\ -. A = B ) -> E. m e. CC ( ( A =/= m /\ ( ( B - m ) / ( A - m ) ) e. RR /\ ( ( B - m ) / ( A - m ) ) < 0 ) /\ ( abs ` ( A - m ) ) = ( abs ` ( m - B ) ) ) ) $=
    ( cc wcel wa wceq wn wne cv cmin co cdiv cr cc0 clt wbr w3a cabs cfv wrex simpl id syl simpr jca wb df-ne a1i mpbird gmidex ) ADEZBDEZFZABGZHZFZUNABIZFACJZIBUSKLZAUSKLZMLZNEVBOPQRVASTUSBKLSTGFCDUAUQUNURUQULUMUQUNULUNUPUBZUNULULULUMUBULUCUDUDUQUNUMVCULUMUEUDUFUQURUPUNUPUEURUPUGUQABUHUIUJUFCABUKUD $.
$}
