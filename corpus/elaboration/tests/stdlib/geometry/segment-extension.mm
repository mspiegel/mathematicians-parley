$( tests/stdlib/geometry/segment-extension, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  tests.stdlib.geometry.segment-extension $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. RR ) /\ -. A = B ) /\ 0 < C ) -> E. m e. CC ( ( A =/= B /\ ( ( m - B ) / ( A - B ) ) e. RR /\ ( ( m - B ) / ( A - B ) ) < 0 ) /\ ( abs ` ( B - m ) ) = C ) ) $=
    ( cc wcel wa cr wceq wn cc0 clt wbr wne cv cmin co cdiv w3a cabs cfv wrex simpl id syl simpr jca wb df-ne a1i mpbird gextend ) AEFZBEFZGZCHFZGZABIZJZGZKCLMZGZUQABNZGZVAGVCDOZBPQZABPQZRQZHFVHKLMSBVEPQTUACIGDEUBVBVDVAVBUQVCVBUOUPVBUMUNVBUTUMUTVAUCZUTUQUMUQUSUCZUQUOUMUOUPUCZUOUMUMUMUNUCUMUDUEUEUEUEVBUTUNVIUTUQUNVJUQUOUNVKUMUNUFUEUEUEUGVBUTUPVIUTUQUPVJUOUPUFUEUEUGVBVCUSVBUTUSVIUQUSUFUEVCUSUHVBABUIUJUKUGUTVAUFUGDABCULUE $.
$}
