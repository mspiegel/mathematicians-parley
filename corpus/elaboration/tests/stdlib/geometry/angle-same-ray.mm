$( tests/stdlib/geometry/angle-same-ray, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.angle-same-ray $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( B = C \/ ( ( D - B ) / ( C - B ) ) e. RR ) ) /\ 0 < ( ( Im ` ( ( D - B ) / ( A - B ) ) ) x. ( Im ` ( ( C - B ) / ( A - B ) ) ) ) ) -> ( abs ` ( ( A - B ) ang ( D - B ) ) ) = ( abs ` ( ( A - B ) ang ( C - B ) ) ) ) $=
    ( cc wcel wa wceq cmin co cdiv cr wo cc0 cim cfv cmul clt wbr cang cabs simpl id syl simpr jca gangsameray ) AEFZBEFZGZCEFZGZDEFZGZBCHZDBIJZCBIJZKJZLFZMZGZNUPABIJZKJZOPZUQVBKJZOPZQJZRSZGZVIVBUPTJUAPVBUQTJUAPHVIVAVHVIUNUTVIULUMVIUJUKVIUHUIVIVAUHVAVHUBZVAUNUHUNUTUBZUNULUHULUMUBZULUJUHUJUKUBZUJUHUHUHUIUBUHUCUDUDUDUDUDVIVAUIVJVAUNUIVKUNULUIVLULUJUIVMUHUIUEUDUDUDUDUFVIVAUKVJVAUNUKVKUNULUKVLUJUKUEUDUDUDUFVIVAUMVJVAUNUMVKULUMUEUDUDUFVIVAUTVJUNUTUEUDUFVAVHUEUFBCADUGUD $.
$}
