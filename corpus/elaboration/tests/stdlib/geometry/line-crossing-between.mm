$( tests/stdlib/geometry/line-crossing-between, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.line-crossing-between $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ ( A = C \/ ( ( D - A ) / ( C - A ) ) e. RR ) ) /\ ( ( Im ` ( ( C - A ) / ( B - A ) ) ) x. ( Im ` ( ( D - A ) / ( B - A ) ) ) ) < 0 ) -> ( C =/= A /\ ( ( D - A ) / ( C - A ) ) e. RR /\ ( ( D - A ) / ( C - A ) ) < 0 ) ) $=
    ( cc wcel wa wceq cmin co cdiv cr wo cim cfv cmul cc0 clt wbr wne w3a simpl id syl simpr jca glinecrossbet ) AEFZBEFZGZCEFZGZDEFZGZACHZDAIJZCAIJZKJZLFZMZGZUQBAIJZKJZNOZUPVBKJZNOZPJZQRSZGZVICATUSURQRSUAVIVAVHVIUNUTVIULUMVIUJUKVIUHUIVIVAUHVAVHUBZVAUNUHUNUTUBZUNULUHULUMUBZULUJUHUJUKUBZUJUHUHUHUIUBUHUCUDUDUDUDUDVIVAUIVJVAUNUIVKUNULUIVLULUJUIVMUHUIUEUDUDUDUDUFVIVAUKVJVAUNUKVKUNULUKVLUJUKUEUDUDUDUFVIVAUMVJVAUNUMVKULUMUEUDUDUFVIVAUTVJUNUTUEUDUFVAVHUEUFBACDUGUD $.
$}
