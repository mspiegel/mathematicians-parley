$( proofs/annals/unit-conjecture/a-coefficient-unchanged, elaborated from proofs/annals/unit-conjecture.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ proofs/annals/unit-conjecture/bits-that-agree-modulo-two.mm $]

${
  proofs.annals.unit-conjecture.a-coefficient-unchanged $p |- ( ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) /\ D e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) /\ if ( ( D ` B ) = ( 0g ` ( Z/nZ ` 2 ) ) , 0 , 1 ) = 0 ) -> if ( ( ( C ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) D ) ` B ) = ( 0g ` ( Z/nZ ` 2 ) ) , 0 , 1 ) = if ( ( C ` B ) = ( 0g ` ( Z/nZ ` 2 ) ) , 0 , 1 ) ) $=
    ( cgrp wcel cbs cfv wa c2 czn cmnring co c0g wceq cc0 c1 cif cplusg cpr caddc cmin cdvds wbr w3a simpl id syl simpr simpld simprd rwadd 3jca grcof jca grcofadd proofs.annals.unit-conjecture.bits-that-agree-modulo-two ) AEFZBAGHZFZIZCJKHZALMZGHZFZIZDVDFZIZBDHZVBNHZOZPQRZPOZIZBCDVCSHZMZHZVJOZPQRZPQTZFZBCHZVJOZPQRZVTFZIZVLVTFZIZVMIZJVSWDVLUAMZUBMZUCUDZIVSWDOVNWIWLVNWHVMVNWFWGVNWAWEVNURUTVPVDFZUEWAVNURUTWMVNVHURVHVMUFZVHVFURVFVGUFZVFVAURVAVEUFZVAURURURUTUFZURUGZUHZUHZUHZUHZVNVHUTWNVHVFUTWOVFVAUTWPURUTUIZUHZUHZUHZVNCADVNURUTVNVAVEVNVFVGVNVHVMVNUGZUJZUJZUJUJVNVAVEXIUKVNVFVGXHUKULUMBVPAUNUHVNURUTVEUEWEVNURUTVEXBXFVNVHVEWNVHVFVEWOVAVEUIZUHZUHZUMBCAUNUHUOVNURUTVGUEWGVNURUTVGXBXFVNVHVGWNVFVGUIZUHZUMBDAUNUHUOVHVMUIUOVNURUTVEVGIZUEWLVNURUTXOXBXFVNVEVGXLXNUOUMBCADUPUHUOVSWDVLUQUH $.
$}
