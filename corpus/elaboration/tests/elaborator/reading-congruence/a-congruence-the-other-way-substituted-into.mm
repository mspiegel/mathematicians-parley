$( tests/elaborator/reading-congruence/a-congruence-the-other-way-substituted-into, elaborated from tests/elaborator/reading-congruence.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.reading-congruence.a-congruence-the-other-way-substituted-into $p |- ( ( ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ D e. NN ) /\ D || ( B - A ) ) /\ A = C ) -> D || ( C - B ) ) $=
    ( cz wcel wa cn cmin co cdvds wbr wceq simpl simpr syl nnz id gcongcomd mpbid oveq1d breq2d ) AEFZBEFZGZCEFZGZDHFZGZDBAIJZKLZGZACMZGZDABIJZKLZDCBIJZKLUNUKUPUNULUKULUMNZUIUKOPUNBADUNUHDEFUNULUHURULUIUHUIUKNZUGUHOPPDQPUNULUDURULUIUDUSUIUGUDUGUHNZUGUEUDUEUFNZUCUDOPPPPUNULUCURULUIUCUSUIUGUCUTUGUEUCVAUEUCUCUCUDNUCRPPPPPSTUNUOUQDKUNACBIULUMOUAUBT $.
$}
