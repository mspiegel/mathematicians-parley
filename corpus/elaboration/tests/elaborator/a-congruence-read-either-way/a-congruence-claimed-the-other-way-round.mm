$( tests/elaborator/a-congruence-read-either-way/a-congruence-claimed-the-other-way-round, elaborated from tests/elaborator/a-congruence-read-either-way.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ proofs/wiedijk/divisibility-by-three/congruent-times.mm $]

${
  tests.elaborator.a-congruence-read-either-way.a-congruence-claimed-the-other-way-round $p |- ( ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ D e. NN ) /\ D || ( A - B ) ) -> D || ( ( B x. C ) - ( A x. C ) ) ) $=
    ( cz wcel wa cn cmin co cdvds wbr cmul simpl simpr syl id jca nnz gcongcomd mpbid proofs.wiedijk.divisibility-by-three.congruent-times ) AEFZBEFZGZCEFZGZDHFZGZDABIJZKLZGZUDUCGZUFGZUHGZDBAIJZKLZGDBCMJACMJIJKLULUOUQULUNUHULUMUFULUDUCULUIUDUIUKNZUIUGUDUGUHNZUGUEUDUEUFNZUCUDOZPZPZPZULUIUCURUIUGUCUSUGUEUCUTUEUCUCUCUDNZUCQZPZPZPZPZRULUIUFURUIUGUFUSUEUFOPPRULUIUHURUGUHOZPZRULUKUQUIUKOULABDULUHDEFVLDSPVJVDTUARBACDUBP $.
$}
