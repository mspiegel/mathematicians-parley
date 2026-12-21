$( tests/elaborator/a-symbol-define-read-at-a-point/a-symbol-define-read-at-a-point, elaborated from tests/elaborator/a-symbol-define-read-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j m t x $.
  $d A j m t x $.
  $d B j m t x $.
  tests.elaborator.a-symbol-define-read-at-a-point.a-symbol-define-read-at-a-point $p |- ( ( ( A : RR --> RR /\ B e. RR ) /\ 0 < B ) -> ( ( m e. { x e. RR | 0 < x } |-> ( ( A ` m ) / 2 ) ) ` B ) = ( ( A ` B ) / 2 ) ) $=
    ( cr wf wcel wa cc0 clt wbr cfv c2 cdiv co wceq cv crab cmpt eqid a1i cvv id fveq2d oveq1d vt simpl simpr syl jca wb breq2d elrab mpbird vj cbvrabv eleq2i bitri mpbid ovex fvmptd3 eqcomd eqeq1d ) EEBFZCEGZHZICJKZHZCBLZMNOZVJPZCDIAQZJKZAERZDQZBLZMNOZSZLZVJPVKVHVJTUAVHVJVSVJVHVSVJVHDCVQVJVNVRUBVRTVOCPZVPVIMNVTVOCBVTUCUDUEVHCIUFQZJKZUFERZGZCVNGZVHWDVEVGHZVHVEVGVHVFVEVFVGUGVDVEUHUIVFVGUHUJWDWFUKVHWBVGUFCEWACPZWACIJWGUCULUMUAUNWDWEUKVHWDCIUOQZJKZUOERZGWEWCWJCWBWIUFUOEWAWHPZWAWHIJWKUCULUPUQWJVNCWIVMUOAEWHVLPZWHVLIJWLUCULUPUQURUAUSVJUBGVHVIMNUTUAVAVBVCUS $.
$}
