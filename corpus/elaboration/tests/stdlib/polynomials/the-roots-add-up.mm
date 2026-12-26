$( tests/stdlib/polynomials/the-roots-add-up, elaborated from tests/stdlib/polynomials.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/polynomials/sum-of-roots.mm $]

${
  $d j k $.
  $d A j k $.
  $d B j k $.
  $d C j k $.
  tests.stdlib.polynomials.the-roots-add-up $p |- ( ( ( ( A e. NN /\ B : NN0 --> RR ) /\ ( C : ( 1 ... A ) --> RR /\ C : ( 1 ... A ) -1-1-> RR ) ) /\ A. k e. ( 1 ... A ) sum_ j e. ( 0 ... A ) ( ( B ` j ) x. ( ( C ` k ) ^ ( A - j ) ) ) = 0 ) -> ( ( B ` 0 ) x. sum_ k e. ( 1 ... A ) ( C ` k ) ) = -u ( B ` 1 ) ) $=
    ( cn wcel cn0 cr wf wa c1 cfz co wf1 cc0 cv cfv cmin cexp cmul csu wceq wral cneg simpl id syl simpr jca simpld stdlib.polynomials.sum-of-roots ) AFGZHIBJZKZLAMNZICJZUPICOZKZKZPAMNZDQZBRZEQZCRZAVBSNZTNZUANZDUBZPUCZEUPUDZKZVLPBRUPVEEUBUANLBRUEUCVLUTVKVLUOUSVLUMUNVLUTUMUTVKUFZUTUOUMUOUSUFZUOUMUMUMUNUFUMUGUHUHUHVLUTUNVMUTUOUNVNUMUNUIUHUHUJVLUQURVLUQURVLUTUSVMUOUSUIZUHZUKVLUSURVPUQURUIUHUJUJUTVKUIUJABCDEULUH $.
$}
