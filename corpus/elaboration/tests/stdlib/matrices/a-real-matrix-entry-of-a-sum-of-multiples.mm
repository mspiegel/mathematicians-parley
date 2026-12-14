$( tests/stdlib/matrices/a-real-matrix-entry-of-a-sum-of-multiples, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  $d E k $.
  $d F k $.
  $d G k $.
  tests.stdlib.matrices.a-real-matrix-entry-of-a-sum-of-multiples $p |- ( ( ( ( ( ( ( A e. NN /\ B e. ZZ ) /\ C e. ZZ ) /\ D : ( B ... C ) --> RR ) /\ E : ( B ... C ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ F e. ( 1 ... A ) ) /\ G e. ( 1 ... A ) ) -> ( F ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { ( D ` k ) } ) oF x. ( E ` k ) ) ) ) G ) = sum_ k e. ( B ... C ) ( ( D ` k ) x. ( F ( E ` k ) G ) ) ) $=
    ( cn wcel cz wa cfz co cr wf c1 cxp cmap cv cfv cfn fzfi a1i cc simpl simpr syl wss ax-resscn fssd ffvelcdmda gmrcmapss gmcentsum ) AIJZBKJZLZCKJZLZBCMNZODPZLZUTOQAMNZVCRZSNZFPZLZGVCJZLZHVCJZLZUTETZFUAEGHVCVLDUAVCUBJVKQAUCUDUTUBJVKBCUCUDVKUTUEVLDVKUTOUEDVKVIVAVIVJUFZVIVGVAVGVHUFZVGVBVAVBVFUFUSVAUGUHUHUHOUEUIVKUJUDUKULVKUTUEVDSNZVLFVKUTVEVOFVKVIVFVMVIVGVFVNVBVFUGUHUHVEVOUIVKVDUMUDUKULVKVIVHVMVGVHUGUHVIVJUGUN $.
$}
