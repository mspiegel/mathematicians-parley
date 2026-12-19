$( tests/elaborator/reading-sentences/a-second-sentence-unfolded, elaborated from tests/elaborator/reading-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  tests.elaborator.reading-sentences.a-second-sentence-unfolded $p |- ( ( ( A e. RR /\ B e. ZZ ) /\ ( A = 1 /\ 2 || B ) ) -> E. k e. ZZ B = ( 2 x. k ) ) $=
    ( cr wcel cz wa c1 wceq c2 cdvds wbr cv cmul co wrex simpr syl gevenform sylib ) ADEZBFEZGZAHIZJBKLZGZGZUEBJCMNOICFPUGUFUEUCUFQUDUEQRCBST $.
$}
