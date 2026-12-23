$( tests/elaborator/reading-sentences/a-second-sentence-unfolded, elaborated from tests/elaborator/reading-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  tests.elaborator.reading-sentences.a-second-sentence-unfolded $p |- ( ( ( A e. RR /\ B e. ZZ ) /\ ( A = 1 /\ 2 || B ) ) -> E. k e. ZZ B = ( 2 x. k ) ) $=
    ( cr wcel cz wa c1 wceq c2 cdvds wbr cv cmul co wrex simpr syl gevenform sylib ) ADEZBFEZGZAHIZJBKLZGZGZUEBJCMNOICFPUGUFUEUCUFQUDUEQRCBST $.
$}
