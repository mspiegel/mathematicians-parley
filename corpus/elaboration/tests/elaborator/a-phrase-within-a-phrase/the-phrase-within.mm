$( tests/elaborator/a-phrase-within-a-phrase/the-phrase-within, elaborated from tests/elaborator/a-phrase-within-a-phrase.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  tests.elaborator.a-phrase-within-a-phrase.the-phrase-within $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ ( ( B < A /\ A < C ) /\ E. k e. ZZ A = ( 2 x. k ) ) ) -> ( B < A /\ A < C ) ) $=
    ( cz wcel wa clt wbr c2 cv cmul co wceq wrex simpr wb biid a1i mpbid simpld ) AEFZBEFZGZCEFZGZBAHIZACHIZGZAJDKZLMZNZDEOZGZGZUIUMUOUNUNUFUNPUNUNQUOUNRSTUA $.
$}
