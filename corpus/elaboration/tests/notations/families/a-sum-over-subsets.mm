$( tests/notations/families/a-sum-over-subsets, elaborated from tests/notations/families.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m s x $.
  $d A m s x $.
  $d B m s x $.
  tests.notations.families.a-sum-over-subsets $p |- ( ( ( A e. _V /\ B e. ~P ~P A ) /\ B e. Fin ) -> sum_ s e. B 1 = ( ( # ` B ) x. 1 ) ) $=
    ( cvv wcel cpw wa cfn c1 vx csu chash cfv cmul co wceq cc simpr ax-1cn a1i jca fsumconst syl wb vm cv eqid cbvsumv eqeq1i bitr4i mpbid ) ADEZBAFZFZEZGZBHEZGZBIJKZBLMZINOZPZBICKZVAPZURUQIQEZGVBURUQVEUPUQRVEURSTUABIJUBUCVBVDUDURVBBIUEKZVAPVDUSVFVABIIJUEIIPZJUFUEUFZPIUGZTUHUIVCVFVABIICUEVGCUFVHPVITUHUIUJTUK $.
$}
