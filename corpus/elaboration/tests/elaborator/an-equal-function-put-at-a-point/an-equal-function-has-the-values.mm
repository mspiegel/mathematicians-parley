$( tests/elaborator/an-equal-function-put-at-a-point/an-equal-function-has-the-values, elaborated from tests/elaborator/an-equal-function-put-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  tests.elaborator.an-equal-function-put-at-a-point.an-equal-function-has-the-values $p |- ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ B = C ) /\ A. x e. A 0 < ( B ` x ) ) -> A. x e. A 0 < ( C ` x ) ) $=
    ( cr cpw wcel wf wa wceq cc0 cv cfv clt wbr wral simpr vm wb vk id fveq2d breq2d cbvralvw bitr4i a1i simpl syl fveq1d ralbidva bitrd mpbid ) BEFZGZBECHZIZBEDHZIZCDJZIZKALZCMZNOZABPZIZVDKVADMZNOZABPZUTVDQVEVDKRLZDMZNOZRBPZVHVEVDKVICMZNOZRBPZVLVDVOSVEVDKTLZCMZNOZTBPVOVCVRATBVAVPJZVBVQKNVSVAVPCVSUAZUBUCUDVNVRRTBVIVPJZVMVQKNWAVIVPCWAUAZUBUCUDUEUFVEVNVKRBVEVIBGZIZVMVJKNWDVICDWDVEUSVEWCUGVEUTUSUTVDUGURUSQUHUHUIUCUJUKVLVHSVEVLKVPDMZNOZTBPVHVKWFRTBWAVJWEKNWAVIVPDWBUBUCUDVGWFATBVSVFWEKNVSVAVPDVTUBUCUDUEUFUKUL $.
$}
