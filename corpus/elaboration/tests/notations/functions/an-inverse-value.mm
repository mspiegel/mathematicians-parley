$( tests/notations/functions/an-inverse-value, elaborated from tests/notations/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A x $.
  tests.notations.functions.an-inverse-value $p |- ( ( ( A : RR --> RR /\ A : RR -1-1-> RR ) /\ A. x e. RR ( A ` x ) = ( ( 2 x. x ) + 1 ) ) -> ( `' A ` 7 ) = 3 ) $=
    ( cr wf wf1 wa cv cfv c2 cmul co c1 caddc wceq wral c3 ccnv c7 wcel simpl id syl simpr 3re a1i jca gf1cnvfv1 wi fveq2d oveq2d oveq1d eqeq12d rspcv mpd c6 eqid oveq12i 2t3e6 eqtri 6p1e7 eqtr4i eqtrd eqeq1d mpbid ) CCBDZCCBEZFZAGZBHZIVHJKZLMKZNZACOZFZPBHZBQZHZPNZRVPHZPNVNVFPCSZFVRVNVFVTVNVGVFVNVGVGVGVMTVGUAUBVEVFUCUBVTVNUDUEZUFCCPBUGUBVNVQVSPVNVORVPVNVOIPJKZLMKZRVNVMVOWCNZVGVMUCVNVTVMWDUHWAVLWDAPCVHPNZVIVOVKWCWEVHPBWEUAZUIWEVJWBLMWEVHPIJWFUJUKULUMUBUNWCRNVNWCRRWCUOLMKRWBUOLLMWBWBUOIIPPJIUPPUPUQURUSLUPUQUTUSRUPVAUEVBUIVCVD $.
$}
