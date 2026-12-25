$( tests/elaborator/riemann-integral/integral-restated, elaborated from tests/elaborator/riemann-integral.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d i j k m n t x $.
  $d A i j k m n t x $.
  $d B i j k m n t x $.
  $d C i j k m n t x $.
  $d D i j k m n t x $.
  tests.elaborator.riemann-integral.integral-restated $p |- ( ( ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ A. i e. RR ( 0 < i -> E. j e. RR ( ( 0 < j /\ ( B [,] C ) C_ dom A ) /\ A. n e. NN A. x e. ( ( B [,] C ) ^m ( 0 ... n ) ) A. t e. ( ( B [,] C ) ^m ( 1 ... n ) ) ( ( ( ( ( x ` 0 ) = B /\ ( x ` n ) = C ) /\ A. k e. ( 1 ... n ) ( 0 <_ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) /\ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) < j ) ) /\ A. m e. ( 1 ... n ) ( ( x ` ( m - 1 ) ) <_ ( t ` m ) /\ ( t ` m ) <_ ( x ` m ) ) ) -> ( abs ` ( sum_ m e. ( 1 ... n ) ( ( A ` ( t ` m ) ) x. ( ( x ` m ) - ( x ` ( m - 1 ) ) ) ) - D ) ) < i ) ) ) ) -> A. i e. RR ( 0 < i -> E. j e. RR ( ( 0 < j /\ ( B [,] C ) C_ dom A ) /\ A. n e. NN A. x e. ( ( B [,] C ) ^m ( 0 ... n ) ) A. t e. ( ( B [,] C ) ^m ( 1 ... n ) ) ( ( ( ( ( x ` 0 ) = B /\ ( x ` n ) = C ) /\ A. k e. ( 1 ... n ) ( 0 <_ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) /\ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) < j ) ) /\ A. m e. ( 1 ... n ) ( ( x ` ( m - 1 ) ) <_ ( t ` m ) /\ ( t ` m ) <_ ( x ` m ) ) ) -> ( abs ` ( sum_ m e. ( 1 ... n ) ( ( A ` ( t ` m ) ) x. ( ( x ` m ) - ( x ` ( m - 1 ) ) ) ) - D ) ) < i ) ) ) ) $=
    ( cr wf wcel wa cc0 cv clt wbr cicc co cdm wss cfv wceq c1 cmin cle cfz wral cmul csu cabs wi cmap cn wrex simpr ) LLCMDLNOELNOFLNOPGQZRSPHQZRSDETUAZCUBUCOPAQZUDDUEKQZVBUDEUEOPIQZVBUDZVDUFUGUAZVBUDZUGUAZUHSVHUTRSOIUFVCUIUAZUJOJQZUFUGUAZVBUDZVJBQZUDZUHSVNVJVBUDZUHSOJVIUJOVIVNCUDVOVLUGUAUKUAJULFUGUAUMUDUSRSUNBVAVIUOUAUJAVAPVCUIUAUOUAUJKUPUJOHLUQUNGLUJUR $.
$}
