$( tests/elaborator/riemann-integral/integral-names-its-interval, elaborated from tests/elaborator/riemann-integral.proof by parley build.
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
  tests.elaborator.riemann-integral.integral-names-its-interval $p |- ( ( ( ( ( A : RR --> RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ ( ( B [,] C ) C_ dom A /\ A. i e. RR ( 0 < i -> E. j e. RR ( 0 < j /\ A. n e. NN A. x e. ( RR ^m ( 0 ... n ) ) A. t e. ( RR ^m ( 1 ... n ) ) ( ( ( ( x ` 0 ) = B /\ ( x ` n ) = C ) /\ A. k e. ( 1 ... n ) ( ( ( x ` ( k - 1 ) ) <_ ( t ` k ) /\ ( t ` k ) <_ ( x ` k ) ) /\ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) < j ) ) -> ( abs ` ( sum_ m e. ( 1 ... n ) ( ( A ` ( t ` m ) ) x. ( ( x ` m ) - ( x ` ( m - 1 ) ) ) ) - D ) ) < i ) ) ) ) ) -> ( ( B [,] C ) C_ dom A /\ A. i e. RR ( 0 < i -> E. j e. RR ( 0 < j /\ A. n e. NN A. x e. ( RR ^m ( 0 ... n ) ) A. t e. ( RR ^m ( 1 ... n ) ) ( ( ( ( x ` 0 ) = B /\ ( x ` n ) = C ) /\ A. k e. ( 1 ... n ) ( ( ( x ` ( k - 1 ) ) <_ ( t ` k ) /\ ( t ` k ) <_ ( x ` k ) ) /\ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) < j ) ) -> ( abs ` ( sum_ m e. ( 1 ... n ) ( ( A ` ( t ` m ) ) x. ( ( x ` m ) - ( x ` ( m - 1 ) ) ) ) - D ) ) < i ) ) ) ) ) $=
    ( cr wf wcel wa cicc co cdm wss cc0 cv clt wbr cfv wceq c1 cmin cle cfz wral cmul csu cabs wi cmap cn wrex simpr ) LLCMDLNOELNOFLNODEPQCRSTGUAZUBUCTHUAZUBUCTAUAZUDDUEKUAZVAUDEUEOIUAZUFUGQZVAUDZVCBUAZUDZUHUCVGVCVAUDZUHUCOVHVEUGQUTUBUCOIUFVBUIQZUJOVIJUAZVFUDCUDVJVAUDVJUFUGQVAUDUGQUKQJULFUGQUMUDUSUBUCUNBLVIUOQUJALTVBUIQUOQUJKUPUJOHLUQUNGLUJOUR $.
$}
