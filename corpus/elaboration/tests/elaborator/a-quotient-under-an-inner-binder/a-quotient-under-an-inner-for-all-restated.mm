$( tests/elaborator/a-quotient-under-an-inner-binder/a-quotient-under-an-inner-for-all-restated, elaborated from tests/elaborator/a-quotient-under-an-inner-binder.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d m x $.
  $d A m x $.
  $d B m x $.
  $d C m x $.
  $d D m x $.
  tests.elaborator.a-quotient-under-an-inner-binder.a-quotient-under-an-inner-for-all-restated $p |- ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) /\ A. x e. A -. ( C ` x ) = 0 ) /\ D e. A ) /\ E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - D ) ) < m -> ( abs ` ( ( ( B ` x ) / ( C ` x ) ) - ( ( B ` D ) / ( C ` D ) ) ) ) < 1 ) ) ) -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - D ) ) < m -> ( abs ` ( ( ( B ` x ) / ( C ` x ) ) - ( ( B ` D ) / ( C ` D ) ) ) ) < 1 ) ) ) $=
    ( cr cpw wcel wf wa cv cfv cc0 wceq wn wral clt wbr cmin co cabs cdiv c1 wi wrex simpr ) BGHIBGCJKBGDJKALZDMZNOPABQKEBIKNFLZRSUHETUAUBMUJRSUHCMUIUCUAECMEDMUCUATUAUBMUDRSUEABQKFGUFUG $.
$}
