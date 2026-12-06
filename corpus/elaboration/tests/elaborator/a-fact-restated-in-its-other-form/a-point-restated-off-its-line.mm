$( tests/elaborator/a-fact-restated-in-its-other-form/a-point-restated-off-its-line, elaborated from tests/elaborator/a-fact-restated-in-its-other-form.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  tests.elaborator.a-fact-restated-in-its-other-form.a-point-restated-off-its-line $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. ( A = B \/ ( ( C - A ) / ( B - A ) ) e. RR ) ) -> -. C e. { u e. CC | ( A = B \/ ( ( u - A ) / ( B - A ) ) e. RR ) } ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo cv crab simpl simpr syl jca glinenel ) BEFZCEFZGZDEFZGZBCHZIZGZUGDBJKZCBJKZLKZMFZNZIZGZUEUOGDUGAOBJKUKLKMFNAEPFIUPUEUOUPUIUEUIUOQUIUFUEUFUHQUDUERSSUIUORTABCDUAS $.
$}
