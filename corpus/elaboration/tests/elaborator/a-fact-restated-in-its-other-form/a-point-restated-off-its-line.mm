$( tests/elaborator/a-fact-restated-in-its-other-form/a-point-restated-off-its-line, elaborated from tests/elaborator/a-fact-restated-in-its-other-form.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  tests.elaborator.a-fact-restated-in-its-other-form.a-point-restated-off-its-line $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. ( A = B \/ ( ( C - A ) / ( B - A ) ) e. RR ) ) -> -. C e. { u e. CC | ( A = B \/ ( ( u - A ) / ( B - A ) ) e. RR ) } ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo cv crab simpl simpr syl jca glinenel ) BEFZCEFZGZDEFZGZBCHZIZGZUGDBJKZCBJKZLKZMFZNZIZGZUEUOGDUGAOBJKUKLKMFNAEPFIUPUEUOUPUIUEUIUOQUIUFUEUFUHQUDUERSSUIUORTABCDUAS $.
$}
