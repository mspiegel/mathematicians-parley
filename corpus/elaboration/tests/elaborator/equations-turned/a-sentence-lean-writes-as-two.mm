$( tests/elaborator/equations-turned/a-sentence-lean-writes-as-two, elaborated from tests/elaborator/equations-turned.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A g $.
  $d B g $.
  $d C g $.
  tests.elaborator.equations-turned.a-sentence-lean-writes-as-two $p |- ( ( ( ( A e. _V /\ B e. ~P ( A ^m A ) ) /\ A. g e. B ( g e. ( A ^m A ) /\ g : A -1-1-> A ) ) /\ C e. B ) -> C : A -1-1-> A ) $=
    ( cvv wcel cmap co cpw wa cv wf1 wral simpl simpr syl wi wceq id eleq1d wb f1eq1 anbi12d rspcv mpd simprd ) AEFZBAAGHZIZFZJZDKZUHFZAAULLZJZDBMZJZCBFZJZCUHFZAACLZUSUPUTVAJZUSUQUPUQURNUKUPOPUSURUPVBQUQUROUOVBDCBULCRZUMUTUNVAVCULCUHVCSZTVCVCUNVAUAVDAAULCUBPUCUDPUEUF $.
$}
