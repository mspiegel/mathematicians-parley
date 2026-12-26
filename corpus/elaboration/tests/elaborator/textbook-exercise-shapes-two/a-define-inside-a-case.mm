$( tests/elaborator/textbook-exercise-shapes-two/a-define-inside-a-case, elaborated from tests/elaborator/textbook-exercise-shapes-two.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  tests.elaborator.textbook-exercise-shapes-two.a-define-inside-a-case $p |- ( ( A e. RR /\ ( A = 1 \/ A = 2 ) ) -> 0 < A ) $=
    ( cr wcel c1 wceq c2 wo wa cc0 clt wbr vm cv wex simpl id syl elisset 0lt1 a1i simpr eqcomd breqtrd eqeltrd jca ex exlimdv mpd 2pos mpjaodan ) ABCZADEZAFEZGZHZULIAJKZUMUOULHZLMZAEZLNZUPUQUKUTUQUOUKUOULOZUOUKUKUKUNOZUKPZQZQZLABRQUQUSUPLUQUSUPUQUSHZIURAJVFIAURJVFIDAJIDJKVFSTVFADVFUQULUQUSOZUOULUAQUBUCVFURAVFUSURBCZHZUSVFUSVHUQUSUAZVFURABVJVFUQUKVGVEQZUDZUEZUSVHOZQZUBUCVOUCUFUGUHUOUMHZIFAJIFJKVPUITVPAFUOUMUAUBUCUKUNUAUJ $.
$}
