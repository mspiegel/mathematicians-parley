$( tests/elaborator/a-count-over-another-letter/at-most-two-positive, elaborated from tests/elaborator/a-count-over-another-letter.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.a-count-over-another-letter.at-most-two-positive $p |- ( ( A e. ~P ZZ /\ ( # ` { x e. A | 0 < x } ) <_ 2 ) -> ( # ` { x e. A | 0 < x } ) <_ 2 ) $=
    ( cz cpw wcel cc0 cv clt wbr crab chash cfv c2 cle simpr ) BCDEFAGHIABJKLMNIO $.
$}
