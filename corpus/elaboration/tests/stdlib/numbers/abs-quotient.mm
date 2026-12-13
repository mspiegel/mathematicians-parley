$( tests/stdlib/numbers/abs-quotient, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.abs-quotient $p |- ( ( ( A e. RR /\ B e. RR ) /\ -. B = 0 ) -> ( abs ` ( A / B ) ) = ( ( abs ` A ) / ( abs ` B ) ) ) $=
    ( cr wcel wa cc0 wceq wn cabs cfv clt wbr cdiv co wne simpr wb df-ne a1i bicomd mpbid cc simpl syl recn absgt0 w3a id mpbird 3jca absdiv jca simprd ) ACDZBCDZEZBFGZHZEZFBIJZKLZABMNZIJZAIJZUTMNZGZUSVAVFUSBFOZVAUSURVGUPURPZUSVGURVGURQZUSBFRZSZTUAUSBUBDZVGVAQUSUOVLUSUPUOUPURUCZUNUOPZUDZBUEZUDZBUFUDUAUSAUBDZVLVGUGVFUSVRVLVGUSUNVRUSUPUNVMUPUNUNUNUOUCUNUHUDUDAUEUDVQUSVGURVHVKUIUJABUKUDULUM $.
$}
