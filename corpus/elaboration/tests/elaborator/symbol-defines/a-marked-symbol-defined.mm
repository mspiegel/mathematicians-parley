$( tests/elaborator/symbol-defines/a-marked-symbol-defined, elaborated from tests/elaborator/symbol-defines.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j k m x $.
  $d A j k m x $.
  tests.elaborator.symbol-defines.a-marked-symbol-defined $p |- ( A : RR --> RR -> ( x e. RR |-> ( ( A ` ( x + 1 ) ) - ( A ` x ) ) ) = ( m e. RR |-> ( ( A ` ( m + 1 ) ) - ( A ` m ) ) ) ) $=
    ( cr wf vk cv c1 caddc co cfv cmin cmpt wceq eqid a1i wb vj id oveq1d fveq2d oveq12d cbvmptv eqeq1i eqeq2i bitri mpbid ) DDBEZFDFGZHIJZBKZUIBKZLJZMZUNNZADAGZHIJZBKZUPBKZLJZMZCDCGZHIJZBKZVBBKZLJZMZNZUOUHUNOPUOVHQUHUORDRGZHIJZBKZVIBKZLJZMZVNNZVHUOVNUNNVOUNVNUNFRDUMVMUIVINZUKVKULVLLVPUJVJBVPUIVIHIVPSZTZUAZVPUIVIBVQUAZUBZUCZUDUNVNVNWBUEUFVOVAVNNVHVNVAVNRADVMUTVIUPNZVKURVLUSLWCVJUQBWCVIUPHIWCSZTUAWCVIUPBWDUAUBUCUDVNVGVARCDVMVFVIVBNZVKVDVLVELWEVJVCBWEVIVBHIWESZTUAWEVIVBBWFUAUBUCUEUFUFPUG $.
$}
