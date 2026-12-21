$( tests/stdlib/derivatives/a-function-filled-in-at-its-limit-is-continuous, elaborated from tests/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/derivatives/continuous-extension.mm $]

${
  $d c j k m q x $.
  $d A c j k m q x $.
  $d B c j k m q x $.
  $d C c j k m q x $.
  $d D c j k m q x $.
  $d E c j k m q x $.
  tests.stdlib.derivatives.a-function-filled-in-at-its-limit-is-continuous $p |- ( ( ( ( ( ( ( ( ( ( A e. ~P RR /\ ( A C_ RR /\ A. x e. A E. m e. RR ( 0 < m /\ ( ( x - m ) (,) ( x + m ) ) C_ A ) ) ) /\ B e. A ) /\ C e. RR ) /\ D : ( A \ { B } ) --> RR ) /\ E : A --> RR ) /\ A. q e. ( A \ { B } ) ( E ` q ) = ( D ` q ) ) /\ ( E ` B ) = C ) /\ A. c e. ( A \ { B } ) E. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( c - m ) (,) ( c + m ) ) C_ dom D ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - c ) ) /\ ( abs ` ( x - c ) ) < m ) -> ( abs ` ( ( ( ( D ` x ) - ( D ` c ) ) / ( x - c ) ) - j ) ) < k ) ) ) ) /\ A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( ( B - m ) (,) ( B + m ) ) \ { B } ) C_ dom D ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - B ) ) /\ ( abs ` ( x - B ) ) < m ) -> ( abs ` ( ( D ` x ) - C ) ) < k ) ) ) ) -> ( A C_ dom E /\ A. c e. A A. k e. RR ( 0 < k -> E. m e. RR ( 0 < m /\ A. x e. A ( ( abs ` ( x - c ) ) < m -> ( abs ` ( ( E ` x ) - ( E ` c ) ) ) < k ) ) ) ) ) $=
    ( cr cpw wcel wss cc0 cv clt wbr cmin co caddc cioo wa wrex wral csn cdif wf cfv wceq cdm cabs cdiv wi simpl id syl simpr jca stdlib.derivatives.continuous-extension ) BLMZNZBLOZPHQZRSZAQZVETUAZVGVEUBUAZUCUAZBOZUDZHLUEZABUFZUDZUDZCBNZUDZDLNZUDZBCUGZUHZLEUIZUDZBLIUIZUDZJQZIUJZWGEUJZUKZJWBUFZUDZCIUJZDUKZUDZPGQZRSZVFKQZVETUAZWRVEUBUAZUCUAZEULZOZUDZPVGWRTUAZUMUJZRSZXFVERSZUDZVGEUJZWREUJZTUAZXEUNUAZFQZTUAZUMUJZWPRSZUOZALUFZUDZHLUEZUOZGLUFZFLUEZKWBUFZUDZWQVFCVETUAZCVEUBUAZUCUAZWAUHZXBOZUDZPVGCTUAZUMUJZRSZYNVERSZUDZXJDTUAZUMUJZWPRSZUOZALUFZUDZHLUEZUOZGLUFZUDZUUGBIULOWQVFXHVGIUJWRIUJTUAUMUJWPRSUOABUFUDHLUEUOGLUFKBUFUDUUGYFUUFUUGWOYEUUGWLWNUUGWFWKUUGWDWEUUGVTWCUUGVRVSUUGVPVQUUGVCVOUUGYFVCYFUUFUPZYFWOVCWOYEUPZWOWLVCWLWNUPZWLWFVCWFWKUPZWFWDVCWDWEUPZWDVTVCVTWCUPZVTVRVCVRVSUPZVRVPVCVPVQUPZVPVCVCVCVOUPVCUQURURURURURURURURURUUGYFVOUUHYFWOVOUUIWOWLVOUUJWLWFVOUUKWFWDVOUULWDVTVOUUMVTVRVOUUNVRVPVOUUOVCVOUSURURURURURURURURUTUUGYFVQUUHYFWOVQUUIWOWLVQUUJWLWFVQUUKWFWDVQUULWDVTVQUUMVTVRVQUUNVPVQUSURURURURURURURUTUUGYFVSUUHYFWOVSUUIWOWLVSUUJWLWFVSUUKWFWDVSUULWDVTVSUUMVRVSUSURURURURURURUTUUGYFWCUUHYFWOWCUUIWOWLWCUUJWLWFWCUUKWFWDWCUULVTWCUSURURURURURUTUUGYFWEUUHYFWOWEUUIWOWLWEUUJWLWFWEUUKWDWEUSURURURURUTUUGYFWKUUHYFWOWKUUIWOWLWKUUJWFWKUSURURURUTUUGYFWNUUHYFWOWNUUIWLWNUSURURUTUUGYFYEUUHWOYEUSURUTYFUUFUSUTABCDEFGHIJKVAUR $.
$}
