$( tests/elaborator/requires-in-a-block/a-method-requires-line-in-a-direction, elaborated from tests/elaborator/requires-in-a-block.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.requires-in-a-block.a-method-requires-line-in-a-direction $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 <_ A ) /\ 0 <_ B ) -> ( A < B <-> ( A ^ 2 ) < ( B ^ 2 ) ) ) $=
    ( cr wcel wa cc0 cle wbr clt c2 cexp co simpr wb simpl id syl jca lt2sq mpbid mpbird impbida ) ACDZBCDZEZFAGHZEZFBGHZEZABIHZAJKLZBJKLZIHZUIUJEZUJUMUIUJMUNUCUFEZUDUHEZEZUJUMNZUNUOUPUNUCUFUNUIUCUIUJOZUIUGUCUGUHOZUGUEUCUEUFOZUEUCUCUCUDOZUCPZQZQZQZQUNUIUFUSUIUGUFUTUEUFMZQZQRUNUDUHUNUIUDUSUIUGUDUTUGUEUDVAUCUDMZQZQZQUNUIUHUSUGUHMZQRRABSZQTUIUMEZUJUMUIUMMVNUQURVNUOUPVNUCUFVNUIUCUIUMOZVFQVNUIUFVOVHQRVNUDUHVNUIUDVOVKQVNUIUHVOVLQRRVMQUAUB $.
$}
