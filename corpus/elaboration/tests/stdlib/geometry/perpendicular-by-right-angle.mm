$( tests/stdlib/geometry/perpendicular-by-right-angle, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.perpendicular-by-right-angle $p |- ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. C = B ) /\ -. A = C ) /\ ( abs ` ( ( A - B ) ang ( C - B ) ) ) = ( ( ; 9 0 x. _pi ) / ; ; 1 8 0 ) ) -> ( B =/= A /\ B =/= C /\ ( Re ` ( ( C - B ) / ( A - B ) ) ) = 0 ) ) $=
    ( cc wcel wa wceq wn cmin co cang cabs cfv c9 cc0 cdc cpi cmul c1 c8 cdiv wne cre w3a simpr wb simpl syl df-ne a1i bicomd mpbid jca wi id 3jca gperp90 mpd mpbird ) ADEZBDEZFZCDEZFZABGZHZFZCBGZHZFZACGZHZFZABIJZCBIJZKJZLMZNOPZQRJZSTPZOPZUAJZGZFZBAUBZBCUBZVOVNUAJZUCMZOGZUDZWCVMWCUEWDVFVIFZWJWCUFZWDVFVIWDABUBZVFWDVFWMWDVMVFVMWCUGZVMVJVFVJVLUGZVJVGVFVGVIUGZVDVFUEUHUHUHWDWMVFWMVFUFZWDABUIZUJZUKULWSULWDCBUBZVIWDVIWTWDVMVIWNVMVJVIWOVGVIUEUHUHWDWTVIWTVIUFZWDCBUIZUJZUKULXCULUMWDUTVAVCUDWKWLUNWDUTVAVCWDVMUTWNVMVJUTWOVJVGUTWPVGVDUTVDVFUGZVDVBUTVBVCUGZVBUTUTUTVAUGUTUOUHUHUHUHUHUHWDVMVAWNVMVJVAWOVJVGVAWPVGVDVAXDVDVBVAXEUTVAUEUHUHUHUHUHWDVMVCWNVMVJVCWOVJVGVCWPVGVDVCXDVBVCUEUHUHUHUHUPABCUQUHURUS $.
$}
