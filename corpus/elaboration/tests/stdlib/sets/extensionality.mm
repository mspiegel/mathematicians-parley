$( tests/stdlib/sets/extensionality, elaborated from tests/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d m t x $.
  $d A m t x $.
  $d B m t x $.
  tests.stdlib.sets.extensionality $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ A. x e. A x e. B ) /\ A. x e. B x e. A ) -> A = B ) $=
    ( cvv wcel wa cv wral vt wceq simpl simpr syl wb vm id eleq1d cbvralvw bitr4i a1i mpbid jca gext ) BDEZCDEZFZAGZCEZABHZFZUGBEZACHZFZIGZCEZIBHZUNBEZICHZFBCJUMUPURUMUIUPUMUJUIUJULKUFUILMUIUPNUMUIOGZCEZOBHUPUHUTAOBUGUSJZUGUSCVAPZQRUOUTIOBUNUSJZUNUSCVCPZQRSTUAUMULURUJULLULURNUMULUSBEZOCHURUKVEAOCVAUGUSBVBQRUQVEIOCVCUNUSBVDQRSTUAUBIBCUCM $.
$}
