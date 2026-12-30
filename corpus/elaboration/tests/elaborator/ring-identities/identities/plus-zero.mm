$( tests/elaborator/ring-identities/identities/plus-zero, elaborated from tests/elaborator/ring-identities/identities.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.ring-identities.identities.plus-zero $p |- ( ( A e. Grp /\ B e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) -> ( B ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( 0g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) = B ) $=
    ( cgrp wcel c2 czn cfv cmnring co cbs wa c0g cplusg eqidd id simpld simprd rwsum eqtrd oveq12d rwzero rwadd eqcomd eqtr4d ) ACDZBEFGZAHIZJGZDZKZBUGLGZUGMGZIZUMBUJUMUMUMUJUMUMUKULIZUMUJBUMUKUKULUJBBUMUJBNZUJABUJUEUIUJOZPZUJUEUIUPQZRZSZUJUKNTUJUMUNUJAUMUQUJBAUKUQURUJAUQUAUBRUCSUJUMNSUTUD $.
$}
