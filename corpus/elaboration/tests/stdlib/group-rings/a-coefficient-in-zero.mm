$( tests/stdlib/group-rings/a-coefficient-in-zero, elaborated from tests/stdlib/group-rings.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.group-rings.a-coefficient-in-zero $p |- ( ( A e. Grp /\ B e. ( Base ` A ) ) -> ( ( 0g ` ( ( Z/nZ ` 2 ) MndRing A ) ) e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) /\ if ( ( ( 0g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ` B ) = ( 0g ` ( Z/nZ ` 2 ) ) , 0 , 1 ) = 0 ) ) $=
    ( cgrp wcel cbs cfv wa c2 czn cmnring co c0g wceq cc0 c1 cif simpl id syl grzero simpr jca grcofzero ) ACDZBAEFZDZGZHIFZAJKZLFZUIEFZDZBUJFZUHLFZMZNOPZNMZUGUDULUGUDUDUDUFQZUDRZSZATSUGUGUQUGUDUFUTUDUFUAUBBAUCSUB $.
$}
