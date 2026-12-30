$( tests/stdlib/group-rings/the-one-is-the-identity, elaborated from tests/stdlib/group-rings.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.group-rings.the-one-is-the-identity $p |- ( ( ( A e. Grp /\ B e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) /\ B = ( 1r ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) -> B = ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` ( 0g ` A ) ) ) $=
    ( cgrp wcel c2 czn cfv cmnring co cbs wa cur wceq c0g cuvc simpr simpl id syl gronecl grone jca eqeq2d mpbid ) ACDZBEFGZAHIZJGZDZKZBUGLGZMZKZULBANGZUFAJGZOIZGZMUJULPUMUKUQBUMUKUHDZUKUQMZKUSUMURUSUMUEURUMUJUEUJULQZUJUEUEUEUIQZUERZSZSZATSUMUEUSVDAUASUBURUSPSUCUD $.
$}
