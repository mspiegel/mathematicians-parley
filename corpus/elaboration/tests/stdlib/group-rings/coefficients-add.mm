$( tests/stdlib/group-rings/coefficients-add, elaborated from tests/stdlib/group-rings.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.group-rings.coefficients-add $p |- ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) /\ D e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) -> 2 || ( if ( ( ( C ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) D ) ` B ) = ( 0g ` ( Z/nZ ` 2 ) ) , 0 , 1 ) - ( if ( ( C ` B ) = ( 0g ` ( Z/nZ ` 2 ) ) , 0 , 1 ) + if ( ( D ` B ) = ( 0g ` ( Z/nZ ` 2 ) ) , 0 , 1 ) ) ) ) $=
    ( cgrp wcel cbs cfv wa c2 czn cmnring co w3a cplusg c0g wceq cc0 c1 cif caddc cmin cdvds wbr simpl id syl simpr jca 3jca grcofadd ) AEFZBAGHZFZIZCJKHZALMZGHZFZIZDURFZIZULUNUSVAIZNJBCDUQOHMHUPPHZQRSTBCHVDQRSTBDHVDQRSTUAMUBMUCUDVBULUNVCVBUTULUTVAUEZUTUOULUOUSUEZUOULULULUNUEULUFUGUGUGVBUTUNVEUTUOUNVFULUNUHUGUGVBUSVAVBUTUSVEUOUSUHUGUTVAUHUIUJBCADUKUG $.
$}
