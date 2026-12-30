$( tests/elaborator/a-meaning-of-several-sentences/gathered-read-out, elaborated from tests/elaborator/a-meaning-of-several-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k s t $.
  $d A k s t $.
  $d B k s t $.
  $d C k s t $.
  tests.elaborator.a-meaning-of-several-sentences.gathered-read-out $p |- ( ( ( ( A e. RR /\ B e. ~P RR ) /\ ( ( B C_ RR /\ A e. B ) /\ A. s e. B s <_ A ) ) /\ C e. B ) -> C <_ A ) $=
    ( cr wcel cpw wa wss cv cle wbr wral vt simpl simpr syl wb biid a1i mpbid simpld simprd jca vk wceq id breq1d cbvralvw bitr4i wi rspcv mpd ) AEFZBEGZFZHZBEIZABFZHZDJZAKLZDBMZHZHZCBFZHZNJZAKLZNBMZCAKLZVGUTVJHVJVGUTVJVGURUSVGURUSVGUTVCVGVDVDVGVEVDVEVFOZUQVDPZQZVDVDRZVGVDSZTZUAZUBZUBVGURUSVSUCUDVGVCVJVGUTVCVRUCVCVJRVGVCUEJZAKLZUEBMVJVBWADUEBVAVTUFZVAVTAKWBUGUHUIVIWANUEBVHVTUFZVHVTAKWCUGUHUIUJTUAUDUTVJPQVGVFVJVKUKVEVFPVIVKNCBVHCUFZVHCAKWDUGUHULQUM $.
$}
