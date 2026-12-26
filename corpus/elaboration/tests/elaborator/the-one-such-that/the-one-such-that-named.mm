$( tests/elaborator/the-one-such-that/the-one-such-that-named, elaborated from tests/elaborator/the-one-such-that.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d a k m x y $.
  $d A a k m x y $.
  tests.elaborator.the-one-such-that.the-one-such-that-named $p |- ( ( ( A e. RR /\ ( 2 x. A ) = 6 ) /\ A. y e. RR ( ( 2 x. y ) = 6 -> y = A ) ) -> ( iota_ x e. RR ( 2 x. x ) = 6 ) = A ) $=
    ( cr wcel c2 cmul co c6 wceq wa cv wi wral va crio vm simpl id syl simpr wb vk oveq2d eqeq1d imbi12d cbvralvw bitr4i a1i mpbid griota cbvriotavw eqeq1i ) CDEZFCGHZIJZKZFBLZGHZIJZURCJZMZBDNZKZFOLZGHZIJZODPZCJZFALZGHZIJZADPZCJZVDVGUPFQLZGHZIJZOQDCVDUQUNUQVCRZUQUNUNUNUPRUNSTTVDUQUPVRUNUPUATVDVCVQVOCJZMZQDNZUQVCUAVCWAUBVDVCFUCLZGHZIJZWBCJZMZUCDNWAVBWFBUCDURWBJZUTWDVAWEWGUSWCIWGURWBFGWGSZUDUEWGURWBCWHUEUFUGVTWFQUCDVOWBJZVQWDVSWEWIVPWCIWIVOWBFGWISZUDUEWIVOWBCWJUEUFUGUHUIUJVECJZVFUOIWKVECFGWKSUDUEVEVOJZVFVPIWLVEVOFGWLSUDUEUKVIVNUBVDVIWDUCDPZCJVNVHWMCVGWDOUCDVEWBJZVFWCIWNVEWBFGWNSUDUEULUMVMWMCVLWDAUCDVJWBJZVKWCIWOVJWBFGWOSUDUEULUMUHUIUJ $.
$}
