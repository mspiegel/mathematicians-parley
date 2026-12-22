$( tests/elaborator/the-one-such-that/the-one-such-that-named, elaborated from tests/elaborator/the-one-such-that.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d a k m x y $.
  $d A a k m x y $.
  tests.elaborator.the-one-such-that.the-one-such-that-named $p |- ( ( ( A e. RR /\ ( 2 x. A ) = 6 ) /\ A. y e. RR ( ( 2 x. y ) = 6 -> y = A ) ) -> ( iota_ x e. RR ( 2 x. x ) = 6 ) = A ) $=
    ( cr wcel c2 cmul co c6 wceq wa cv wi wral va crio vm simpl id syl simpr wb vk oveq2d eqeq1d imbi12d cbvralvw bitr4i a1i mpbid griota cbvriotavw eqeq1i ) CDEZFCGHZIJZKZFBLZGHZIJZURCJZMZBDNZKZFOLZGHZIJZODPZCJZFALZGHZIJZADPZCJZVDVGUPFQLZGHZIJZOQDCVDUQUNUQVCRZUQUNUNUNUPRUNSTTVDUQUPVRUNUPUATVDVCVQVOCJZMZQDNZUQVCUAVCWAUBVDVCFUCLZGHZIJZWBCJZMZUCDNWAVBWFBUCDURWBJZUTWDVAWEWGUSWCIWGURWBFGWGSZUDUEWGURWBCWHUEUFUGVTWFQUCDVOWBJZVQWDVSWEWIVPWCIWIVOWBFGWISZUDUEWIVOWBCWJUEUFUGUHUIUJVECJZVFUOIWKVECFGWKSUDUEVEVOJZVFVPIWLVEVOFGWLSUDUEUKVIVNUBVDVIWDUCDPZCJVNVHWMCVGWDOUCDVEWBJZVFWCIWNVEWBFGWNSUDUEULUMVMWMCVLWDAUCDVJWBJZVKWCIWOVJWBFGWOSUDUEULUMUHUIUJ $.
$}
