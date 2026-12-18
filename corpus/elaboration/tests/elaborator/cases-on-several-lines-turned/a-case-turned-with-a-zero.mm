$( tests/elaborator/cases-on-several-lines-turned/a-case-turned-with-a-zero, elaborated from tests/elaborator/cases-on-several-lines-turned.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.cases-on-several-lines-turned.a-case-turned-with-a-zero $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 \/ A = 2 ) ) /\ ( B = 1 \/ B = 2 ) ) -> ( A + B ) <_ ( A + B ) ) $=
    ( cr wcel wa c1 wceq c2 wo caddc co cle wbr simpl id syl simpr readdcld leidd cc0 adantr eqcomd wb cc ax-1cn a1i addlid eqeq1d mpbird jca mpjaodan ) ACDZBCDZEZAFGZAHGZIZEZBFGZBHGZIZEZUOABJKZVCLMZUPVBUOEZUSVDUTVEUSEZVCVFABVFVEULVEUSNZVEVBULVBUONZVBURULURVANZURUNULUNUQNZUNULULULUMNZULOZPZPZPZPPVFVEUMVGVEVBUMVHVBURUMVIURUNUMVJULUMQZPZPZPPRSVEUTEZVBTFJKZAGZEZUTEZVDVSWBUTVEWBUTVEVBWAVBVBUOVBOZUAVEWAFAGZVEAFVBUOQUBVBWAWEUCZUOVBVBWFWDVBVTFAVBFUDDZVTFGWGVBUEUFFUGPUHPUAUIUJUAVEUTQUJWCVCWCABWCWBULWBUTNZWBVBULVBWANZVOPPWCWBUMWHWBVBUMWIVRPPRSPVBVAUOURVAQZUAUKVBUPEZUSVDUTWKUSEZVCWLABWLWKULWKUSNZWKVBULVBUPNZVOPZPWLWKUMWMWKVBUMWNVRPZPRSWKUTEZVCWQABWQWKULWKUTNZWOPWQWKUMWRWPPRSVBVAUPWJUAUKVBURUQVIUNUQQPUK $.
$}
