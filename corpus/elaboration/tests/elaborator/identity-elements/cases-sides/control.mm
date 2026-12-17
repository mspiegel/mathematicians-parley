$( tests/elaborator/identity-elements/cases-sides/control, elaborated from tests/elaborator/identity-elements/cases-sides.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.cases-sides.control $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 \/ A = 2 ) ) /\ ( B = 1 \/ B = 2 ) ) -> ( A + B ) <_ ( A + B ) ) $=
    ( cr wcel wa c1 wceq c2 wo caddc co cle wbr simpl id syl simpr readdcld leidd adantr mpjaodan ) ACDZBCDZEZAFGZAHGZIZEZBFGZBHGZIZEZUEABJKZUMLMZUFULUEEZUIUNUJUOUIEZUMUPABUPUOUBUOUINZUOULUBULUENZULUHUBUHUKNZUHUDUBUDUGNZUDUBUBUBUCNZUBOZPZPZPZPZPUPUOUCUQUOULUCURULUHUCUSUHUDUCUTUBUCQZPZPZPZPRSUOUJEZUMVKABVKUOUBUOUJNZVFPVKUOUCVLVJPRSULUKUEUHUKQZTUAULUFEZUIUNUJVNUIEZUMVOABVOVNUBVNUINZVNULUBULUFNZVEPZPVOVNUCVPVNULUCVQVIPZPRSVNUJEZUMVTABVTVNUBVNUJNZVRPVTVNUCWAVSPRSULUKUFVMTUAULUHUGUSUDUGQPUA $.
$}
