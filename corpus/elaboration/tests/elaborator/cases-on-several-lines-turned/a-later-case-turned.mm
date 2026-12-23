$( tests/elaborator/cases-on-several-lines-turned/a-later-case-turned, elaborated from tests/elaborator/cases-on-several-lines-turned.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.cases-on-several-lines-turned.a-later-case-turned $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 \/ A = 2 ) ) /\ ( B = 1 \/ B = 2 ) ) -> ( A + B ) <_ ( A + B ) ) $=
    ( cr wcel wa c1 wceq c2 wo caddc co cle wbr simpl id syl simpr readdcld leidd adantr mpjaodan jca eqcomd ) ACDZBCDZEZAFGZAHGZIZEZBFGZBHGZIZEZUGABJKZUOLMZUHUNUGEZUKUPULUQUKEZUOURABURUQUDUQUKNZUQUNUDUNUGNZUNUJUDUJUMNZUJUFUDUFUINZUFUDUDUDUENZUDOZPZPZPZPZPURUQUEUSUQUNUEUTUNUJUEVAUJUFUEVBUDUEQZPZPZPZPRSUQULEZUOVMABVMUQUDUQULNZVHPVMUQUEVNVLPRSUNUMUGUJUMQZTUAUNUHEZUKUPULVPUKEZVPFBGZEZUPVQVPVRVPVPUKVPUNUHUNUNUHUNOTUNUHQUBTVQBFVPUKQUCUBVSUOVSABVSVPUDVPVRNZVPUNUDUNUHNZVGPZPVSVPUEVTVPUNUEWAVKPZPRSPVPULEZUOWDABWDVPUDVPULNZWBPWDVPUEWEWCPRSUNUMUHVOTUAUNUJUIVAUFUIQPUA $.
$}
