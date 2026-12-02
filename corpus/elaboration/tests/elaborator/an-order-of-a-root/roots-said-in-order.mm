$( tests/elaborator/an-order-of-a-root/roots-said-in-order, elaborated from tests/elaborator/an-order-of-a-root.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-order-of-a-root.roots-said-in-order $p |- ( ( ( ( ( A e. RR /\ B e. RR ) /\ ( ( ( sqrt ` A ) e. RR /\ 0 <_ ( sqrt ` A ) ) /\ ( ( sqrt ` A ) ^ 2 ) = A ) ) /\ ( ( ( sqrt ` B ) e. RR /\ 0 <_ ( sqrt ` B ) ) /\ ( ( sqrt ` B ) ^ 2 ) = B ) ) /\ A < B ) -> ( sqrt ` A ) < ( sqrt ` B ) ) $=
    ( cr wcel wa csqrt cfv cc0 cle wbr c2 cexp co wceq clt simpl simpr syl eqbrtrd eqcomd breqtrd wb jca lt2sq mpbird ) ACDZBCDZEZAFGZCDZHUIIJZEZUIKLMZANZEZEZBFGZCDZHUQIJZEZUQKLMZBNZEZEZABOJZEZUIUQOJZUMVAOJZVFUMBVAOVFUMABOVFUOUNVFVDUOVDVEPZVDUPUOUPVCPZUHUOQZRZRZULUNQRVDVEQSVFVABVFVCVBVFVDVCVIUPVCQZRZUTVBQRTUAVFULUTEVGVHUBVFULUTVFUJUKVFULUJVFUOULVMULUNPZRZUJUKPRVFULUKVQUJUKQRUCVFURUSVFUTURVFVCUTVOUTVBPZRZURUSPRVFUTUSVSURUSQRUCUCUIUQUDRUE $.
$}
