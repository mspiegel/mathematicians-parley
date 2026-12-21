$( tests/stdlib/functions/function-difference-domain, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.functions.function-difference-domain $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> RR ) /\ D : B --> RR ) -> dom ( C oF - D ) = ( dom C i^i dom D ) ) $=
    ( cvv wcel wa cr wf cmin cof co cdm cin wceq simpl id syl simpr jca gofdm ) AEFZBEFZGZAHCIZGZBHDIZGZUDUEUGGZGCDJKLMCMDMNOUHUDUIUHUBUCUHUFUBUFUGPZUFUDUBUDUEPZUDUBUBUBUCPUBQRRRUHUFUCUJUFUDUCUKUBUCSRRTUHUEUGUHUFUEUJUDUESRUFUGSTTABJCDEEUAR $.
$}
