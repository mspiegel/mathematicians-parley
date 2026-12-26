$( tests/stdlib/functions/function-difference-domain, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.functions.function-difference-domain $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> RR ) /\ D : B --> RR ) -> dom ( C oF - D ) = ( dom C i^i dom D ) ) $=
    ( cvv wcel wa cr wf cmin cof co cdm cin wceq simpl id syl simpr jca gofdm ) AEFZBEFZGZAHCIZGZBHDIZGZUDUEUGGZGCDJKLMCMDMNOUHUDUIUHUBUCUHUFUBUFUGPZUFUDUBUDUEPZUDUBUBUBUCPUBQRRRUHUFUCUJUFUDUCUKUBUCSRRTUHUEUGUHUFUEUJUDUESRUFUGSTTABJCDEEUAR $.
$}
