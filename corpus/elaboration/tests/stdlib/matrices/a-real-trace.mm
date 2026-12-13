$( tests/stdlib/matrices/a-real-trace, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d i u $.
  $d A i u $.
  $d B i u $.
  tests.stdlib.matrices.a-real-trace $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> sum_ u e. ( 1 ... A ) ( u B u ) = sum_ i e. ( 1 ... A ) ( i B i ) ) $=
    ( c1 cfz co cv csu wceq cn wcel cr cxp cmap wa id oveq12d cbvsumv a1i ) EBFGZAHZUBCGZAIUADHZUDCGZDIJBKLCMUAUANOGLPUAUCUEADUBUDJZUBUDUBUDCUFQZUGRST $.
$}
