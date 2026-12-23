$( tests/stdlib/matrices/a-real-trace, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d i u $.
  $d A i u $.
  $d B i u $.
  tests.stdlib.matrices.a-real-trace $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> sum_ u e. ( 1 ... A ) ( u B u ) = sum_ i e. ( 1 ... A ) ( i B i ) ) $=
    ( c1 cfz co cv csu wceq cn wcel cr cxp cmap wa id oveq12d cbvsumv a1i ) EBFGZAHZUBCGZAIUADHZUDCGZDIJBKLCMUAUANOGLPUAUCUEADUBUDJZUBUDUBUDCUFQZUGRST $.
$}
