$( tests/stdlib/logarithms/exp-ln, elaborated from tests/stdlib/logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.logarithms.exp-ln $p |- ( ( A e. RR /\ 0 < A ) -> ( exp ` ( log ` A ) ) = A ) $=
    ( cr wcel cc0 clt wbr wa crp clog cfv ce wceq simpl id syl simpr jca wb elrp a1i mpbird reeflog ) ABCZDAEFZGZAHCZAIJKJALUEUFUEUEUCUDUEUCUCUCUDMUCNOUCUDPQUFUERUEASTUAAUBO $.
$}
