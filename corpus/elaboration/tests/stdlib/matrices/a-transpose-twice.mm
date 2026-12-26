$( tests/stdlib/matrices/a-transpose-twice, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-transpose-twice $p |- ( ( ( A e. NN /\ B e. NN ) /\ C e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) -> tpos tpos C = C ) $=
    ( cn wcel wa cc c1 cfz co cxp cmap simpl id syl simpr gmctpostpos ) ADEZBDEZFZCGHAIJZHBIJZKZLJZEZFZBACUFTRTUEMZTRRRSMRNOOUFTSUGRSPOTUEPQ $.
$}
