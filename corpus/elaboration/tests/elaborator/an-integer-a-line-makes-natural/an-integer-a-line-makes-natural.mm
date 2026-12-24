$( tests/elaborator/an-integer-a-line-makes-natural/an-integer-a-line-makes-natural, elaborated from tests/elaborator/an-integer-a-line-makes-natural.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-integer-a-line-makes-natural.an-integer-a-line-makes-natural $p |- ( ( ( A e. ZZ /\ 0 < A ) /\ B e. NN ) -> ( ( B ^ A ) x. B ) e. NN ) $=
    ( cz wcel cc0 clt wbr wa cn cexp co simpr cn0 simpl id syl jca elnnz sylibr nnnn0 nnexpcld nnmulcld ) ACDZEAFGZHZBIDZHZBAJKBUGBAUEUFLZUGAIDZAMDUGUEUIUGUCUDUGUEUCUEUFNZUEUCUCUCUDNUCOPPUGUEUDUJUCUDLPQARSATPUAUHUB $.
$}
