$( tests/stdlib/groups/a-permutation-read, elaborated from tests/stdlib/groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.groups.a-permutation-read $p |- ( ( A e. _V /\ B e. ( Base ` ( SymGrp ` A ) ) ) -> B : A -1-1-onto-> A ) $=
    ( cvv wcel csymg cfv cbs wa wf1o simpr wb simpl id syl gelperm mpbid ) ACDZBAEFZGFZDZHZTAABIZQTJUAQTUBKUAQQQTLQMNABONP $.
$}
