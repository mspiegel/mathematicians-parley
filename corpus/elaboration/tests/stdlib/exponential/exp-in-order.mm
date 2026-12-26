$( tests/stdlib/exponential/exp-in-order, elaborated from tests/stdlib/exponential.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/exponential/exp-increasing.mm $]

${
  tests.stdlib.exponential.exp-in-order $p |- ( ( A e. RR /\ A <_ 5 ) -> ( exp ` A ) <_ ( exp ` 5 ) ) $=
    ( cr wcel c5 cle wbr wa ce cfv simpl id syl 5re a1i jca simpr stdlib.exponential.exp-increasing ) ABCZADEFZGZRDBCZGZSGAHIDHIEFTUBSTRUATRRRSJRKLUATMNORSPOADQL $.
$}
