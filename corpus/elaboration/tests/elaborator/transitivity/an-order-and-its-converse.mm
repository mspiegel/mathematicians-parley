$( tests/elaborator/transitivity/an-order-and-its-converse, elaborated from tests/elaborator/transitivity.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.transitivity.an-order-and-its-converse $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ A <_ B ) /\ B <_ A ) -> B = A ) $=
    ( cr wcel wa cle wbr wceq simpr simpl syl jca wb id letri3 syl2anc mpbird ) ACDZBCDZEZABFGZEZBAFGZEZBAHZUCUAEZUDUCUAUBUCIUDUBUAUBUCJZTUAIKLUDSRUEUFMUDUBSUGUBTSTUAJZRSIKKUDUBRUGUBTRUHTRRRSJRNKKKBAOPQ $.
$}
