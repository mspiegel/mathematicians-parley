$( tests/elaborator/large-arithmetic/two-sentences-by-arithmetic, elaborated from tests/elaborator/large-arithmetic.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.large-arithmetic.two-sentences-by-arithmetic $p |- ( ( 2 + 2 ) = 4 /\ ( 3 x. 3 ) = 9 ) $=
    ( c2 caddc co c4 wceq c3 cmul c9 wa wtru eqid oveq12i 2p2e4 eqtri eqtr4i a1i 3t3e9 jca mptru ) AABCZDEZFFGCZHEZIJUAUCUAJTDDTTDAAAABAKZUDLMNDKOPUCJUBHHUBUBHFFFFGFKZUELQNHKOPRS $.
$}
