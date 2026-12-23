$( tests/elaborator/a-closed-conjunction-joined-by-and/two-numeral-facts-joined-by-and, elaborated from tests/elaborator/a-closed-conjunction-joined-by-and.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-closed-conjunction-joined-by-and.two-numeral-facts-joined-by-and $p |- ( ( 2 x. 3 ) = 6 /\ 1 < 2 ) $=
    ( c2 c3 cmul co c6 wceq c1 clt wbr wa wtru eqid oveq12i 2t3e6 eqtri eqtr4i a1i 1lt2 jca mptru ) ABCDZEFZGAHIZJKUBUCUBKUAEEUAUAEAABBCALBLMNOELPQUCKRQST $.
$}
