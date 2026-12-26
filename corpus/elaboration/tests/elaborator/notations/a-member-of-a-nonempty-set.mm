$( tests/elaborator/notations/a-member-of-a-nonempty-set, elaborated from tests/elaborator/notations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/counting/card-nonempty.mm $]

${
  $d A a $.
  $d B a $.
  tests.elaborator.notations.a-member-of-a-nonempty-set $p |- ( ( ( A e. _V /\ B e. NN0 ) /\ ( # ` A ) = ( B + 1 ) ) -> E. a e. A T. ) $=
    ( cvv wcel cn0 wa chash cfv c1 caddc co wceq wtru wrex simpl id syl simpr jca stdlib.counting.card-nonempty ) ADEZBFEZGZAHIZBJKLZMZGZUHNCAOUHUDUGUHUBUCUHUDUBUDUGPZUDUBUBUBUCPUBQRRUHUDUCUIUBUCSRTUDUGSTABCUAR $.
$}
