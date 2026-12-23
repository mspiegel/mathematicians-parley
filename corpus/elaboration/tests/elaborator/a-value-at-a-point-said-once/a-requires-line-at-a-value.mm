$( tests/elaborator/a-value-at-a-point-said-once/a-requires-line-at-a-value, elaborated from tests/elaborator/a-value-at-a-point-said-once.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-value-at-a-point-said-once.a-requires-line-at-a-value $p |- ( ( ( A : NN --> RR /\ B e. NN ) /\ C e. RR ) -> ( abs ` ( ( A ` B ) - C ) ) e. RR ) $=
    ( cn cr wf wcel wa cfv cmin co cc cabs simpl id syl simpr ffvelcdm syl2anc resubcld recn abscl ) DEAFZBDGZHZCEGZHZBAIZCJKZLGZUIMIEGUGUIEGUJUGUHCUGUCUDUHEGUGUEUCUEUFNZUEUCUCUCUDNUCOPPUGUEUDUKUCUDQPDEBARSUEUFQTUIUAPUIUBP $.
$}
