$( tests/elaborator/a-member-in-its-own-range/a-term-of-the-member-is-a-number, elaborated from tests/elaborator/a-member-in-its-own-range.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  tests.elaborator.a-member-in-its-own-range.a-term-of-the-member-is-a-number $p |- ( A e. NN -> A. k e. ( 1 ... A ) ( ( k x. 2 ) + A ) e. RR ) $=
    ( cn wcel cv c2 cmul co caddc cr c1 cfz wa simpr elfznn syl nnre 2re a1i remulcld simpl id readdcld ralrimiva ) ACDZBEZFGHZAIHJDBKALHZUEUFUHDZMZUGAUJUFFUJUFCDZUFJDUJUIUKUEUINUFAOPUFQPFJDUJRSTUJUEAJDUJUEUEUEUIUAUEUBPAQPUCUD $.
$}
