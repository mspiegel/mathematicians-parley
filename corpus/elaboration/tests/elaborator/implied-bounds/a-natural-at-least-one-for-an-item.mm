$( tests/elaborator/implied-bounds/a-natural-at-least-one-for-an-item, elaborated from tests/elaborator/implied-bounds.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.implied-bounds.a-natural-at-least-one-for-an-item $p |- ( ( ( A e. NN /\ B e. RR ) /\ 0 < B ) -> ( B x. 1 ) <_ ( B x. A ) ) $=
    ( cn wcel cr wa cc0 clt wbr c1 cle cmul co simpl id syl nnge1 w3a wb 1re a1i nnre simpr jca 3jca lemul2 mpbid ) ACDZBEDZFZGBHIZFZJAKIZBJLMZBALMZKIZULUHUMULUJUHUJUKNZUJUHUHUHUINZUHOZPZPZAQPULJEDZAEDZUIUKFZRUMUPSULVBVCVDVBULTUAULUHVCVAAUBPULUIUKULUJUIUQUHUIUCPUJUKUCUDUEJABUFPUG $.
$}
