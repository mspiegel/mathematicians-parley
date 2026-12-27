$( tests/elaborator/a-product-over-each-part/a-product-over-each-part, elaborated from tests/elaborator/a-product-over-each-part.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sums/product-integer-terms.mm $]

${
  $d j k m u x $.
  $d A j k m u x $.
  $d B j k m u x $.
  tests.elaborator.a-product-over-each-part.a-product-over-each-part $p |- ( ( ( A e. ~P ZZ /\ A e. Fin ) /\ B e. ZZ ) -> A. m e. ~P A prod_ x e. m ( B x. x ) e. ZZ ) $=
    ( cz cpw wcel cfn wa cv vu cmul co cmpt cfv cprod wral cvv wf simpl id syl elex simpr jca vk wss elpwi ssel2 zmulcld ralrimiva wb vj wceq oveq2d eleq1d cbvralvw bitr4i a1i mpbid eqid fmpt sylib stdlib.sums.product-integer-terms elpwid sseldd ovex fvmptd3 prodeq2dv ralbidva ) BEFZGZBHGZIZCEGZIZDJZAJZKBCKJZLMZNZOZAPZEGZDBFZQZVQCVRLMZAPZEGZDWEQVPBRGZVMIZBEWASZIWFVPWKWLVPWJVMVPVLWJVPVNVLVNVOTZVNVLVLVLVMTZVLUAZUBZUBZBVKUCUBVPVNVMWMVLVMUDUBUEVPVTEGZKBQZWLVPCUFJZLMZEGZUFBQZWSVPXBUFBVPWTBGZIZCWTXEVPVOVPXDTZVNVOUDUBXEBEUGZXDIWTEGXEXGXDXEVLXGXEVPVLXFWQUBBEUHUBVPXDUDUEBEWTUIUBUJUKXCWSULVPXCCUMJZLMZEGZUMBQWSXBXJUFUMBWTXHUNZXAXIEXKWTXHCLXKUAUOUPUQWRXJKUMBVSXHUNZVTXIEXLVSXHCLXLUAUOUPUQURUSUTKBEVTWAWAVAZVBVCUEABWADVDUBVPWDWIDWEVPVQWEGZIZWCWHEXOVQWBWGAXOVRVQGZIZKVRVTWGBWARXMVSVRUNZVSVRCLXRUAUOXQVQBVRXQVQBXQXOXNXOXPTVPXNUDUBVEXOXPUDVFWGRGXQCVRLVGUSVHVIUPVJUT $.
$}
