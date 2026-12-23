$( tests/stdlib/numbers/product-nonzero, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.product-nonzero $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ -. A = 0 ) /\ -. B = 0 ) -> -. ( A x. B ) = 0 ) $=
    ( cr wcel wa cc0 wceq wn cmul co wne cc simpl id syl recn simpr wb df-ne a1i mpbird jca mulne0 mpbid ) ACDZBCDZEZAFGZHZEZBFGZHZEZABIJZFKZUNFGZHZUMALDZAFKZEZBLDZBFKZEZEUOUMUTVCUMURUSUMUEURUMUJUEUJULMZUJUGUEUGUIMZUGUEUEUEUFMUENOOOAPOUMUSUIUMUJUIVDUGUIQOUSUIRUMAFSTUAUBUMVAVBUMUFVAUMUJUFVDUJUGUFVEUEUFQOOBPOUMVBULUJULQVBULRUMBFSTUAUBUBABUCOUOUQRUMUNFSTUD $.
$}
