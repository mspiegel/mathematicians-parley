$( tests/elaborator/collinear-in-any-order/a-collinearity-held-in-another-order, elaborated from tests/elaborator/collinear-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.collinear-in-any-order.a-collinearity-held-in-another-order $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( C = A \/ ( ( B - C ) / ( A - C ) ) e. RR ) ) /\ -. B = C ) -> ( B = C \/ ( ( A - B ) / ( C - B ) ) e. RR ) ) $=
    ( cc wcel wa wceq cmin co cdiv cr wo wn simpl simpr syl w3a wi id 3jca gcolrotate mpd wb biid a1i mpbird ) ADEZBDEZFZCDEZFZCAGZBCHIZACHIZJIZKEZLZFZBCGZMZFZUSABHIZCBHIZJIZKEZLZVFVAABGZCAHIZBAHIZJIZKEZLZVFVAUQVLVAURUQURUTNZUKUQOPVAUJUGUHQUQVLRVAUJUGUHVAURUJVMURUKUJUKUQNZUIUJOZPZPZVAURUGVMURUKUGVNUKUIUGUIUJNZUIUGUGUGUHNZUGSZPZPZPZPZVAURUHVMURUKUHVNUKUIUHVRUGUHOZPZPZPZTCABUAPUBVAUGUHUJQVLVFRVAUGUHUJWDWHVQTABCUAPUBVFVFUCVAVFUDUEUF $.
$}
