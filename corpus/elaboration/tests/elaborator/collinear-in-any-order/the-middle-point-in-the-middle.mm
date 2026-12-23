$( tests/elaborator/collinear-in-any-order/the-middle-point-in-the-middle, elaborated from tests/elaborator/collinear-in-any-order.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.collinear-in-any-order.the-middle-point-in-the-middle $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( B =/= A /\ ( ( C - A ) / ( B - A ) ) e. RR /\ ( ( C - A ) / ( B - A ) ) < 0 ) ) -> ( B = A \/ ( ( C - B ) / ( A - B ) ) e. RR ) ) $=
    ( cc wcel wa wne cmin co cdiv cr cc0 clt wbr w3a wceq wo wn simpr simpl id syl gbetcomd mpbid simp1d wb df-ne a1i mpbird simp2d simp3d 3jca wi gbetcol mpd ) ADEZBDEZFZCDEZFZBAGZCAHIZBAHIZJIZKEZVDLMNZOZFZCAGZVCVBJIZKEZVJLMNZOZBAPZCBHIZABHIZJIZKEZQZVHVIVKVLVHVICAPZRZVHVIWAVHVIVKVLVHVGVMUTVGSZVHABCVHUTUPUTVGTZUTURUPURUSTZURUPUPUPUQTZUPUAZUBZUBZUBZVHUTUQWCUTURUQWDUPUQSZUBZUBZVHUTUSWCURUSSZUBZUCZUDZUEVIWAUFZVHCAUGZUHZUDWSUIVHVIVKVLWPUJVHVIVKVLWPUKULVHUPUSUQOVMVSUMVHUPUSUQWIWNWLULACBUNUBUO $.
$}
