$( proofs/setmm/value-of-onto/value-of-onto, elaborated from proofs/setmm/value-of-onto.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  proofs.setmm.value-of-onto.value-of-onto $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ ( C " A ) = B ) /\ D e. B ) -> E. x e. A D = ( C ` x ) ) $=
    ( cvv wcel wa wf cima wceq vm cv cfv wrex simpr simpl syl eqcomd eleq2d mpbid wss wb ssid a1i jca gfvelima vk id fveq2d eqeq2d cbvrexvw bitr4i rspcev ex rexlimdva mpd ) BFGZCFGZHZBCDIZHZDBJZCKZHZECGZHZELMZDNZKZLBOZEAMZDNZKZABOZVGVOVKVGEVCGZVOVGVFVPVEVFPVGCVCEVGVCCVGVEVDVEVFQZVBVDPRSTUAVGVABBUBZHVPVOUCVGVAVRVGVEVAVQVEVBVAVBVDQUTVAPRRVRVGBUDUEUFABCEBDUGRUAVOVKUCVGVOEUHMZDNZKZUHBOVKVNWAAUHBVLVSKZVMVTEWBVLVSDWBUIUJUKULVJWALUHBVHVSKZVIVTEWCVHVSDWCUIUJUKULUMUEUAVGVJVOLBVGVHBGZHZVJVOWEVJHZWDVJHVOWFWDVJWFWEWDWEVJQVGWDPRWEVJPUFVNVJAVHBVLVHKZVMVIEWGVLVHDWGUIUJUKUNRUOUPUQ $.
$}
