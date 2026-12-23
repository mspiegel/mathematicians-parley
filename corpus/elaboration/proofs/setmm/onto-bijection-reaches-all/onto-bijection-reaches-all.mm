$( proofs/setmm/onto-bijection-reaches-all/onto-bijection-reaches-all, elaborated from proofs/setmm/onto-bijection-reaches-all.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/value-of-onto/value-of-onto.mm $]

${
  $d j k m x y $.
  $d A j k m x y $.
  $d B j k m x y $.
  $d C j k m x y $.
  proofs.setmm.onto-bijection-reaches-all.onto-bijection-reaches-all $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -1-1-> B ) ) /\ ( C " A ) = B ) -> A. y e. B E. x e. A y = ( C ` x ) ) $=
    ( cvv wcel wa wf wf1 cima wceq vm cv cfv wrex wral simpl id syl simpr jca proofs.setmm.value-of-onto.value-of-onto ralrimiva wb vj vk fveq2d eqeq2d cbvrexvw ralbii eqeq1d rexbidva cbvralvw bitri bitr4i a1i mpbid ) CFGZDFGZHZCDEIZCDEJZHZHZECKZDLZHZMNZANZEOZLZACPZMDQZBNZVKLZACPZBDQZVHVMMDVHVIDGZHZVAVBHZVGHZVSHVMVTWBVSVTWAVGVTVAVBVTUSUTVTVHUSVHVSRZVHVEUSVEVGRZVEVAUSVAVDRZVAUSUSUSUTRUSSTTTTVTVHUTWCVHVEUTWDVEVAUTWEUSUTUATTTUBVTVHVBWCVHVDVBVHVEVDWDVAVDUATVBVCRTTUBVTVHVGWCVEVGUATUBVHVSUAUBACDEVIUCTUDVNVRUEVHVNUFNZUGNZEOZLZUGCPZUFDQZVRVNVIWHLZUGCPZMDQWKVMWMMDVLWLAUGCVJWGLZVKWHVIWNVJWGEWNSZUHZUIUJUKWMWJMUFDVIWFLZWLWIUGCWQWGCGZHZVIWFWHWSWQWQWQWRRWQSTULUMUNUOVRVOWHLZUGCPZBDQWKVQXABDVPWTAUGCWNVKWHVOWPUIUJUKXAWJBUFDVOWFLZWTWIUGCXBWRHZVOWFWHXCXBXBXBWRRXBSTULUMUNUOUPUQUR $.
$}
