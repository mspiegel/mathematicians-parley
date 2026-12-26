$( proofs/setmm/images-of-parts-under-a-one-to-one-map/images-of-parts-under-a-one-to-one-map, elaborated from proofs/setmm/images-of-parts-under-a-one-to-one-map.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ proofs/setmm/image-of-a-point-under-a-one-to-one-map/image-of-a-point-under-a-one-to-one-map.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  $d D m $.
  $d E m $.
  proofs.setmm.images-of-parts-under-a-one-to-one-map.images-of-parts-under-a-one-to-one-map $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -1-1-> B ) ) /\ D e. ~P A ) /\ E e. ~P A ) -> ( ( C " D ) C_ ( C " E ) <-> D C_ E ) ) $=
    ( cvv wcel wa wf wf1 cpw cima wss vm cv wral cfv simpl simpr syl w3a elpwi 3jca gfnfvima jca ssel2 wb id simpld proofs.setmm.image-of-a-point-under-a-one-to-one-map.image-of-a-point-under-a-one-to-one-map mpbid ralrimiva dfss3 a1i mpbird imass2 impbida ) AFGZBFGZHZABCIZABCJZHZHZDAKZGZHZEVEGZHZCDLZCELZMZDEMZVIVLHZVMNOZEGZNDPZVNVPNDVNVODGZHZVOCQZVKGZVPVSVLVTVJGZHWAVSVLWBVSVNVLVNVRRZVIVLSTVSVADAMZVRUAWBVSVAWDVRVSVNVAWCVNVIVAVIVLRZVIVCVAVIVGVCVGVHRZVGVDVCVDVFRZUTVCSZTZTZVAVBRTTTVSVFWDVSVNVFWCVNVIVFWEVIVGVFWFVDVFSZTZTZTZDAUBZTZVNVRSZUCABVODCUDTUEVJVKVTUFTVSVDVOAGZHZVHHWAVPUGVSWSVHVSVDWRVSUTVCVSURUSVSVNURWCVNVIURWEVIVGURWFVGVDURWGVDUTURUTVCRZUTURURURUSRURUHTTTTTTVSVNUSWCVNVIUSWEVIVGUSWFVGVDUSWGVDUTUSWTURUSSTTTTTUEVSVAVBVSVAVBVSVNVCWCVNVIVCWEWJTZTZUIVSVCVBXBVAVBSTUEUEVSWDVRHWRVSWDVRWPWQUEDAVOUFTUEVSVNVHWCVNVIVHWEVGVHSTTUEABCVOEUJTUKULVMVQUGVNNDEUMUNUOVIVMHVMVLVIVMSDECUPTUQ $.
$}
