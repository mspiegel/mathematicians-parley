$( tests/elaborator/relations-written-the-other-way/an-obtained-part-written-the-other-way, elaborated from tests/elaborator/relations-written-the-other-way.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ proofs/setmm/value-of-onto/value-of-onto.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  tests.elaborator.relations-written-the-other-way.an-obtained-part-written-the-other-way $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -1-1-> B ) ) /\ B = ( C " A ) ) /\ D e. B ) -> ( `' C ` D ) e. A ) $=
    ( cvv wcel wa wf wf1 cima wceq vm cv cfv wrex ccnv vx simpl id syl simpr jca eqcomd proofs.setmm.value-of-onto.value-of-onto wb vk fveq2d eqeq2d cbvrexvw bitr4i a1i mpbid gf1cnvfv1 eleq1d ex rexlimdva mpd ) AEFZBEFZGZABCHZABCIZGZGZBCAJZKZGZDBFZGZDLMZCNZKZLAOZDCPZNZAFZVIDQMZCNZKZQAOZVMVIUTVAGZVEBKZGZVHGVTVIWCVHVIWAWBVIUTVAVIURUSVIVGURVGVHRZVGVDURVDVFRZVDUTURUTVCRZUTURURURUSRURSTTTTVIVGUSWDVGVDUSWEVDUTUSWFURUSUATTTUBVIVCVAVIVGVCWDVGVDVCWEUTVCUAZTZTZVAVBRTUBVIBVEVIVGVFWDVDVFUATUCUBVGVHUAUBQABCDUDTVTVMUEVIVTDUFMZCNZKZUFAOVMVSWLQUFAVQWJKZVRWKDWMVQWJCWMSUGUHUIVLWLLUFAVJWJKZVKWKDWNVJWJCWNSUGUHUIUJUKULVIVLVPLAVIVJAFZGZVLVPWPVLGZWOVPWQWPWOWPVLRZVIWOUAZTZWQVJVOAWQVJVKVNNZKVJVOKWQXAVJWQVBWOGXAVJKWQVBWOWQVCVBWQWPVCWRWPVIVCVIWORWITTVAVBUATWTUBABVJCUMTUCWQXAVOVJWQVKDVNWQDVKWPVLUAUCUGUHULUNULUOUPUQ $.
$}
