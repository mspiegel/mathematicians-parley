$( proofs/setmm/value-of-inverse/value-of-inverse, elaborated from proofs/setmm/value-of-inverse.proof by parley build.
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
  proofs.setmm.value-of-inverse.value-of-inverse $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -1-1-> B ) ) /\ ( C " A ) = B ) /\ D e. B ) -> ( C ` ( `' C ` D ) ) = D ) $=
    ( cvv wcel wa wf wf1 cima wceq vm cv cfv wrex ccnv vx simpl id syl simpr jca proofs.setmm.value-of-onto.value-of-onto wb vk fveq2d eqeq2d cbvrexvw bitr4i a1i mpbid gf1cnvfv1 eqcomd eqeq1d eqtrd ex rexlimdva mpd ) AEFZBEFZGZABCHZABCIZGZGZCAJZBKZGZDBFZGZDLMZCNZKZLAOZDCPZNZCNZDKZVJDQMZCNZKZQAOZVNVJVAVBGZVGGZVIGWBVJWDVIVJWCVGVJVAVBVJUSUTVJVHUSVHVIRZVHVEUSVEVGRZVEVAUSVAVDRZVAUSUSUSUTRUSSTTTTVJVHUTWEVHVEUTWFVEVAUTWGUSUTUATTTUBVJVDVBVJVHVDWEVHVEVDWFVAVDUAZTZTZVBVCRTUBVJVHVGWEVEVGUATUBVHVIUAUBQABCDUCTWBVNUDVJWBDUEMZCNZKZUEAOVNWAWMQUEAVSWKKZVTWLDWNVSWKCWNSUFUGUHVMWMLUEAVKWKKZVLWLDWOVKWKCWOSUFUGUHUIUJUKVJVMVRLAVJVKAFZGZVMVRWQVMGZVQVLDWRVPVKCWRVLVONZVKKZVPVKKWRVCWPGWTWRVCWPWRVDVCWRWQVDWQVMRZWQVJVDVJWPRWJTTVBVCUATWRWQWPXAVJWPUATUBABVKCULTWRWSVPVKWRVLDVOWRDVLWQVMUAZUMZUFUNUKUFXCUOUPUQUR $.
$}
