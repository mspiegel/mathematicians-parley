$( proofs/hammack/image-of-preimage-of-image/image-of-preimage-of-image, elaborated from proofs/hammack/image-of-preimage-of-image.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]
$[ proofs/hammack/preimage-of-image/subset-of-preimage-of-image.mm $]
$[ stdlib/sets/subset-antisymmetric.mm $]

${
  $d j k m p x $.
  $d A j k m p x $.
  $d B j k m p x $.
  $d C j k m p x $.
  $d D j k m p x $.
  proofs.hammack.image-of-preimage-of-image.image-of-preimage-of-image $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ D e. ~P A ) -> ( C " ( `' C " ( C " D ) ) ) = ( C " D ) ) $=
    ( cvv wcel wa wf cpw ccnv cima wss wceq simpl simpr syl id fex syl2anc imaexg jca vk cv wral vj cfv wrex vx wb vm gelpreima mpbid simpld ralrimiva dfss3 a1i mpbird gfvelima vp fveq2d eqeq2d cbvrexvw bitr4i eqcomd eleq1d ex rexlimdva mpd proofs.hammack.preimage-of-image.subset-of-preimage-of-image imass2 stdlib.sets.subset-antisymmetric ) AEFZBEFZGZABCHZGZDAIZFZGZCCJZCDKZKZKZEFZWAEFZGZWCWALZGZWAWCLZGWCWAMVSWHWIVSWFWGVSWDWEVSCEFZWDVSVOVLWJVSVPVOVPVRNZVNVOOZPZVSVPVLWKVPVNVLVNVONZVNVLVLVLVMNZVLQZPZPZPZABECRZSZCWBETPVSWJWEXACDETPUAVSWGUBUCZWAFZUBWCUDZVSXCUBWCVSXBWCFZGZXBUEUCZCUFZMZUEWBUGZXCXFXBUHUCZCUFZMZUHWBUGZXJXFXEXNVSXEOXFVOWBALZGXEXNUIXFVOXOXFVSVOVSXENZWMPZXFVSXOXPVSXOUJUCZAFZUJWBUDZVSXSUJWBVSXRWBFZGZXSXRCUFZWAFZYBYAXSYDGZVSYAOYBVOYAYEUIYBVSVOVSYANWMPABXRWACUKPULUMUNXOXTUIVSUJWBAUOUPUQPUAUHABXBWBCURPULXNXJUIXFXNXBUSUCZCUFZMZUSWBUGXJXMYHUHUSWBXKYFMZXLYGXBYIXKYFCYIQUTVAVBXIYHUEUSWBXGYFMZXHYGXBYJXGYFCYJQUTVAVBVCUPULXFXIXCUEWBXFXGWBFZGZXIXCYLXIGZXHWAFZXCYMXGAFZYNGZYNYMYKYPYMYLYKYLXINZXFYKOPYMVOYKYPUIYMYLVOYQYLXFVOXFYKNXQPPABXGWACUKPULYOYNOPYMXHXBWAYMXBXHYLXIOVDVEULVFVGVHUNWGXDUIVSUBWCWAUOUPUQUAVSDWBLZWIVSVSYRVSVPVRVSVNVOVSVLVMWSVSVPVMWKVPVNVMWNVLVMOPPUAWMUAVPVROUAABCDVIPDWBCVJPUAWCWAVKP $.
$}
