$( proofs/hammack/difference-keeps-subset/subset-minus-a-set, elaborated from proofs/hammack/difference-keeps-subset.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  proofs.hammack.difference-keeps-subset.subset-minus-a-set $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ A C_ B ) -> ( A \ C ) C_ ( B \ C ) ) $=
    ( cvv wcel wa wss cdif vm cv wral wn simpl simpr syl wb eldif a1i mpbid jca ssel2 mpbird ralrimiva dfss3 ) ADEZBDEZFZCDEZFZABGZFZACHZBCHZGZIJZUMEZIULKZUKUPIULUKUOULEZFZUPUOBEZUOCEZLZFZUSUTVBUSUJUOAEZFUTUSUJVDUSUKUJUKURMUIUJNOUSVDVBFZVDUSURVEUKURNZURVEPZUSUOACQZRZSZVDVBMOTABUOUAOUSVEVBVJVDVBNOTUPVCPUSUOBCQRUBUCUNUQPUKIULUMUDRUB $.
$}
