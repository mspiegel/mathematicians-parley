$( proofs/setmm/set-order-laws/intersection-keeps-order, elaborated from proofs/setmm/set-order-laws.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  proofs.setmm.set-order-laws.intersection-keeps-order $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ A C_ B ) -> ( A i^i C ) C_ ( B i^i C ) ) $=
    ( cvv wcel wa wss cin vm cv wral simpl simpr syl wb elin a1i mpbid jca ssel2 simprd mpbird ralrimiva dfss3 ) ADEZBDEZFZCDEZFZABGZFZACHZBCHZGZIJZUMEZIULKZUKUPIULUKUOULEZFZUPUOBEZUOCEZFZUSUTVAUSVBUTUSUTVAUSUJUOAEZFZUTUSUJVCUSUKUJUKURLZUIUJMZNZUSVCVAFZVCUSURVHUKURMZURVHOZUSUOACPZQZRZVCVALZNZSZABUOTZNZUSVCVAVMUAZSZUTVALNUSVBVAVTUTVAMNSUPVBOUSUOBCPQUBUCUNUQOUKIULUMUDQUB $.
$}
