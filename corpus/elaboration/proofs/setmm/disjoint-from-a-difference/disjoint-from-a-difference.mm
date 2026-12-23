$( proofs/setmm/disjoint-from-a-difference/disjoint-from-a-difference, elaborated from proofs/setmm/disjoint-from-a-difference.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  proofs.setmm.disjoint-from-a-difference.disjoint-from-a-difference $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ ( ( A \ B ) i^i C ) = (/) ) -> ( C C_ A -> C C_ B ) ) $=
    ( cvv wcel wa cdif cin c0 wceq wss vm cv wral wn simpl simpr syl jca ssel2 wb eldif a1i mpbird disjel pm2.21dd ex pm2.18d ralrimiva dfss3 ) ADEZBDEZFZCDEZFZABGZCHZIJZFZCAKZCBKZUSUTFZVALMZBEZLCNZVBVDLCVBVCCEZFZVDVGVDOZVDVGVHFZVFVDVIVGVFVGVHPZVBVFQZRZVIURVCUPEZFVFOVIURVMVIVGURVJVGVBURVBVFPZVBUSURUSUTPUOURQRRRVIVMVCAEZVHFZVIVOVHVIUTVFFVOVIUTVFVIVGUTVJVGVBUTVNUSUTQRRVLSCAVCTRVGVHQSVMVPUAVIVCABUBUCUDSUPCVCUERUFUGUHUIVAVEUAVBLCBUJUCUDUG $.
$}
