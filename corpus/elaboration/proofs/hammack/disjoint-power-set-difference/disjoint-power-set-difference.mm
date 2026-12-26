$( proofs/hammack/disjoint-power-set-difference/disjoint-power-set-difference, elaborated from proofs/hammack/disjoint-power-set-difference.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  proofs.hammack.disjoint-power-set-difference.disjoint-power-set-difference $p |- ( ( ( A e. _V /\ B e. _V ) /\ ( A i^i B ) = (/) ) -> ( ~P A \ ~P B ) C_ ~P ( A \ B ) ) $=
    ( cvv wcel wa cin c0 wceq cpw cdif wss vm cv wral vk wn simpl simpr wb eldif a1i mpbid syl elex elpwg jca ssel2 disjel mpbird ralrimiva dfss3 ) ACDZBCDZEZABFZGHZEZAIZBIZJZABJZIZKZLMZVBDZLUTNZUQVELUTUQVDUTDZEZVEVDVAKZVHVIOMZVADZOVDNZVHVKOVDVHVJVDDZEZVKVJADZVJBDZPZEZVNVOVQVNVDAKZVMEZVOVNVSVMVNVHVSVHVMQZVHVDURDZVSVHWBVDUSDZPZEZWBVHVGWEUQVGRZVGWESZVHVDURUSTZUAZUBZWBWDQZUCZVHVDCDZWBVSSZVHVGWMWFVDUTUDZUCZVDACUEZUCZUBZUCZVHVMRZUFZVDAVJUGZUCZVNUPVOEVQVNUPVOVNVHUPWAVHUQUPUQVGQUNUPRUCUCXDUFABVJUHUCUFVKVRSVNVJABTUAUIUJVIVLSVHOVDVAUKUAUIVHWMVEVISWPVDVACUEUCUIUJVCVFSUQLUTVBUKUAUI $.
$}
