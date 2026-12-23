$( proofs/setmm/common-divisor-at-most-gcd/common-divisor-at-most-gcd, elaborated from proofs/setmm/common-divisor-at-most-gcd.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.common-divisor-at-most-gcd.common-divisor-at-most-gcd $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. NN ) /\ A || B ) /\ A || C ) -> A <_ ( B gcd C ) ) $=
    ( cn wcel wa cdvds wbr cgcd co cle simpl simpr syl jca cz w3a wi id nnz 3jca dvdsgcd mpd gcdnncl dvdsle ) ADEZBDEZFZCDEZFZABGHZFZACGHZFZABCIJZGHZAUOKHZUNUKUMFZUPUNUKUMUNULUKULUMLZUJUKMNULUMMOUNAPEZBPEZCPEZQURUPRUNUTVAVBUNUFUTUNULUFUSULUJUFUJUKLZUJUHUFUHUILZUHUFUFUFUGLZUFSZNZNZNZNZATZNZUNUGVAUNULUGUSULUJUGVCUJUHUGVDUFUGMZNZNZNZBTNUNUIVBUNULUIUSULUJUIVCUHUIMZNZNZCTNUAABCUBNUCUNUTUODEZFUPUQRUNUTVTVLUNUGUIFVTUNUGUIVPVSOBCUDNOAUOUENUC $.
$}
