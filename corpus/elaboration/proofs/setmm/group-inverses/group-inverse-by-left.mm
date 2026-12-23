$( proofs/setmm/group-inverses/group-inverse-by-left, elaborated from proofs/setmm/group-inverses.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/group-inverses/group-left-inverse.mm $]
$[ proofs/setmm/group-inverses/group-left-identity.mm $]

${
  proofs.setmm.group-inverses.group-inverse-by-left $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) -> ( ( ( invg ` A ) ` B ) = C <-> ( C ( +g ` A ) B ) = ( 0g ` A ) ) ) $=
    ( cgrp wcel cbs cfv wa cminusg wceq cplusg co c0g simpl id syl simpr jca proofs.setmm.group-inverses.group-left-inverse oveq1d eqeq1d mpbid eqid grpinvcl proofs.setmm.group-inverses.group-left-identity eqcomd eqtrd w3a 3jca grpass grprinv oveq2d grprid impbida ) ADEZBAFGZEZHZCUPEZHZBAIGZGZCJZCBAKGZLZAMGZJZUTVCHZVBBVDLZVFJZVGVHURVJVHUOUQVHUTUOUTVCNZUTURUOURUSNZURUOUOUOUQNZUOOZPZPZPVHUTUQVKUTURUQVLUOUQQZPZPRABSPVHVIVEVFVHVBCBVDUTVCQTUAUBUTVGHZVBCVFVDLZCVSVBCBVBVDLZVDLZVTVSVBVEVBVDLZWBVSVBVFVBVDLZWCVSWDVBVSUOVBUPEZHWDVBJVSUOWEVSUTUOUTVGNZVPPZVSURWEVSUOUQWGVSUTUQWFVRPZRZUPAVABUPUCZVAUCZUDZPZRAVBUEPUFVSVFVEVBVDVSVEVFUTVGQUFTUGVSUOUSUQWEUHZHWCWBJVSUOWNWGVSUSUQWEVSUTUSWFURUSQZPZWHWMUIRUPVDACBVBWJVDUCZUJPUGVSWAVFCVDVSURWAVFJWIUPVDAVABVFWJWQVFUCZWKUKPULUGVSUOUSHVTCJVSUOUSWGWPRUPVDACVFWJWQWRUMPUGUN $.
$}
