$( proofs/hammack/rational-cube-root-of-two/even-cube, elaborated from proofs/hammack/rational-cube-root-of-two.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ proofs/hammack/rational-cube-root-of-two/odd-cube.mm $]

${
  proofs.hammack.rational-cube-root-of-two.even-cube $p |- ( ( A e. ZZ /\ 2 || ( A ^ 3 ) ) -> 2 || A ) $=
    ( cz wcel c2 c3 cexp co cdvds wbr wa wn wo simpl id syl gevenodd wi simpr jca proofs.hammack.rational-cube-root-of-two.odd-cube gnotboth pm2.21dd ex pm2.01d orel2 mpd ) ABCZDAEFGZHIZJZDAHIZUGUKKZJZLZUKUJUGUNUJUGUGUGUIMUGNOAPOUJUMKZUNUKQUJUMUJUMUOUJUMJZUHBCZUIKZJZUOUPUGUMJUSUPUGUMUPUMUGUJUMRZUGULMOUTSATOUPUIUSKUPUJUIUJUMMUGUIROUHUAOUBUCUDUMUKUEOUF $.
$}
