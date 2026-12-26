$( proofs/setmm/not-either/not-either, elaborated from proofs/setmm/not-either.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.not-either.not-either $p |- ( ( A e. RR /\ B e. RR ) -> ( -. ( A = 0 \/ B = 0 ) <-> ( -. A = 0 /\ -. B = 0 ) ) ) $=
    ( cr wcel wa cc0 wceq wo wn simpr orc syl simpl pm2.21dd ex pm2.01d olc jca wi wne wb df-ne a1i bicomd mpbid orel2 mpd simpld impbida ) ACDZBCDZEZAFGZBFGZHZIZUMIZUNIZEZULUPEZUQURUTUMUTUMUQUTUMEZUOUQVAUMUOUTUMJUMUNKLVAUTUPUTUMMULUPJZLNOPUTUNUTUNURUTUNEZUOURVCUNUOUTUNJUNUMQLVCUTUPUTUNMVBLNOPRULUSEZUOVDUOUPVDUOEZUMUPVEUOUMVDUOJVEURUOUMSVEBFTZURVEURVFVEUSURVEVDUSVDUOMZULUSJZLZUQURJLVEVFURVFURUAZVEBFUBZUCZUDUEVLUEUNUMUFLUGVEUQURVIUHNOPUI $.
$}
