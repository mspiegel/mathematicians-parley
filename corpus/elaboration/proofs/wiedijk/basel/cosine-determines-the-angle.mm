$( proofs/wiedijk/basel/cosine-determines-the-angle, elaborated from proofs/wiedijk/basel.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  proofs.wiedijk.basel.cosine-determines-the-angle $p |- ( ( ( A e. ( 0 [,] _pi ) /\ B e. ( 0 [,] _pi ) ) /\ A < B ) -> -. ( cos ` A ) = ( cos ` B ) ) $=
    ( cc0 cpi cicc co wcel wa clt wbr ccos cfv cr 0re a1i pire simpl simpr syl geliccre syl3anc recoscld wb id jca cosord mpbid ltned neneqd neqcomd ) ACDEFZGZBUKGZHZABIJZHZBKLZAKLZUPUQURUPUQURUPBUPCMGZDMGZUMBMGUSUPNOUTUPPOUPUNUMUNUOQZULUMRZSZCDBTUAUBUPUOUQURIJZUNUORUPUNUOVDUCUPULUMUPUNULVAUNULULULUMQULUDSSVCUEABUFSUGUHUIUJ $.
$}
