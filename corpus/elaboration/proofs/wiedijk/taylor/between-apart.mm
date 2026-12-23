$( proofs/wiedijk/taylor/between-apart, elaborated from proofs/wiedijk/taylor.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.wiedijk.taylor.between-apart $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ ( ( A < C /\ C < B ) \/ ( B < C /\ C < A ) ) ) -> -. C = A ) $=
    ( cr wcel wa clt wbr wo wceq wn simpl id syl simpr simpld gtned neneqd simprd ltned wb biid a1i mpbid mpjaodan ) ADEZBDEZFZCDEZFZACGHZCBGHZFZBCGHZCAGHZFZIZFZUMCAJKUPURUMFZCAUSACUSURUFURUMLURUJUFUJUQLZUJUHUFUHUILUHUFUFUFUGLUFMNNNNUSUKULURUMOPQRURUPFZCAVACAVAURUIURUPLURUJUIUTUHUIONNVAUNUOURUPOSTRURUQUQUJUQOUQUQUAURUQUBUCUDUE $.
$}
