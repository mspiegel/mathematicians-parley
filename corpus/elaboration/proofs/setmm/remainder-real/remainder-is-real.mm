$( proofs/setmm/remainder-real/remainder-is-real, elaborated from proofs/setmm/remainder-real.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  proofs.setmm.remainder-real.remainder-is-real $p |- ( ( ( A e. RR /\ B e. RR ) /\ 0 < B ) -> ( A mod B ) e. RR ) $=
    ( cr wcel wa cc0 clt wbr vm cv cdiv co cfl cfv wceq wex cmo cvv fvex a1i elisset syl cmul cmin simpl id simpr cz wn wne 0re gtned neneqd wb df-ne bicomd mpbid redivcld flcl eqeltrd zre remulcld resubcld w3a 3jca gmodval jca oveq2d eqeq2d eqcomd eleq1d ex exlimdv mpd ) ACDZBCDZEZFBGHZEZIJZABKLZMNZOZIPZABQLZCDZVSWBRDZWDWGVSWAMSTIWBRUAUBVSWCWFIVSWCWFVSWCEZABVTUCLZUDLZCDWFWHAWIWHVSVOVSWCUEZVSVQVOVQVRUEZVQVOVOVOVPUEZVOUFZUBZUBZUBZWHBVTWHVSVPWKVSVQVPWLVOVPUGZUBZUBZWHVTUHDZVTCDWHVTWBUHVSWCUGZWHWACDZWBUHDZWHABWQWTWHBFOZUIZBFUJZWHVSXFWKVSBFVSFBFCDZVSUKTZVQVRUGZULZUMZUBZWHXGXFXGXFUNZWHBFUOZTZUPZUQZURZWAUSZUBZUTZVTVAUBVBVCWHWJWECWHWEWJWHWEABWBUCLZUDLZOZWEWJOZWHVOVPVRVDYEWHVOVPVRWQWTWHVSVRWKXJUBVEABVFUBWHYFYEWHWJYDWEWHWIYCAUDWHVTWBBUCWHWCXAEWCWHWCXAXBYBVGWCXAUEUBVHVHVIUPUQVJVKUQVLVMVN $.
$}
