$( proofs/euclid/triangle-equality-case/triangle-equality-case, elaborated from proofs/euclid/triangle-equality-case.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/geometry/triangle-equality-between.mm $]

${
  proofs.euclid.triangle-equality-case.triangle-equality-case $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( ( abs ` ( A - C ) ) + ( abs ` ( C - B ) ) ) = ( abs ` ( A - B ) ) ) /\ -. C = A ) /\ -. C = B ) -> ( A =/= C /\ ( ( B - C ) / ( A - C ) ) e. RR /\ ( ( B - C ) / ( A - C ) ) < 0 ) ) $=
    ( cc wcel wa cmin co cabs cfv caddc wceq wn wne cdiv cr cc0 clt wbr w3a simpl id syl simpr jca neqcomd stdlib.geometry.triangle-equality-between ) ADEZBDEZFZCDEZFZACGHZIJZCBGHZIJZKHZABGHZIJZLZFZCALZMZFZCBLZMZFZUHUKFZUIFZACLZMZFZVFFZUTFACNBCGHZUMOHZPEVOQRSTVGVMUTVGVLVFVGVIVKVGVHUIVGUHUKVGVDUHVDVFUAZVDVAUHVAVCUAZVAULUHULUTUAZULUJUHUJUKUAZUJUHUHUHUIUAUHUBUCUCUCUCUCVGVDUKVPVDVAUKVQVAULUKVRUJUKUDUCUCUCUEVGVDUIVPVDVAUIVQVAULUIVRULUJUIVSUHUIUDUCUCUCUCUEVGCAVGVDVCVPVAVCUDUCUFUEVDVFUDUEVGVDUTVPVDVAUTVQULUTUDUCUCUEACBUGUC $.
$}
