$( proofs/setmm/subset-of-union-and-difference/subset-of-union-and-difference, elaborated from proofs/setmm/subset-of-union-and-difference.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  $d C k m $.
  proofs.setmm.subset-of-union-and-difference.subset-of-union-and-difference $p |- ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) -> ( A C_ ( B u. C ) <-> ( A \ B ) C_ C ) ) $=
    ( cvv wcel wa cun wss cdif vm cv wral simpr wn simpl wb eldif a1i mpbid syl simprd pm2.21dd wo jca ssel2 elun mpjaodan ralrimiva dfss3 mpbird vk orc olc exmid impbida ) ADEZBDEZFZCDEZFZABCGZHZABIZCHZUTVBFZVDJKZCEZJVCLZVEVGJVCVEVFVCEZFZVFBEZVGVGVJVKFZVKVGVJVKMVLVFAEZVKNZVLVJVMVNFZVJVKOVJVIVOVEVIMZVIVOPZVJVFABQZRZSZTUAUBVJVGMVJVFVAEZVKVGUCZVJVBVMFWAVJVBVMVJVEVBVEVIOUTVBMTVJVOVMVTVMVNOTUDAVAVFUETWAWBPVJVFBCUFRSUGUHVDVHPVEJVCCUIRUJUTVDFZVBUKKZVAEZUKALZWCWEUKAWCWDAEZFZWDBEZWEWINZWHWIFZWEWIWDCEZUCZWKWIWMWHWIMWIWLULTWEWMPZWKWDBCUFZRUJWHWJFZWEWMWPWLWMWPVDWDVCEZFWLWPVDWQWPWHVDWHWJOZWHWCVDWCWGOUTVDMTTWPWQWGWJFZWPWGWJWPWHWGWRWCWGMTWHWJMUDWQWSPWPWDABQRUJUDVCCWDUETWLWIUMTWNWPWORUJWIWJUCWHWIUNRUGUHVBWFPWCUKAVAUIRUJUO $.
$}
