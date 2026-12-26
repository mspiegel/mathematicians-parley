$( tests/elaborator/unfolding-a-let/a-rational-letter-unfolded, elaborated from tests/elaborator/unfolding-a-let.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m p q x y $.
  $d A k m p q x y $.
  tests.elaborator.unfolding-a-let.a-rational-letter-unfolded $p |- ( A e. QQ -> E. p e. ZZ E. q e. NN A = ( p / q ) ) $=
    ( cq wcel vx cv vy cdiv co wceq cn wrex cz id wb elq a1i mpbid vk vm oveq2d eqeq2d cbvrexvw rexbii wa simpl syl oveq1d rexbidva bitri bitr4i ) ADEZAFGZHGZIJZKZHLMZFNMZACGZBGZIJZKZBLMZCNMZUMUMUSUMOUMUSPUMFHAQRSUSVEPUMUSATGZUAGZIJZKZUALMZTNMZVEUSAUNVGIJZKZUALMZFNMVKURVNFNUQVMHUALUOVGKZUPVLAVOUOVGUNIVOOUBUCUDUEVNVJFTNUNVFKZVMVIUALVPVGLEZUFZVLVHAVRUNVFVGIVRVPVPVPVQUGVPOUHUIUCUJUDUKVEAUTVGIJZKZUALMZCNMVKVDWACNVCVTBUALVAVGKZVBVSAWBVAVGUTIWBOUBUCUDUEWAVJCTNUTVFKZVTVIUALWCVQUFZVSVHAWDUTVFVGIWDWCWCWCVQUGWCOUHUIUCUJUDUKULRS $.
$}
