$( proofs/setmm/size-without-a-pair/size-without-a-pair, elaborated from proofs/setmm/size-without-a-pair.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/size-of-difference/size-of-difference.mm $]

${
  proofs.setmm.size-without-a-pair.size-without-a-pair $p |- ( ( ( ( ( A e. _V /\ B e. A ) /\ C e. A ) /\ A e. Fin ) /\ -. B = C ) -> ( # ` ( A \ { B , C } ) ) = ( ( # ` A ) - 2 ) ) $=
    ( cvv wcel wa cfn wceq wn cpr cdif chash cfv cmin co c2 wss simpl id syl prex a1i jca simpr prssi proofs.setmm.size-of-difference.size-of-difference wne wb df-ne bicomd mpbid elex hashprg oveq2d eqeq2d ) ADEZBAEZFZCAEZFZAGEZFZBCHZIZFZABCJZKZLMZALMZVFLMZNOZHZVHVIPNOZHVEUPVFDEZFZVAFZVFAQZFVLVEVPVQVEVOVAVEUPVNVEVBUPVBVDRZVBUTUPUTVARZUTURUPURUSRZURUPUPUPUQRUPSTTTTVNVEBCUAUBUCVEVBVAVRUTVAUDTUCVEUQUSFVQVEUQUSVEVBUQVRVBUTUQVSUTURUQVTUPUQUDZTZTZTZVEVBUSVRVBUTUSVSURUSUDZTZTZUCBCAUETUCAVFUFTVEVKVMVHVEVJPVINVEBCUGZVJPHZVEVDWHVBVDUDVEWHVDWHVDUHVEBCUIUBUJUKVEBDEZCDEZFWHWIUHVEWJWKVEUQWJWDBAULTVEUSWKWGCAULTUCBCDDUMTUKUNUOUK $.
$}
