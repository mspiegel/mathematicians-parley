$( tests/elaborator/identity-left-out/an-obtain-without-its-zero, elaborated from tests/elaborator/identity-left-out.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m q $.
  $d A k m q $.
  $d B k m q $.
  tests.elaborator.identity-left-out.an-obtain-without-its-zero $p |- ( ( ( A e. ZZ /\ B e. NN ) /\ E. q e. ZZ ( ( q x. B ) + 0 ) = A ) -> E. k e. ZZ ( k x. B ) = A ) $=
    ( cz wcel cn wa cv cmul co cc0 caddc wceq wrex vm simpr wb id oveq1d eqeq1d cbvrexvw a1i mpbid simpl syl eqcomd cc zcn nncn mulcld addrid eqeq2d jca rspcev ex rexlimdva mpd ) AEFZBGFZHZDIZBJKZLMKZANZDEOZHZPIZBJKZLMKZANZPEOZCIZBJKZANZCEOZVGVFVLVAVFQVFVLRVGVEVKDPEVBVHNZVDVJAVQVCVILMVQVBVHBJVQSTTUAUBUCUDVGVKVPPEVGVHEFZHZVKVPVSVKHZVRVIANZHVPVTVRWAVTVSVRVSVKUEZVGVRQZUFZVTAVIVTAVJNAVINVTVJAVSVKQUGVTVJVIAVTVIUHFVJVINVTVHBVTVRVHUHFWDVHUIUFVTUTBUHFVTVSUTWBVSVGUTVGVRUEVGVAUTVAVFUEUSUTQUFUFUFBUJUFUKVIULUFUMUDUGUNVOWACVHEVMVHNZVNVIAWEVMVHBJWESTUAUOUFUPUQUR $.
$}
