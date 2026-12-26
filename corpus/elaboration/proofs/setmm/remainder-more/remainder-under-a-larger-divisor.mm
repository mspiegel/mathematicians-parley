$( proofs/setmm/remainder-more/remainder-under-a-larger-divisor, elaborated from proofs/setmm/remainder-more.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/remainder-real/remainder-is-real.mm $]
$[ proofs/setmm/remainder-bounds/remainder-nonnegative.mm $]
$[ proofs/setmm/remainder-bounds/remainder-below-divisor.mm $]
$[ proofs/setmm/remainder-facts/remainder-of-small.mm $]

${
  proofs.setmm.remainder-more.remainder-under-a-larger-divisor $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ 0 < B ) /\ 0 < C ) /\ B <_ C ) -> ( ( A mod B ) mod C ) = ( A mod B ) ) $=
    ( cr wcel wa cc0 clt wbr cle cmo co wceq simpl id syl simpr jca proofs.setmm.remainder-real.remainder-is-real proofs.setmm.remainder-bounds.remainder-nonnegative proofs.setmm.remainder-bounds.remainder-below-divisor ltletrd proofs.setmm.remainder-facts.remainder-of-small ) ADEZBDEZFZCDEZFZGBHIZFZGCHIZFZBCJIZFZABKLZDEZUGFZUKFZGUOJIZFZUOCHIZFUOCKLUOMUNUTVAUNURUSUNUQUKUNUPUGUNUFUIFZUPUNUFUIUNUDUEUNULUDULUMNZULUJUDUJUKNZUJUHUDUHUINZUHUFUDUFUGNZUFUDUDUDUENZUDOZPZPZPZPZPZUNULUEVCULUJUEVDUJUHUEVEUHUFUEVFUDUEQZPZPZPZPZRZUNULUIVCULUJUIVDUHUIQZPZPZRZABSZPZUNULUGVCULUJUGVDUJUHUGVEUFUGQZPZPZPZRUNULUKVCUJUKQPRUNVBUSWCABTPRUNUOBCWEVRWIUNVBUOBHIWCABUAPULUMQUBRUOCUCP $.
$}
