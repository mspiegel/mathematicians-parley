$( proofs/setmm/group-cancellation/quotient-and-product, elaborated from proofs/setmm/group-cancellation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/group-cancellation/quotient-times-divisor.mm $]

${
  proofs.setmm.group-cancellation.quotient-and-product $p |- ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) /\ D e. ( Base ` A ) ) -> ( ( B ( +g ` A ) ( ( invg ` A ) ` C ) ) = D <-> ( D ( +g ` A ) C ) = B ) ) $=
    ( cgrp wcel cbs cfv wa cminusg cplusg co wceq simpl id syl simpr jca proofs.setmm.group-cancellation.quotient-times-divisor oveq1d eqeq1d mpbid c0g eqcomd w3a eqid grpinvcl 3jca grpass grprinv oveq2d eqeq2d eqtrd grprid impbida ) AEFZBAGHZFZIZCUQFZIZDUQFZIZBCAJHZHZAKHZLZDMZDCVFLZBMZVCVHIZVGCVFLZBMZVJVKVAVMVKUSUTVKUPURVKVCUPVCVHNZVCVAUPVAVBNZVAUSUPUSUTNZUSUPUPUPURNZUPOZPZPZPZPVKVCURVNVCVAURVOVAUSURVPUPURQPPPRVKVCUTVNVCVAUTVOUSUTQZPZPRABCSPVKVLVIBVKVGDCVFVCVHQTUAUBVCVJIZVGDAUCHZVFLZDWDVGVIVEVFLZWFWDBVIVEVFWDVIBVCVJQUDTWDWGDCVEVFLZVFLZMZWGWFMWDUPVBUTVEUQFZUEZIWJWDUPWLWDVCUPVCVJNZWAPZWDVBUTWKWDVCVBWMVAVBQZPZWDVCUTWMWCPZWDUPUTIZWKWDUPUTWNWQRZUQAVDCUQUFZVDUFZUGPUHRUQVFADCVEWTVFUFZUIPWDWIWFWGWDWHWEDVFWDWRWHWEMWSUQVFAVDCWEWTXBWEUFZXAUJPUKULUBUMWDUPVBIWFDMWDUPVBWNWPRUQVFADWEWTXBXCUNPUMUO $.
$}
