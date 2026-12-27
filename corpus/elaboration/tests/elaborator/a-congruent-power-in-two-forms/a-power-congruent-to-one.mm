$( tests/elaborator/a-congruent-power-in-two-forms/a-power-congruent-to-one, elaborated from tests/elaborator/a-congruent-power-in-two-forms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A n $.
  $d B n $.
  tests.elaborator.a-congruent-power-in-two-forms.a-power-congruent-to-one $p |- ( ( ( A e. NN /\ B e. ZZ ) /\ A. n e. NN0 A || ( ( B ^ n ) - 1 ) ) -> A || ( ( B ^ ( A - 1 ) ) - 1 ) ) $=
    ( cn wcel cz wa cv cexp co c1 cmin cdvds wbr cn0 wral simpr wi simpl id syl nnm1nn0 wceq oveq2d oveq1d breq2d rspcv mpd ) ADEZBFEZGZABCHZIJZKLJZMNZCOPZGZUPABAKLJZIJZKLJZMNZUKUPQUQUROEZUPVARUQUIVBUQUKUIUKUPSUKUIUIUIUJSUITUAUAAUBUAUOVACUROULURUCZUNUTAMVCUMUSKLVCULURBIVCTUDUEUFUGUAUH $.
$}
