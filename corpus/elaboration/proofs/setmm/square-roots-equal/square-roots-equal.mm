$( proofs/setmm/square-roots-equal/square-roots-equal, elaborated from proofs/setmm/square-roots-equal.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.square-roots-equal.square-roots-equal $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 <_ A ) /\ 0 <_ B ) -> ( ( sqrt ` A ) = ( sqrt ` B ) <-> A = B ) ) $=
    ( cr wcel wa cc0 cle wbr csqrt cfv wceq c2 cexp co simpl simpr syl id jca resqrtth oveq1d eqeq1d mpbid simprd eqcomd eqtrd fveq2d impbida ) ACDZBCDZEZFAGHZEZFBGHZEZAIJZBIJZKZABKZUOUREZAUQLMNZBUTVAAUTUNVAAKZUTUNVBUTUOUNUOUROZUMUNPZQZUTUPLMNZAKZVBUTUOVGVCUOUIULEVGUOUIULUOUMUIUMUNOZUMUKUIUKULOZUKUIUIUIUJOUIRQQQUOUMULVHUKULPZQZSATQQUTVFVAAUTUPUQLMUOURPUAUBUCSUDUEUTUJUNEVABKUTUJUNUTUOUJVCUOUMUJVHUMUKUJVIUIUJPQQQVESBTQUFUOUSEZUNURVLUNURVLUOUNUOUSOZVDQVLULURVLULURVLUOULVMVKQVLABIUOUSPUGSUDSUDUH $.
$}
