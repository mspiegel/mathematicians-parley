$( tests/elaborator/a-phrase-about-a-group/an-element-of-a-trivial-group, elaborated from tests/elaborator/a-phrase-about-a-group.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d g h m $.
  $d A g h m $.
  $d B g h m $.
  tests.elaborator.a-phrase-about-a-group.an-element-of-a-trivial-group $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ A. g e. ( Base ` A ) g = ( 0g ` A ) ) -> B = ( 0g ` A ) ) $=
    ( cgrp wcel cbs cfv wa cv c0g wceq wral vh simpr wb biid a1i mpbid vm id eqeq1d cbvralvw bitr4i wi simpl syl rspcv mpd ) ADEZBAFGZEZHZCIZAJGZKZCUJLZHZMIZUNKZMUJLZBUNKZUQUPUTUQUPUPULUPNUPUPOUQUPPQRUPUTOUQUPSIZUNKZSUJLUTUOVCCSUJUMVBKZUMVBUNVDTUAUBUSVCMSUJURVBKZURVBUNVETUAUBUCQRUQUKUTVAUDUQULUKULUPUEUIUKNUFUSVAMBUJURBKZURBUNVFTUAUGUFUH $.
$}
