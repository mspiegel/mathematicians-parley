$( tests/stdlib/sums/a-real-sum-add-one, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A x $.
  $d B x $.
  $d C x $.
  $d D x $.
  tests.stdlib.sums.a-real-sum-add-one $p |- ( ( ( ( ( ( A e. _V /\ B e. ~P A ) /\ B e. Fin ) /\ C e. A ) /\ -. C e. B ) /\ D : A --> RR ) -> sum_ x e. ( B u. { C } ) ( D ` x ) = ( sum_ x e. B ( D ` x ) + ( D ` C ) ) ) $=
    ( cvv wcel cpw wa cfn wn cr wf cv cfv simpl simpr syl wss wi elpwi a1i mpd ffvelcdmda wceq id fveq2d gsumaddonere ) BFGZCBHZGZIZCJGZIZDBGZIZDCGZKZIZBLEMZIZCDANZEODEOABVAUSUMUSUTPZUSUPUMUPURPZUPUNUMUNUOPZULUMQRRRVAUKCBSZVAUSUKVCUSUPUKVDUPUNUKVEUNULUKULUMPUIUKQRRRRUKVFTVACBUAUBUCVAUSUOVCUSUPUOVDUNUOQRRVAUSURVCUPURQRVABLVBEUSUTQUDVBDUEZVBDEVGUFUGUH $.
$}
