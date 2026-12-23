$( tests/stdlib/sums/a-real-sum-add-one, elaborated from tests/stdlib/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A x $.
  $d B x $.
  $d C x $.
  $d D x $.
  tests.stdlib.sums.a-real-sum-add-one $p |- ( ( ( ( ( ( A e. _V /\ B e. ~P A ) /\ B e. Fin ) /\ C e. A ) /\ -. C e. B ) /\ D : A --> RR ) -> sum_ x e. ( B u. { C } ) ( D ` x ) = ( sum_ x e. B ( D ` x ) + ( D ` C ) ) ) $=
    ( cvv wcel cpw wa cfn wn cr wf cv cfv simpl simpr syl wss wi elpwi a1i mpd ffvelcdmda wceq id fveq2d gsumaddonere ) BFGZCBHZGZIZCJGZIZDBGZIZDCGZKZIZBLEMZIZCDANZEODEOABVAUSUMUSUTPZUSUPUMUPURPZUPUNUMUNUOPZULUMQRRRVAUKCBSZVAUSUKVCUSUPUKVDUPUNUKVEUNULUKULUMPUIUKQRRRRUKVFTVACBUAUBUCVAUSUOVCUSUPUOVDUNUOQRRVAUSURVCUPURQRVABLVBEUSUTQUDVBDUEZVBDEVGUFUGUH $.
$}
