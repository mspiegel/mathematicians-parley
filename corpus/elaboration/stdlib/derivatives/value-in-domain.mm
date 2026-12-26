$( stdlib/derivatives/value-in-domain, elaborated from corpus/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  stdlib.derivatives.value-in-domain $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. dom B ) -> ( B ` C ) e. RR ) $=
    ( cr cpw wcel wf wa cdm cfv simpl simpr syl wceq fdm eleq2d mpbid jca ffvelcdm ) ADEZFZADBGZHZCBIZFZHZUBCAFZHCBJDFUFUBUGUFUCUBUCUEKZUAUBLZMZUFUEUGUCUELUFUDACUFUBUDANUJADBOMPQRADCBSM $.
$}
