$( proofs/setmm/value-and-inverse-agree/value-and-inverse-agree, elaborated from proofs/setmm/value-and-inverse-agree.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/inverse-of-value/inverse-of-value.mm $]
$[ proofs/setmm/value-of-inverse/value-of-inverse.mm $]

${
  proofs.setmm.value-and-inverse-agree.value-and-inverse-agree $p |- ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -1-1-> B ) ) /\ ( C " A ) = B ) /\ D e. A ) /\ E e. B ) -> ( ( C ` D ) = E <-> ( `' C ` E ) = D ) ) $=
    ( cvv wcel wa wf wf1 cima wceq cfv ccnv simpl id syl simpr jca simpld proofs.setmm.inverse-of-value.inverse-of-value fveq2d eqeq1d mpbid proofs.setmm.value-of-inverse.value-of-inverse impbida ) AFGZBFGZHZABCIZABCJZHZHZCAKZBLZHZDAGZHZEBGZHZDCMZELZECNZMZDLZUTVBHZVAVCMZDLZVEVFURVHVFUPUQVFUMUOVFUIULVFUGUHVFUTUGUTVBOZUTURUGURUSOZURUPUGUPUQOZUPUMUGUMUOOZUMUIUGUIULOZUIUGUGUGUHOZUGPZQZQZQZQZQZQVFUTUHVIUTURUHVJURUPUHVKUPUMUHVLUMUIUHVMUGUHRZQZQZQZQZQSVFUJUKVFUJUKVFUTULVIUTURULVJURUPULVKUPUMULVLUIULRZQZQZQZQZTVFULUKWJUJUKRZQSSVFUTUOVIUTURUOVJURUPUOVKUMUORZQZQZQSVFUTUQVIUTURUQVJUPUQRQQSABCDUAQVFVGVDDVFVAEVCUTVBRUBUCUDUTVEHZVDCMZELZVBWOUPUSHWQWOUPUSWOUMUOWOUIULWOUGUHWOUTUGUTVEOZVTQWOUTUHWRWEQSWOUJUKWOUJUKWOUTULWRWIQZTWOULUKWSWKQSSWOUTUOWRWNQSWOUTUSWRURUSRQSABCEUEQWOWPVAEWOVDDCUTVERUBUCUDUF $.
$}
