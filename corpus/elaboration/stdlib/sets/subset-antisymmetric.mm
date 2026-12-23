$( stdlib/sets/subset-antisymmetric, elaborated from corpus/stdlib/sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d m t x $.
  $d A m t x $.
  $d B m t x $.
  stdlib.sets.subset-antisymmetric $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ A C_ B ) /\ B C_ A ) -> A = B ) $=
    ( cvv wcel wa wss vt cv wral wceq vx simpl simpr syl wb dfss3 a1i mpbid vm id eleq1d cbvralvw bitr4i jca gext ) ACDZBCDZEZABFZEZBAFZEZGHZBDZGAIZUMADZGBIZEABJULUOUQULKHZBDZKAIZUOULUIUTULUJUIUJUKLUHUIMNUIUTOULKABPQRUTUOOULUTSHZBDZSAIUOUSVBKSAURVAJZURVABVCTZUAUBUNVBGSAUMVAJZUMVABVETZUAUBUCQRULURADZKBIZUQULUKVHUJUKMUKVHOULKBAPQRVHUQOULVHVAADZSBIUQVGVIKSBVCURVAAVDUAUBUPVIGSBVEUMVAAVFUAUBUCQRUDGABUEN $.
$}
