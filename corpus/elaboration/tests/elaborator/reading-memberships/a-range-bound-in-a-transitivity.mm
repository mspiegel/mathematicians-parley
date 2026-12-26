$( tests/elaborator/reading-memberships/a-range-bound-in-a-transitivity, elaborated from tests/elaborator/reading-memberships.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-memberships.a-range-bound-in-a-transitivity $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ( 1 ... A ) ) /\ A < B ) -> C < B ) $=
    ( cz wcel wa c1 cfz co clt wbr cn cr simpl simpr syl elfznn nnre id zre cle elfzle2 lelttrd ) ADEZBDEZFZCGAHIZEZFZABJKZFZCABUKCLEZCMEUKUHULUKUIUHUIUJNZUFUHOZPZCAQPCRPUKUDAMEUKUIUDUMUIUFUDUFUHNZUFUDUDUDUENUDSPPPATPUKUEBMEUKUIUEUMUIUFUEUPUDUEOPPBTPUKUHCAUAKUOCGAUBPUIUJOUC $.
$}
