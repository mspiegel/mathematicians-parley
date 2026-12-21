$( tests/stdlib/functions/function-product-type, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/functions/function-product-type.mm $]

${
  tests.stdlib.functions.function-product-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) -> ( B oF x. C ) : ( A i^i A ) --> RR ) $=
    ( cr cpw wcel wf wa cin cmul cof co simpl id syl jca simpr stdlib.functions.function-product-type ) ADEZFZADBGZHZADCGZHZTTHZUAHZUCHAAIDBCJKLGUDUFUCUDUEUAUDTTUDUBTUBUCMZUBTTTUAMZTNZOZOZUKPUDUBUAUGTUAQOPUBUCQPAABCRO $.
$}
