$( tests/stdlib/functions/function-product-type, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/functions/function-product-type.mm $]

${
  tests.stdlib.functions.function-product-type $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C : A --> RR ) -> ( B oF x. C ) : ( A i^i A ) --> RR ) $=
    ( cr cpw wcel wf wa cin cmul cof co simpl id syl jca simpr stdlib.functions.function-product-type ) ADEZFZADBGZHZADCGZHZTTHZUAHZUCHAAIDBCJKLGUDUFUCUDUEUAUDTTUDUBTUBUCMZUBTTTUAMZTNZOZOZUKPUDUBUAUGTUAQOPUBUCQPAABCRO $.
$}
