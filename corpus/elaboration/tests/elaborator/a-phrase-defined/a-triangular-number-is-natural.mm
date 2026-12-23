$( tests/elaborator/a-phrase-defined/a-triangular-number-is-natural, elaborated from tests/elaborator/a-phrase-defined.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m $.
  $d A j k m $.
  tests.elaborator.a-phrase-defined.a-triangular-number-is-natural $p |- ( ( A e. RR /\ ( A e. NN /\ E. k e. NN A = ( ( k x. ( k + 1 ) ) / 2 ) ) ) -> A e. NN ) $=
    ( cr wcel cn cv c1 caddc co cmul c2 cdiv wceq wrex wa vm simpr wb biid a1i mpbid simpld simprd vj id oveq1d oveq12d eqeq2d cbvrexvw bitr4i jca ) ACDZAEDZABFZUNGHIZJIZKLIZMZBENZOZOZUMAPFZVBGHIZJIZKLIZMZPENZVAUMVGVAUMUSVAUTUTULUTQZUTUTRZVAUTSZTZUAZUBVAUSVGVAUMUSVLUCUSVGRVAUSAUDFZVMGHIZJIZKLIZMZUDENVGURVQBUDEUNVMMZUQVPAVRUPVOKLVRUNVMUOVNJVRUEZVRUNVMGHVSUFUGUFUHUIVFVQPUDEVBVMMZVEVPAVTVDVOKLVTVBVMVCVNJVTUEZVTVBVMGHWAUFUGUFUHUIUJTUAUKUB $.
$}
