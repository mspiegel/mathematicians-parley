$( tests/stdlib/matrices/a-trace-of-a-combination, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/matrices/trace-of-a-combination.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  $d D u $.
  tests.stdlib.matrices.a-trace-of-a-combination $p |- ( ( ( ( A e. NN /\ B e. CC ) /\ C e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ D e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> sum_ u e. ( 1 ... A ) ( u ( ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { B } ) oF x. C ) oF + D ) u ) = ( ( B x. sum_ u e. ( 1 ... A ) ( u C u ) ) + sum_ u e. ( 1 ... A ) ( u D u ) ) ) $=
    ( cn wcel cc wa c1 cfz co cxp cmap cv csn cmul cof caddc csu wceq simpl id syl simpr jca simpld simprd stdlib.matrices.trace-of-a-combination ) BFGZCHGZIZDHJBKLZUMMZNLZGZIZEUOGZIZUSUMAOZUTUNCPMDQRLESRLLATCUMUTUTDLATQLUMUTUTELATSLUAUSUQURUSULUPUSUJUKUSUQUJUQURUBZUQULUJULUPUBZULUJUJUJUKUBUJUCUDUDUDUSUQUKVAUQULUKVBUJUKUEUDUDUFUSULUPUSUQURUSUCZUGUHUFUSUQURVCUHUFABCDEUIUD $.
$}
