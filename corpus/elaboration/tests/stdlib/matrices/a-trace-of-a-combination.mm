$( tests/stdlib/matrices/a-trace-of-a-combination, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/matrices/trace-of-a-combination-complex.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  $d D u $.
  tests.stdlib.matrices.a-trace-of-a-combination $p |- ( ( ( ( A e. NN /\ B e. CC ) /\ C e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ D e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> sum_ u e. ( 1 ... A ) ( u ( ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { B } ) oF x. C ) oF + D ) u ) = ( ( B x. sum_ u e. ( 1 ... A ) ( u C u ) ) + sum_ u e. ( 1 ... A ) ( u D u ) ) ) $=
    ( cn wcel cc wa c1 cfz co cxp cmap cv csn cmul cof caddc csu wceq simpl id syl simpr jca simpld simprd stdlib.matrices.trace-of-a-combination-complex ) BFGZCHGZIZDHJBKLZUMMZNLZGZIZEUOGZIZUSUMAOZUTUNCPMDQRLESRLLATCUMUTUTDLATQLUMUTUTELATSLUAUSUQURUSULUPUSUJUKUSUQUJUQURUBZUQULUJULUPUBZULUJUJUJUKUBUJUCUDUDUDUSUQUKVAUQULUKVBUJUKUEUDUDUFUSULUPUSUQURUSUCZUGUHUFUSUQURVCUHUFABCDEUIUD $.
$}
