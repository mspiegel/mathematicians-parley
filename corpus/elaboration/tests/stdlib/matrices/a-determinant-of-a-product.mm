$( tests/stdlib/matrices/a-determinant-of-a-product, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-determinant-of-a-product $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) maDet CCfld ) ` ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) C ) ) = ( ( ( ( 1 ... A ) maDet CCfld ) ` B ) x. ( ( ( 1 ... A ) maDet CCfld ) ` C ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa cc ccnfld cotp cmmul cmdat cfv cmul wceq wss gmrcmapss a1i simpr sseldd wi simpl syl id gcdetmul mpd ) ADEZBFGAHIZUMJZKIZEZLZCUOEZLZCMUNKIZEZBCNUMUMUMOZPIZIZUMNQIZRZBVERZCVERZSIZTZUSUOUTCUOUTUAZUSUNUBZUCZUQURUDUEUSBUTEZVAVJUFZUSUOUTBVMUSUQUPUQURUGZULUPUDUHUEUSULVNVOUFUSUQULVPUQULULULUPUGULUIUHUHBCAUJUHUKUK $.
$}
