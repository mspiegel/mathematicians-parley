$( tests/stdlib/matrices/a-real-matrix-sum-termwise, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d j k m $.
  $d A j k m $.
  $d B j k m $.
  $d C j k m $.
  $d D j k m $.
  $d E j k m $.
  tests.stdlib.matrices.a-real-matrix-sum-termwise $p |- ( ( ( ( ( ( A e. NN /\ B e. ZZ ) /\ C e. ZZ ) /\ D : ( B ... C ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ E : ( B ... C ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ A. k e. ( B ... C ) ( D ` k ) = ( E ` k ) ) -> ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( D ` k ) ) ) = ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( E ` k ) ) ) ) $=
    ( cn wcel cz wa cfz co cr c1 cxp cmap wf cv cfv wceq wral ccnfld cmat vm cmpt cgsu simpr wb vj id fveq2d eqeq12d cbvralvw bitr4i a1i mpbid r19.21bi gmcsumeq cbvmptv oveq2i eqeq1i eqeq2i bitri ) AGHZBIHZJZCIHZJZBCKLZMNAKLZVJOZPLZDQZJZVIVLFQZJZERZDSZVQFSZTZEVIUAZJZVJUBUCLZUDVIUDRZDSZUEZUFLZWCUDVIWDFSZUEZUFLZTZWCEVIVRUEZUFLZWCEVIVSUEZUFLZTZWBVIWEWHUDWCWBWEWHTZUDVIWBWAWQUDVIUAZVPWAUGWAWRUHWBWAUIRZDSZWSFSZTZUIVIUAWRVTXBEUIVIVQWSTZVRWTVSXAXCVQWSDXCUJZUKZXCVQWSFXDUKZULUMWQXBUDUIVIWDWSTZWEWTWHXAXGWDWSDXGUJZUKZXGWDWSFXHUKZULUMUNUOUPUQURWKWPUHWBWKWCUIVIWTUEZUFLZWCUIVIXAUEZUFLZTZWPWKXLWJTXOWGXLWJWFXKWCUFUDUIVIWEWTXIUSUTVAWJXNXLWIXMWCUFUDUIVIWHXAXJUSUTVBVCWPXLWOTXOWMXLWOWLXKWCUFEUIVIVRWTXEUSUTVAWOXNXLWNXMWCUFEUIVIVSXAXFUSUTVBVCUNUOUP $.
$}
