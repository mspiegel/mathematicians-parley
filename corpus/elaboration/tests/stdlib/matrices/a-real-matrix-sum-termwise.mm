$( tests/stdlib/matrices/a-real-matrix-sum-termwise, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d j k m $.
  $d A j k m $.
  $d B j k m $.
  $d C j k m $.
  $d D j k m $.
  $d E j k m $.
  tests.stdlib.matrices.a-real-matrix-sum-termwise $p |- ( ( ( ( ( ( A e. NN /\ B e. ZZ ) /\ C e. ZZ ) /\ D : ( B ... C ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ E : ( B ... C ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ A. k e. ( B ... C ) ( D ` k ) = ( E ` k ) ) -> ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( D ` k ) ) ) = ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( E ` k ) ) ) ) $=
    ( cn wcel cz wa cfz co cr c1 cxp cmap wf cv cfv wceq wral ccnfld cmat vm cmpt cgsu simpr wb id fveq2d eqeq12d cbvralvw a1i mpbid r19.21bi gmcsumeq vj cbvmptv oveq2i eqeq1i eqeq2i bitri bitr4i ) AGHZBIHZJZCIHZJZBCKLZMNAKLZVJOZPLZDQZJZVIVLFQZJZERZDSZVQFSZTZEVIUAZJZVJUBUCLZUDVIUDRZDSZUEZUFLZWCUDVIWDFSZUEZUFLZTZWCEVIVRUEZUFLZWCEVIVSUEZUFLZTZWBVIWEWHUDWCWBWEWHTZUDVIWBWAWQUDVIUAZVPWAUGWAWRUHWBVTWQEUDVIVQWDTZVRWEVSWHWSVQWDDWSUIZUJWSVQWDFWTUJUKULUMUNUOUPWKWPUHWBWKWCUQVIUQRZDSZUEZUFLZWCUQVIXAFSZUEZUFLZTZWPWKXDWJTXHWGXDWJWFXCWCUFUDUQVIWEXBWDXATZWDXADXIUIZUJURUSUTWJXGXDWIXFWCUFUDUQVIWHXEXIWDXAFXJUJURUSVAVBWPXDWOTXHWMXDWOWLXCWCUFEUQVIVRXBVQXATZVQXADXKUIZUJURUSUTWOXGXDWNXFWCUFEUQVIVSXEXKVQXAFXLUJURUSVAVBVCUMUN $.
$}
