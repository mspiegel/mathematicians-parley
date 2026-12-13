$( tests/stdlib/matrices/a-real-inverse-times-the-matrix, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-real-inverse-times-the-matrix $p |- ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ -. ( ( ( 1 ... A ) maDet RRfld ) ` B ) = 0 ) -> ( ( ( invr ` ( ( 1 ... A ) Mat RRfld ) ) ` B ) ( RRfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) = ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa crefld cmdat cfv cc0 wceq wn cfn fzfi a1i simpl simpr syl wne wb df-ne mpbird gminvl ) ACDZBEFAGHZUJIZJHZDZKZBUJLMHZNZOPZQZKZUJBUJRDUSFASTUSUNUMUNURUAUIUMUBUCUSUPOUDZURUNURUBUTURUEUSUPOUFTUGUH $.
$}
