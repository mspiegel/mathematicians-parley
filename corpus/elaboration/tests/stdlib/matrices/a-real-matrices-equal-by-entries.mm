$( tests/stdlib/matrices/a-real-matrices-equal-by-entries, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d i j k p q r $.
  $d A i j k p q r $.
  $d B i j k p q r $.
  $d C i j k p q r $.
  $d D i j k p q r $.
  tests.stdlib.matrices.a-real-matrices-equal-by-entries $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ A. i e. ( 1 ... A ) A. j e. ( 1 ... B ) ( i C j ) = ( i D j ) ) -> C = D ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap cv wceq wral vk vp cc wss gmrcmapss a1i simpl simpr syl sseldd wb vr vq id oveq2d eqeq12d cbvralvw ralbii oveq1d ralbidva bitri bitr4i mpbid gmcmateq ) AGHZBGHZIZCJKALMZKBLMZNZOMZHZIZDVIHZIZEPZFPZCMZVNVODMZQZFVGRZEVFRZIZSTVGVFCDWAVIUAVHOMZCVIWBUBZWAVHUCZUDZWAVMVJVMVTUEZVMVKVJVKVLUEVEVJUFUGUGUHWAVIWBDWEWAVMVLWFVKVLUFUGUHWAVTSPZTPZCMZWGWHDMZQZTVGRZSVFRZVMVTUFVTWMUIWAVTUJPZUKPZCMZWNWODMZQZUKVGRZUJVFRZWMVTVNWOCMZVNWODMZQZUKVGRZEVFRWTVSXDEVFVRXCFUKVGVOWOQZVPXAVQXBXEVOWOVNCXEULZUMXEVOWOVNDXFUMUNUOUPXDWSEUJVFVNWNQZXCWRUKVGXGWOVGHZIZXAWPXBWQXIVNWNWOCXIXGXGXGXHUEZXGULZUGZUQXIVNWNWODXLUQUNURUOUSWMWGWOCMZWGWODMZQZUKVGRZSVFRWTWLXPSVFWKXOTUKVGWHWOQZWIXMWJXNXQWHWOWGCXQULZUMXQWHWOWGDXRUMUNUOUPXPWSSUJVFWGWNQZXOWRUKVGXSXHIZXMWPXNWQXTWGWNWOCXTXSXSXSXHUEZXSULZUGZUQXTWGWNWODYCUQUNURUOUSUTUDVAVB $.
$}
