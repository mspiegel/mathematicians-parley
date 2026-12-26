$( tests/stdlib/matrices/a-real-matrix-entry-of-a-product, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  $d E k $.
  $d F k $.
  $d G k $.
  tests.stdlib.matrices.a-real-matrix-entry-of-a-product $p |- ( ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. NN ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ E e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... C ) ) ) ) /\ F e. ( 1 ... A ) ) /\ G e. ( 1 ... C ) ) -> ( F ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... C ) >. ) E ) G ) = sum_ k e. ( 1 ... B ) ( ( F D k ) x. ( k E G ) ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap cfn fzfi a1i cc wss gmrcmapss simpl simpr syl sseldd gmcmulent ) AIJZBIJZKZCIJZKZDLMANOZMBNOZPZQOZJZKZFLUOMCNOZPZQOZJZKZGUNJZKZHUTJZKZUTEGHUNUODFUNRJVHMASTUORJVHMBSTUTRJVHMCSTVHUQUAUPQOZDUQVIUBVHUPUCTVHVFURVFVGUDZVFVDURVDVEUDZVDUSURUSVCUDUMURUEUFUFUFUGVHVBUAVAQOZFVBVLUBVHVAUCTVHVFVCVJVFVDVCVKUSVCUEUFUFUGVHVFVEVJVDVEUEUFVFVGUEUH $.
$}
