$( tests/stdlib/matrices/a-real-matrix-sum-telescopes, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  $d C k m $.
  $d D k m $.
  tests.stdlib.matrices.a-real-matrix-sum-telescopes $p |- ( ( ( ( ( A e. NN /\ B e. ZZ ) /\ C e. ZZ ) /\ B <_ ( C + 1 ) ) /\ D : ( B ... ( C + 1 ) ) --> ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( ( 1 ... A ) Mat CCfld ) gsum ( k e. ( B ... C ) |-> ( ( D ` k ) oF - ( D ` ( k + 1 ) ) ) ) ) = ( ( D ` B ) oF - ( D ` ( C + 1 ) ) ) ) $=
    ( cn wcel cz wa c1 caddc co cle wbr cfz cr cxp cmap wf cv cfv vm cfn fzfi a1i wceq id fveq2d simpl simpr syl cuz w3a 1z zaddcld 3jca wb eluz2 mpbird cc wss gmrcmapss fssd ffvelcdmda gmcsumtel ) AFGZBHGZIZCHGZIZBCJKLZMNZIZBVKOLZPJAOLZVOQZRLZDSZIZETZDUAVTJKLZDUABDUAUBTZDUAEUBVKDUABVOCVOUCGVSJAUDUEWBVTUFZWBVTDWCUGUHWBWAUFZWBWADWDUGUHWBBUFZWBBDWEUGUHWBVKUFZWBVKDWFUGUHVSVMVIVMVRUIZVMVJVIVJVLUIZVHVIUJZUKZUKZVSVKBULUAZGZVGVKHGZVLUMZVSVGWNVLVSVMVGWGVMVJVGWHVJVHVGVHVIUIVFVGUJUKUKUKVSCJWKJHGVSUNUEUOVSVMVLWGVJVLUJUKUPWMWOUQVSBVKURUEUSVSVNUTVPRLZWBDVSVNVQWPDVMVRUJVQWPVAVSVPVBUEVCVDVE $.
$}
