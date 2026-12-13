$( tests/stdlib/polynomials/a-real-product-of-linear-factors, elaborated from tests/stdlib/polynomials.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/polynomials/product-of-linear-factors.mm $]

${
  $d c k t x $.
  $d A c k t x $.
  $d B c k t x $.
  $d C c k t x $.
  tests.stdlib.polynomials.a-real-product-of-linear-factors $p |- ( ( ( A e. NN0 /\ B : ( 1 ... A ) --> RR ) /\ C : ( 1 ... A ) --> RR ) -> E. c e. ( RR ^m ( 0 ... A ) ) A. t e. RR prod_ x e. ( 1 ... A ) ( ( t x. ( B ` x ) ) - ( C ` x ) ) = sum_ k e. ( 0 ... A ) ( ( c ` k ) x. ( t ^ k ) ) ) $=
    ( cn0 wcel c1 cfz co cr wf wa cv cfv cmul cmin cprod cc0 cexp csu wceq wral cmap wrex simpl id syl simpr jca stdlib.polynomials.product-of-linear-factors ) CHIZJCKLZMDNZOZUOMENZOZUSUOBPZAPZDQRLVAEQSLATUACKLZFPZGPQUTVCUBLRLFUCUDBMUEGMVBUFLUGUSUQURUSUNUPUSUQUNUQURUHZUQUNUNUNUPUHUNUIUJUJUSUQUPVDUNUPUKUJULUQURUKULABCDEFGUMUJ $.
$}
