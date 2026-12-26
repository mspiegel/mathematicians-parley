$( tests/stdlib/polynomials/a-real-product-of-linear-factors, elaborated from tests/stdlib/polynomials.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/polynomials/product-of-linear-factors.mm $]

${
  $d c k t x $.
  $d A c k t x $.
  $d B c k t x $.
  $d C c k t x $.
  tests.stdlib.polynomials.a-real-product-of-linear-factors $p |- ( ( ( A e. NN0 /\ B : ( 1 ... A ) --> RR ) /\ C : ( 1 ... A ) --> RR ) -> E. c e. ( RR ^m ( 0 ... A ) ) A. t e. RR prod_ x e. ( 1 ... A ) ( ( t x. ( B ` x ) ) - ( C ` x ) ) = sum_ k e. ( 0 ... A ) ( ( c ` k ) x. ( t ^ k ) ) ) $=
    ( cn0 wcel c1 cfz co cr wf wa cv cfv cmul cmin cprod cc0 cexp csu wceq wral cmap wrex simpl id syl simpr jca stdlib.polynomials.product-of-linear-factors ) CHIZJCKLZMDNZOZUOMENZOZUSUOBPZAPZDQRLVAEQSLATUACKLZFPZGPQUTVCUBLRLFUCUDBMUEGMVBUFLUGUSUQURUSUNUPUSUQUNUQURUHZUQUNUNUNUPUHUNUIUJUJUSUQUPVDUNUPUKUJULUQURUKULABCDEFGUMUJ $.
$}
