$( tests/stdlib/polynomials/a-polynomial-less-its-value-at-a-point, elaborated from tests/stdlib/polynomials.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/polynomials/difference-of-polynomial-values.mm $]

${
  $d j l $.
  $d A j l $.
  $d B j l $.
  $d C j l $.
  tests.stdlib.polynomials.a-polynomial-less-its-value-at-a-point $p |- ( ( ( A : NN0 --> RR /\ B e. RR ) /\ C e. RR ) -> ( sum_ j e. ( 0 ... ( 2 + 1 ) ) ( ( A ` j ) x. ( B ^ ( ( 2 + 1 ) - j ) ) ) - sum_ j e. ( 0 ... ( 2 + 1 ) ) ( ( A ` j ) x. ( C ^ ( ( 2 + 1 ) - j ) ) ) ) = ( ( B - C ) x. sum_ j e. ( 0 ... 2 ) ( sum_ l e. ( 0 ... j ) ( ( A ` l ) x. ( C ^ ( j - l ) ) ) x. ( B ^ ( 2 - j ) ) ) ) ) $=
    ( cn0 cr wf wcel wa c2 cc0 c1 caddc co cfz cv cfv cmin cexp cmul csu wceq simpl id syl simpr jca 2nn0 a1i stdlib.polynomials.difference-of-polynomial-values ) FGAHZBGIZJZCGIZJZUPKFIZJLKMNOZPOZDQZARZBURUTSOZTOUAODUBUSVACVBTOUAODUBSOBCSOLKPOLUTPOEQZARCUTVCSOTOUAOEUBBKUTSOTOUAODUBUAOUCUPUPUQUPUNUOUPULUMUPUNULUNUOUDZUNULULULUMUDULUEUFUFUPUNUMVDULUMUGUFUHUNUOUGUHUQUPUIUJUHABCKDEUKUF $.
$}
