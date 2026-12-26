$( tests/stdlib/logarithms/ln-product, elaborated from tests/stdlib/logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.logarithms.ln-product $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ 0 < A ) /\ 0 < B ) -> ( log ` ( A x. B ) ) = ( ( log ` A ) + ( log ` B ) ) ) $=
    ( cr wcel wa cc0 clt wbr crp cmul co clog cfv caddc wceq simpl id syl simpr jca wb elrp a1i mpbird relogmul ) ACDZBCDZEZFAGHZEZFBGHZEZAIDZBIDZEABJKLMALMBLMNKOULUMUNULUMUFUIEZULUFUIULUJUFUJUKPZUJUHUFUHUIPZUHUFUFUFUGPUFQRRRULUJUIUPUHUISRTUMUOUAULAUBUCUDULUNUGUKEZULUGUKULUJUGUPUJUHUGUQUFUGSRRUJUKSTUNURUAULBUBUCUDTABUER $.
$}
