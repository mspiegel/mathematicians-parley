$( tests/stdlib/counting/one-to-one-counted, elaborated from tests/stdlib/counting.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d f g j k m $.
  $d A f g j k m $.
  $d B f g j k m $.
  tests.stdlib.counting.one-to-one-counted $p |- ( ( ( ( ( A e. _V /\ B e. _V ) /\ A e. Fin ) /\ B e. Fin ) /\ ( # ` A ) <_ ( # ` B ) ) -> ( # ` { g e. ( B ^m A ) | g : A -1-1-> B } ) = prod_ j e. ( 0 ... ( ( # ` A ) - 1 ) ) ( ( # ` B ) - j ) ) $=
    ( cvv wcel wa cfn chash cfv cle wbr vf cv wf1 cmap co crab cc0 c1 cmin cfz vk cprod wceq simpl simpr syl gf1cnt wb vm id f1eq1 cbvrabv fveq2i eqeq1i oveq2d cbvprodv eqeq2i bitri bitr4i a1i mpbid ) AEFZBEFZGZAHFZGZBHFZGZAIJZBIJZKLZGZABMNZOZMBAPQZRZIJZSVKTUAQZUBQZVLUCNZUAQZUCUDZUEZABCNZOZCVQRZIJZWAVLDNZUAQZDUDZUEZVNMUCABVNVJVGVJVMUFZVJVHVGVHVIUFVFVGUGUHUHVNVJVIWNVHVIUGUHVJVMUGUIWEWMUJVNWEABUKNZOZUKVQRZIJZWAVLWOUAQZUKUDZUEZWMWEWRWDUEXAVSWRWDVRWQIVPWPMUKVQVOWOUEZXBVPWPUJXBULABVOWOUMUHUNUOUPWDWTWRWAWCWSUCUKWBWOUEZWBWOVLUAXCULUQURUSUTWMWRWLUEXAWIWRWLWHWQIWGWPCUKVQWFWOUEZXDWGWPUJXDULABWFWOUMUHUNUOUPWLWTWRWAWKWSDUKWJWOUEZWJWOVLUAXEULUQURUSUTVAVBVC $.
$}
