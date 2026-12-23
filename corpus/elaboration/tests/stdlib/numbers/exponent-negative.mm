$( tests/stdlib/numbers/exponent-negative, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.exponent-negative $p |- ( ( ( A e. RR /\ -. A = 0 ) /\ B e. ZZ ) -> ( A ^ -u B ) = ( 1 / ( A ^ B ) ) ) $=
    ( cr wcel cc0 wceq wn wa cz cexp co cneg c1 cdiv wne cc w3a simpl id syl recn simpr wb df-ne a1i mpbird 3jca expne0i mpbid expnegz jca simprd ) ACDZAEFZGZHZBIDZHZABJKZEFZGZABLZJKZMUSNKZFZURVAVEURUSEOZVAURAPDZAEOZUQQZVFURVGVHUQURUMVGURUPUMUPUQRZUPUMUMUMUORZUMSZTZTZAUAZTZURVHUOURUPUOVJUMUOUBZTZVHUOUCZURAEUDZUEZUFZUPUQUBZUGZABUHTVFVAUCURUSEUDUEUIURVIVEWDABUJTUKUL $.
$}
