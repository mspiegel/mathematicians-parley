$( tests/elaborator/a-chain-going-down/a-chain-going-down, elaborated from tests/elaborator/a-chain-going-down.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-chain-going-down.a-chain-going-down $p |- ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ B <_ A ) /\ C < B ) /\ C = 2 ) -> 2 < A ) $=
    ( cr wcel wa cle wbr clt c2 wceq cxr simpr eqcomd simpl syl eqbrtrd ltrelxr brel simpld simprd lerelxr xrltletrd ) ADEZBDEZFZCDEZFZBAGHZFZCBIHZFZCJKZFZJBAUNJLEZBLEZUNJBIHZUOUPFZUNJCBIUNCJULUMMZNZUNULUKULUMOZUJUKMZPZQZJBLLIRSZPZTUNUOUPVFUAUNUPALEZUNUIUPVGFUNULUIVAULUJUIUJUKOZUHUIMZPZPZBALLGUBSPUAVDVKUC $.
$}
