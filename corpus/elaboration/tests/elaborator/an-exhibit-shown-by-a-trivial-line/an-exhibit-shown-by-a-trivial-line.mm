$( tests/elaborator/an-exhibit-shown-by-a-trivial-line/an-exhibit-shown-by-a-trivial-line, elaborated from tests/elaborator/an-exhibit-shown-by-a-trivial-line.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A n $.
  $d B n $.
  tests.elaborator.an-exhibit-shown-by-a-trivial-line.an-exhibit-shown-by-a-trivial-line $p |- ( ( A e. NN /\ B e. NN ) -> E. n e. NN ( A x. B ) = ( A x. n ) ) $=
    ( cn wcel wa cmul co wceq cv wrex simpr c1 cexp cc simpl id syl nncn exp1 eqcomd cn0 1nn0 a1i expcld mullid eqtrd oveq12d ax-1cn jca mul4 mulridi eqidd eqtr4d oveq2d eqeq2d rspcev ) ADEZBDEZFZUSABGHZVAIZFVAACJZGHZIZCDKUTUSVBURUSLZUTVAVAUTVAMAMNHZBMNHZGHZGHZVAUTVAMVGGHZMVHGHZGHZVJUTAVKBVLGUTAVGVKUTVGAUTAOEZVGAIZUTURVNUTURURURUSPZURQZRZASZRZATZRZUAZUTVKVGUTVGOEZVKVGIZUTAMVTMUBEZUTUCUDZUEZVGUFZRZUAZUGZUTBVHVLUTVHBUTBOEZVHBIZUTUSWMVFBSZRZBTZRZUAZUTVLVHUTVHOEZVLVHIZUTBMWPWGUEZVHUFZRZUAZUGZUHZUTVMMMGHZVIGHZVJUTMOEZWDFZXJWTFZFZVMXIIZUTXKXLUTXJWDXJUTUIUDZWHUJZUTXJWTXOXBUJZUJZMVGMVHUKZRZUTXHMVIVIGXHMIZUTMUIULZUDZUTVIUMZUHZUGZUGZYGUNUAUJVEVBCBDVCBIZVDVAVAYHVCBAGYHQUOUPUQR $.
$}
