$( tests/elaborator/an-interval-member-is-cited/an-interval-without-a-point, elaborated from tests/elaborator/an-interval-member-is-cited.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.an-interval-member-is-cited.an-interval-without-a-point $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. ( ( A [,] B ) \ { C } ) ) -> 0 <_ ( D ^ 2 ) ) $=
    ( cr wcel wa cicc co csn cdif cc0 c2 cexp cle wbr simpl id syl simpr eldifi geliccre syl3anc sqge0 ) AEFZBEFZGZCEFZGZDABHIZCJZKZFZGZDEFZLDMNIOPUNUEUFDUJFZUOUNUIUEUIUMQZUIUGUEUGUHQZUGUEUEUEUFQUERSSSUNUIUFUQUIUGUFURUEUFTSSUNUMUPUIUMTDUJUKUASABDUBUCDUDS $.
$}
