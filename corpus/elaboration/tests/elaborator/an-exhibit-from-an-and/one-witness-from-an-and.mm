$( tests/elaborator/an-exhibit-from-an-and/one-witness-from-an-and, elaborated from tests/elaborator/an-exhibit-from-an-and.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  $d C x $.
  tests.elaborator.an-exhibit-from-an-and.one-witness-from-an-and $p |- ( ( ( A e. _V /\ B e. A ) /\ C e. ( A \ { B } ) ) -> E. x e. A -. x = B ) $=
    ( cvv wcel wa csn cdif wceq wn cv wrex wne simpr eldifsn sylib wb df-ne a1i anbi2d mpbid simpld simprd jca simpl syl id eqeq1d notbid rspcev ) BEFZCBFZGZDBCHZIZFZGZDBFZDCJZKZGZALZCJZKZABMURUSVAURVBUSURUSVAURUSVAURUSDCNZGZVBURUQVGUNUQOZDBCPZQZURVFVAUSVFVARZURDCSZTZUAZUBZUCZURUSVAVOUDZUEZUSVAUFUGURVBVAVRUSVAOUGUEVEVAADBVCDJZVDUTVSVCDCVSUHUIUJUKUG $.
$}
