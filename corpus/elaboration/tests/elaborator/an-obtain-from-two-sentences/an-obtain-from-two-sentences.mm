$( tests/elaborator/an-obtain-from-two-sentences/an-obtain-from-two-sentences, elaborated from tests/elaborator/an-obtain-from-two-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m x y $.
  $d A m x y $.
  $d B m x y $.
  tests.elaborator.an-obtain-from-two-sentences.an-obtain-from-two-sentences $p |- ( ( ( A e. _V /\ B e. A ) /\ E. x e. A x = B ) -> E. y e. A y = B ) $=
    ( cvv wcel wa cv wceq wrex vm simpl simpr syl jca wb id eqeq1d cbvrexvw a1i mpbid rspcev ex rexlimdva mpd ) CEFZDCFZGZAHZDIZACJZGZKHZDIZKCJZBHZDIZBCJZULUKUOULUGUKGUKULUGUKULUHUGUHUKLUFUGMNUHUKMOUGUKMNUKUOPULUJUNAKCUIUMIZUIUMDUSQRSTUAULUNURKCULUMCFZGZUNURVAUNGZUTUNGURVBUTUNVBVAUTVAUNLULUTMNVAUNMOUQUNBUMCUPUMIZUPUMDVCQRUBNUCUDUE $.
$}
