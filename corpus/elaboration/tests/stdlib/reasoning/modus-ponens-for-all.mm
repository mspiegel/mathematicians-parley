$( tests/stdlib/reasoning/modus-ponens-for-all, elaborated from tests/stdlib/reasoning.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.stdlib.reasoning.modus-ponens-for-all $p |- ( ( ( A e. NN /\ ( A <_ 3 -> A. x e. RR ( -. x = 0 -> 0 < ( x ^ 2 ) ) ) ) /\ A <_ 3 ) -> A. x e. RR ( -. x = 0 -> 0 < ( x ^ 2 ) ) ) $=
    ( cn wcel c3 cle wbr cv cc0 wceq wn c2 cexp co clt wi cr wral wa simpr simpl syl mpd ) BCDZBEFGZAHZIJZKZIUFLMNZOGZPZAQRZPZSZUESZUEULUNUETUOUNUMUNUEUAUDUMTUBUC $.
$}
