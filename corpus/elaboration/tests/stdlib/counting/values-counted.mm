$( tests/stdlib/counting/values-counted, elaborated from tests/stdlib/counting.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/counting/size-of-image.mm $]

${
  tests.stdlib.counting.values-counted $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C : A --> B ) /\ A e. Fin ) -> ( # ` ( C " A ) ) <_ ( # ` A ) ) $=
    ( cvv wcel wa wf cfn cima chash cfv cle wbr simpl id syl simpr jca stdlib.counting.size-of-image simprd ) ADEZBDEZFZABCGZFZAHEZFZCAIZHEZUHJKZAJKZLMZUGUGUIULFUGUEUFUGUCUDUGUAUBUGUEUAUEUFNZUEUCUAUCUDNZUCUAUAUAUBNUAOPPPUGUEUBUMUEUCUBUNUAUBQPPRUGUEUDUMUCUDQPRUEUFQRABCSPT $.
$}
