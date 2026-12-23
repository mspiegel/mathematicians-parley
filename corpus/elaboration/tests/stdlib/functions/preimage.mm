$( tests/stdlib/functions/preimage, elaborated from tests/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.functions.preimage $p |- ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ D : A --> B ) /\ E e. A ) /\ ( D ` E ) e. C ) -> E e. ( `' D " C ) ) $=
    ( cvv wcel wa wf cfv ccnv cima simpl simpr syl jca wb gelpreima mpbird ) AFGZBFGZHZCFGZHZABDIZHZEAGZHZEDJZCGZHZEDKZCLZGZUGUJHZUKUGUJUKUHUGUHUJMZUFUGNOUHUJNPUKUEUNUOQUKUHUEUPUHUFUEUFUGMUDUENOOABECDROS $.
$}
