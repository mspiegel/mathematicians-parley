$( proofs/setmm/set-order-laws/union-keeps-order, elaborated from proofs/setmm/set-order-laws.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/subset-of-union/subset-of-union.mm $]
$[ proofs/setmm/subset-of-union-right/subset-of-union-right.mm $]

${
  proofs.setmm.set-order-laws.union-keeps-order $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ A C_ B ) -> ( A u. C ) C_ ( B u. C ) ) $=
    ( cvv wcel wa wss cun simpr simpl syl jca proofs.setmm.subset-of-union.subset-of-union sstr proofs.setmm.subset-of-union-right.subset-of-union-right unss sylib ) ADEZBDEZFZCDEZFZABGZFZABCHZGZCUEGZFACHUEGUDUFUGUDUCBUEGZFUFUDUCUHUBUCIUDSUAFUHUDSUAUDUBSUBUCJZUBTSTUAJZRSIZKZKZUDUBUAUITUAIZKZLBCMKLABUENKUDUASFUGUDUASUOUMLCBOKLACUEPQ $.
$}
