$( proofs/setmm/power-sets/power-sets-keep-order, elaborated from proofs/setmm/power-sets.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/power-sets/set-is-a-part-of-itself.mm $]

${
  proofs.setmm.power-sets.power-sets-keep-order $p |- ( ( A e. _V /\ B e. _V ) -> ( A C_ B <-> ~P A C_ ~P B ) ) $=
    ( cvv wcel wa wss cpw simpr sspw syl simpl id proofs.setmm.power-sets.set-is-a-part-of-itself jca ssel2 wb elpwg mpbid impbida ) ACDZBCDZEZABFZAGZBGZFZUBUCEUCUFUBUCHABIJUBUFEZAUEDZUCUGUFAUDDZEUHUGUFUIUBUFHUGTUIUGUBTUBUFKZUBTTTUAKZTLZJZJZAMJNUDUEAOJUGTUHUCPUNABCQJRS $.
$}
