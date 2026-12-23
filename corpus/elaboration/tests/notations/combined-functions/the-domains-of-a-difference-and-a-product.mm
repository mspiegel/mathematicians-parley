$( tests/notations/combined-functions/the-domains-of-a-difference-and-a-product, elaborated from tests/notations/combined-functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.notations.combined-functions.the-domains-of-a-difference-and-a-product $p |- ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) -> dom ( C oF - D ) = dom ( C oF x. D ) ) $=
    ( cr cpw wcel wa wf cmin cof co cdm cin cmul cvv wceq simpl id syl elex simpr jca gofdm eqcomd eqtrd ) AEFZGZBUGGZHZAECIZHZBEDIZHZCDJKZLZMZCMZDMZNZCDOKZLZMZUNAPGZBPGZHZUKUMHZHZUQUTQUNVFVGUNVDVEUNUHVDUNULUHULUMRZULUJUHUJUKRZUJUHUHUHUIRZUHSZTZTZTZAUGUAZTZUNUIVEUNULUIVIULUJUIVJUHUIUBZTZTZBUGUAZTZUCZUNUKUMUNULUKVIUJUKUBZTZULUMUBZUCZUCZABJCDPPUDTUNVCUTUNVHVCUTQWHABOCDPPUDTUEUF $.
$}
