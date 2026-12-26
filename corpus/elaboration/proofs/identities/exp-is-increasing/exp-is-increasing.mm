$( proofs/identities/exp-is-increasing/exp-is-increasing, elaborated from proofs/identities/exp-is-increasing.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.identities.exp-is-increasing.exp-is-increasing $p |- ( ( ( A e. RR /\ B e. RR ) /\ A < B ) -> ( exp ` A ) < ( exp ` B ) ) $=
    ( cr wcel wa clt wbr ce cfv clog cc0 simpl simpr syl efgt0 id wceq relogef eqbrtrd eqcomd breqtrd jca simprd crp wb reefcld elrp a1i mpbird logltb ) ACDZBCDZEZABFGZEZAHIZBHIZFGZUPJIZUQJIZFGZUOKUQFGZVAUOVBVAUOULVBUOUMULUMUNLZUKULMZNZBOZNZUOKUPFGZVAUOVHVAUOUKVHUOUMUKVCUMUKUKUKULLZUKPZNZNZAOZNZUOUSBUTFUOUSABFUOUKUSAQVLARNUMUNMSUOUTBUOULUTBQVEBRNTUAUBUCUBUCUOUPUDDZUQUDDZEURVAUEUOVOVPUOVOUPCDZVHEZUOVQVHUOAVLUFVNUBVOVRUEUOUPUGUHUIUOVPUQCDZVBEZUOVSVBUOBVEUFVGUBVPVTUEUOUQUGUHUIUBUPUQUJNUI $.
$}
