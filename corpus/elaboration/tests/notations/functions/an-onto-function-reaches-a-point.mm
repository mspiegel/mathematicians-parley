$( tests/notations/functions/an-onto-function-reaches-a-point, elaborated from tests/notations/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d x y $.
  $d A x y $.
  $d B x y $.
  $d C x y $.
  $d D x y $.
  tests.notations.functions.an-onto-function-reaches-a-point $p |- ( ( ( ( A e. _V /\ B e. _V ) /\ ( C : A --> B /\ C : A -onto-> B ) ) /\ D e. B ) -> E. x e. A D = ( C ` x ) ) $=
    ( cvv wcel wa wf wfo vy cv cfv wceq wrex wral simpl simpr syl wb dffo3 a1i mpbid simprd wi id eqeq1d rexbidva rspcv mpd ) BFGZCFGZHZBCDIZBCDJZHZHZECGZHZKLZALZDMZNZABOZKCPZEVBNZABOZUSUNVEUSUOUNVEHZUSUPUOUSUQUPUQURQUMUPRSUNUORSUOVHTUSAKBCDUAUBUCUDUSURVEVGUEUQURRVDVGKECUTENZVCVFABVIVABGZHZUTEVBVKVIVIVIVJQVIUFSUGUHUISUJ $.
$}
