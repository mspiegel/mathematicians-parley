$( tests/elaborator/an-equal-function-has-the-domain/an-equal-function-has-the-domain-and-the-value, elaborated from tests/elaborator/an-equal-function-has-the-domain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  $d B k m x $.
  $d C k m x $.
  $d D k m x $.
  tests.elaborator.an-equal-function-has-the-domain.an-equal-function-has-the-domain-and-the-value $p |- ( ( ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) /\ C = D ) /\ A. x e. dom C 0 < ( C ` x ) ) -> A. x e. dom D 0 < ( D ` x ) ) $=
    ( cr cpw wcel wa wf wceq cc0 cv cfv clt wbr cdm wral simpr vm wb vk id fveq2d breq2d cbvralvw bitr4i a1i simpl syl dmeqd fveq1d raleqbidv bitrd mpbid ) BFGZHZCUPHZIZBFDJZIZCFEJZIZDEKZIZLAMZDNZOPZADQZRZIZVJLVFENZOPZAEQZRZVEVJSVKVJLTMZENZOPZTVNRZVOVKVJLVPDNZOPZTVIRZVSVJWBUAVKVJLUBMZDNZOPZUBVIRWBVHWEAUBVIVFWCKZVGWDLOWFVFWCDWFUCZUDUEUFWAWETUBVIVPWCKZVTWDLOWHVPWCDWHUCZUDUEUFUGUHVKWAVRTVIVNVKDEVKVEVDVEVJUIZVCVDSZUJZUKVKVTVQLOVKVPDEWLULUEUMUNVSVOUAVKVSLWCENZOPZUBVNRVOVRWNTUBVNWHVQWMLOWHVPWCEWIUDUEUFVMWNAUBVNWFVLWMLOWFVFWCEWGUDUEUFUGUHUNUO $.
$}
