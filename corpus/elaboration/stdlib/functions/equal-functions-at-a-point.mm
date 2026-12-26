$( stdlib/functions/equal-functions-at-a-point, elaborated from corpus/stdlib/functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  stdlib.functions.equal-functions-at-a-point $p |- ( ( ( ( ( ( ( A e. _V /\ B e. _V ) /\ C e. _V ) /\ D : A --> C ) /\ E : B --> C ) /\ D = E ) /\ F e. A ) -> ( F e. B /\ ( D ` F ) = ( E ` F ) ) ) $=
    ( cvv wcel wa wf wceq cfv cdm simpr simpl syl fdm eqcomd eleq2d mpbid dmeqd fveq1d jca ) AGHZBGHZIZCGHZIZACDJZIZBCEJZIZDEKZIZFAHZIZFBHZFDLFELKUPFEMZHZUQUPFDMZHZUSUPUOVAUNUONUPAUTFUPUTAUPUIUTAKUPUNUIUNUOOZUNULUIULUMOZULUJUIUJUKOUHUINPPPACDQPRSTUPUTURFUPDEUPUNUMVBULUMNZPZUASTUPURBFUPUKURBKUPUNUKVBUNULUKVCUJUKNPPBCEQPSTUPFDEVEUBUC $.
$}
