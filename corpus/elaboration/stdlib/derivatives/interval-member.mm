$( stdlib/derivatives/interval-member, elaborated from corpus/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  stdlib.derivatives.interval-member $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ ( abs ` ( A - B ) ) < C ) -> A e. ( ( B - C ) (,) ( B + C ) ) ) $=
    ( cr wcel wa cmin co cabs cfv clt wbr caddc cioo w3a simpl id syl simpr wb 3jca absdiflt mpbid simpld simprd jca resubcld readdcld gelioo2 mpbird ) ADEZBDEZFZCDEZFZABGHZIJZCKLZFZABCGHZBCMHZNHEUKUTAKLZAVAKLZOUSUKVBVCUSUOUKUOURPZUOUMUKUMUNPZUMUKUKUKULPZUKQZRZRZRZUSVBVCFZVBUSVBVCUSVBVCUSURVKUOURSZUSUKULUNOZURVKTZUSUKULUNVJUSUOULVDUOUMULVEUKULSZRZRZUSUOUNVDUMUNSZRZUAZABCUBZRZUCZUDZUSVBVCWCUEZUFZVBVCPRUSVKVCWFVBVCSRUAUSUTVAAUSBCVQVSUGUSBCVQVSUHUIUJ $.
$}
