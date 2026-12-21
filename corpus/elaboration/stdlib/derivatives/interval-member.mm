$( stdlib/derivatives/interval-member, elaborated from corpus/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  stdlib.derivatives.interval-member $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ ( abs ` ( A - B ) ) < C ) -> A e. ( ( B - C ) (,) ( B + C ) ) ) $=
    ( cr wcel wa cmin co cabs cfv clt wbr caddc cioo w3a simpl id syl simpr wb 3jca absdiflt mpbid simpld simprd jca resubcld readdcld gelioo2 mpbird ) ADEZBDEZFZCDEZFZABGHZIJZCKLZFZABCGHZBCMHZNHEUKUTAKLZAVAKLZOUSUKVBVCUSUOUKUOURPZUOUMUKUMUNPZUMUKUKUKULPZUKQZRZRZRZUSVBVCFZVBUSVBVCUSVBVCUSURVKUOURSZUSUKULUNOZURVKTZUSUKULUNVJUSUOULVDUOUMULVEUKULSZRZRZUSUOUNVDUMUNSZRZUAZABCUBZRZUCZUDZUSVBVCWCUEZUFZVBVCPRUSVKVCWFVBVCSRUAUSUTVAAUSBCVQVSUGUSBCVQVSUHUIUJ $.
$}
