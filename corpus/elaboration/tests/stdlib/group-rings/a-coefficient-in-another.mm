$( tests/stdlib/group-rings/a-coefficient-in-another, elaborated from tests/stdlib/group-rings.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.group-rings.a-coefficient-in-another $p |- ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) /\ -. B = C ) -> ( ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` C ) e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) /\ if ( ( ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` C ) ` B ) = ( 0g ` ( Z/nZ ` 2 ) ) , 0 , 1 ) = 0 ) ) $=
    ( cgrp wcel cbs cfv wa wceq wn c2 czn cuvc co cmnring c0g cc0 c1 cif simpl id syl simpr jca grel wne w3a wb df-ne a1i mpbird 3jca grcofother ) ADEZBAFGZEZHZCUOEZHZBCIZJZHZCKLGZUOMNZGZVCAONZFGZEZBVEGZVCPGZIZQRSZQIZVBUNURHVHVBUNURVBUSUNUSVATZUSUQUNUQURTZUQUNUNUNUPTZUNUAZUBZUBZUBZVBUSURVNUQURUCZUBZUDCAUEUBVBUNUPURHZBCUFZUGVMVBUNWCWDVTVBUPURVBUSUPVNUSUQUPVOUNUPUCUBUBWBUDVBWDVAUSVAUCWDVAUHVBBCUIUJUKULBCAUMUBUD $.
$}
