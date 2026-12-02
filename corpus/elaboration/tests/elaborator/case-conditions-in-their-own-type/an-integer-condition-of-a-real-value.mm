$( tests/elaborator/case-conditions-in-their-own-type/an-integer-condition-of-a-real-value, elaborated from tests/elaborator/case-conditions-in-their-own-type.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j m $.
  $d A j m $.
  tests.elaborator.case-conditions-in-their-own-type.an-integer-condition-of-a-real-value $p |- ( ( A e. ZZ /\ A = 0 ) -> if ( A = 0 , ( sqrt ` 2 ) , 1 ) = ( sqrt ` 2 ) ) $=
    ( cz wcel cc0 wceq wa vj cv vm c2 csqrt cfv c1 cif cmpt wex cvv zex a1i mptexg syl elisset simpr fveq1d eqid id eqeq1d eqidd ifbieq12d simpl fvex 1ex jca ifexg fvmptd3 eqtrd iftrue bitrd mpbid ex exlimdv mpd ) ABCZADEZFZGHZIBIHZDEZJKLZMNZOZEZGPZVDVIMNZVIEZVEVKQCZVMVEBQCZVPVQVERSIBVJQTUAGVKQUBUAVEVLVOGVEVLVOVEVLFZAVFLZVIEZVOVRVSVNVIVRVSAVKLZVNVRAVFVKVEVLUCZUDZVRIAVJVNBVKQVKUEZVGAEZVHVDVIMVIMWEVGADWEUFZUGZWEVIUHZWEMUHZUIZVRVEVCVEVLUJZVEVCVCVCVDUJZVCUFZUAZUAZVRVIQCZMQCZFZVNQCZVRWPWQWPVRJKUKZSZWQVRULSZUMZVDVIMQQUNZUAZUOZUPVRVDVOVRVEVDWKVCVDUCUAVDVIMUQUAUPVRVTWAVIEVOVRVSWAVIWCUGVRWAVNVIXFUGURUSUTVAVB $.
$}
