$( tests/elaborator/case-conditions-in-their-own-type/an-integer-condition-of-a-real-value, elaborated from tests/elaborator/case-conditions-in-their-own-type.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j m $.
  $d A j m $.
  tests.elaborator.case-conditions-in-their-own-type.an-integer-condition-of-a-real-value $p |- ( ( A e. ZZ /\ A = 0 ) -> if ( A = 0 , ( sqrt ` 2 ) , 1 ) = ( sqrt ` 2 ) ) $=
    ( cz wcel cc0 wceq wa vj cv vm c2 csqrt cfv c1 cif cmpt wex cvv zex a1i mptexg syl elisset simpr fveq1d eqid id eqeq1d eqidd ifbieq12d simpl fvex 1ex jca ifexg fvmptd3 eqtrd iftrue bitrd mpbid ex exlimdv mpd ) ABCZADEZFZGHZIBIHZDEZJKLZMNZOZEZGPZVDVIMNZVIEZVEVKQCZVMVEBQCZVPVQVERSIBVJQTUAGVKQUBUAVEVLVOGVEVLVOVEVLFZAVFLZVIEZVOVRVSVNVIVRVSAVKLZVNVRAVFVKVEVLUCZUDZVRIAVJVNBVKQVKUEZVGAEZVHVDVIMVIMWEVGADWEUFZUGZWEVIUHZWEMUHZUIZVRVEVCVEVLUJZVEVCVCVCVDUJZVCUFZUAZUAZVRVIQCZMQCZFZVNQCZVRWPWQWPVRJKUKZSZWQVRULSZUMZVDVIMQQUNZUAZUOZUPVRVDVOVRVEVDWKVCVDUCUAVDVIMUQUAUPVRVTWAVIEVOVRVSWAVIWCUGVRWAVNVIXFUGURUSUTVAVB $.
$}
