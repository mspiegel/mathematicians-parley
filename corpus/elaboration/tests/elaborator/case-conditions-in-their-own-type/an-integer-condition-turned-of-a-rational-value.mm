$( tests/elaborator/case-conditions-in-their-own-type/an-integer-condition-turned-of-a-rational-value, elaborated from tests/elaborator/case-conditions-in-their-own-type.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j m $.
  $d A j m $.
  tests.elaborator.case-conditions-in-their-own-type.an-integer-condition-turned-of-a-rational-value $p |- ( ( A e. ZZ /\ 0 = A ) -> if ( A = 0 , ( 1 / 2 ) , ( 1 / 3 ) ) = ( 1 / 2 ) ) $=
    ( cz wcel cc0 wceq wa vj cv vm c1 c2 cdiv co c3 cif cmpt wex cvv zex a1i mptexg syl elisset cfv simpr fveq1d eqid id eqeq1d eqidd ifbieq12d simpl ovex jca ifexg fvmptd3 eqtrd eqcomd iftrue bitrd mpbid ex exlimdv mpd ) ABCZDAEZFZGHZIBIHZDEZJKLMZJNLMZOZPZEZGQZADEZVKVLOZVKEZVGVNRCZVPVGBRCZVTWAVGSTIBVMRUAUBGVNRUCUBVGVOVSGVGVOVSVGVOFZAVHUDZVKEZVSWBWCVRVKWBWCAVNUDZVRWBAVHVNVGVOUEZUFZWBIAVMVRBVNRVNUGZVIAEZVJVQVKVLVKVLWIVIADWIUHZUIZWIVKUJZWIVLUJZUKZWBVGVEVGVOULZVGVEVEVEVFULZVEUHZUBZUBZWBVKRCZVLRCZFZVRRCZWBWTXAWTWBJKLUMZTZXAWBJNLUMZTZUNZVQVKVLRRUOZUBZUPZUQWBVQVSWBDAWBVGVFWOVEVFUEUBURVQVKVLUSUBUQWBWDWEVKEVSWBWCWEVKWGUIWBWEVRVKXKUIUTVAVBVCVD $.
$}
