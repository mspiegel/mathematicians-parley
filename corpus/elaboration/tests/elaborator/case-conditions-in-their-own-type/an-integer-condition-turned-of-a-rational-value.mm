$( tests/elaborator/case-conditions-in-their-own-type/an-integer-condition-turned-of-a-rational-value, elaborated from tests/elaborator/case-conditions-in-their-own-type.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j m $.
  $d A j m $.
  tests.elaborator.case-conditions-in-their-own-type.an-integer-condition-turned-of-a-rational-value $p |- ( ( A e. ZZ /\ 0 = A ) -> if ( A = 0 , ( 1 / 2 ) , ( 1 / 3 ) ) = ( 1 / 2 ) ) $=
    ( cz wcel cc0 wceq wa vj cv vm c1 c2 cdiv co c3 cif cmpt wex cvv zex a1i mptexg syl elisset cfv simpr fveq1d eqid id eqeq1d eqidd ifbieq12d simpl ovex jca ifexg fvmptd3 eqtrd eqcomd iftrue bitrd mpbid ex exlimdv mpd ) ABCZDAEZFZGHZIBIHZDEZJKLMZJNLMZOZPZEZGQZADEZVKVLOZVKEZVGVNRCZVPVGBRCZVTWAVGSTIBVMRUAUBGVNRUCUBVGVOVSGVGVOVSVGVOFZAVHUDZVKEZVSWBWCVRVKWBWCAVNUDZVRWBAVHVNVGVOUEZUFZWBIAVMVRBVNRVNUGZVIAEZVJVQVKVLVKVLWIVIADWIUHZUIZWIVKUJZWIVLUJZUKZWBVGVEVGVOULZVGVEVEVEVFULZVEUHZUBZUBZWBVKRCZVLRCZFZVRRCZWBWTXAWTWBJKLUMZTZXAWBJNLUMZTZUNZVQVKVLRRUOZUBZUPZUQWBVQVSWBDAWBVGVFWOVEVFUEUBURVQVKVLUSUBUQWBWDWEVKEVSWBWCWEVKWGUIWBWEVRVKXKUIUTVAVBVCVD $.
$}
