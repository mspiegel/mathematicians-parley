$( tests/elaborator/a-range-named-in-a-header/a-value-on-a-named-range, elaborated from tests/elaborator/a-range-named-in-a-header.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m $.
  $d A j k m $.
  $d B j k m $.
  tests.elaborator.a-range-named-in-a-header.a-value-on-a-named-range $p |- ( ( A e. NN /\ B e. ( 1 ... A ) ) -> ( ( 5 x. B ) - 7 ) = ( ( 5 x. B ) - 7 ) ) $=
    ( cn wcel c1 cfz co wa vm cv wceq wex c5 cmul c7 cmin cvv ovex a1i elisset syl vj vk cmpt vex mptexg cfv simpr fveq1d eqid id oveq2d oveq1d simpl eleq2d bicomd mpbid fvmptd3 eqtrd mpteq1d eqeq1d bitrd ex exlimdv mpd ) ACDZBEAFGZDZHZIJZVGKZILZMBNGZOPGZVNKZVIVGQDZVLVPVIEAFRSIVGQTUAVIVKVOIVIVKVOVIVKHZUBJZUCVJMUCJZNGZOPGZUDZKZUBLZVOVQWBQDZWDVQVJQDZWEWFVQIUESUCVJWAQUFUAUBWBQTUAVQWCVOUBVQWCVOVQWCHZBVRUGZVNKZVOWGWHBWBUGVNWGBVRWBVQWCUHZUIWGUCBWAVNVJWBQWBUJVSBKZVTVMOPWKVSBMNWKUKZULZUMZWGVHBVJDZWGVQVHVQWCUNZVQVIVHVIVKUNZVFVHUHZUAZUAZWGWOVHWGVJVGBWGVQVKWPVIVKUHZUAZUOUPUQVNQDZWGVMOPRZSZURUSWGWIBUCVGWAUDZUGZVNKVOWGWHXGVNWGBVRXFWGVRWBXFWJWGUCVJVGWAXBUTUSUIVAWGXGVNVNWGUCBWAVNVGXFQXFUJWNWTXEURVAVBUQVCVDVEVCVDVE $.
$}
