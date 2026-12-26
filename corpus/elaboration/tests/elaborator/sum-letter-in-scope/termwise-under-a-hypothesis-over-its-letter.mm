$( tests/elaborator/sum-letter-in-scope/termwise-under-a-hypothesis-over-its-letter, elaborated from tests/elaborator/sum-letter-in-scope.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d c j k m $.
  $d A c j k m $.
  tests.elaborator.sum-letter-in-scope.termwise-under-a-hypothesis-over-its-letter $p |- ( ( A e. NN /\ 0 <_ sum_ k e. ( 1 ... A ) k ) -> sum_ k e. ( 1 ... A ) ( k + 0 ) = sum_ k e. ( 1 ... A ) k ) $=
    ( cn wcel cc0 c1 cfz co cv csu cle wbr wa vc caddc wceq vm wral cexp cmul cc simpr elfznn syl nncn exp1 eqcomd cn0 1nn0 a1i expcld mullid eqtrd eqtr4d addrid eqeq1d mpbird ralrimiva wb vj id oveq1d eqeq12d cbvralvw bitr4i mpbid r19.21bi sumeq2dv cbvsumv eqeq1i eqeq2i bitri ) ACDZEFAGHZBIZBJZKLZMZVNNIZEOHZNJZVNVSNJZPZVNVOEOHZBJZVPPZVRVNVTVSNVRVTVSPZNVNVRQIZEOHZWHPZQVNRZWGNVNRZVRWJQVNVRWHVNDZMZWJWHWHPWNWHFWHFSHZTHZWHWNWHWOWPWNWOWHWNWHUADZWOWHPZWNWHCDZWQWNWMWSVRWMUBZWHAUCZUDZWHUEZUDZWHUFZUDZUGZWNWPWOWNWOUADZWPWOPZWNWHFXDFUHDZWNUIUJZUKZWOULZUDZUGZUMZXPUNWNWIWHWHWNWQWJXDWHUOUDUPUQURWKWLUSVRWKUTIZEOHZXQPZUTVNRWLWJXSQUTVNWHXQPZWIXRWHXQXTWHXQEOXTVAZVBYAVCVDWGXSNUTVNVSXQPZVTXRVSXQYBVSXQEOYBVAZVBZYCVCVDVEUJVFVGVHWCWFUSVRWCVNXRUTJZVNXQUTJZPZWFWCYEWBPYGWAYEWBVNVTXRNUTYDVIVJWBYFYEVNVSXQNUTYCVIVKVLWFYEVPPYGWEYEVPVNWDXRBUTVOXQPZVOXQEOYHVAZVBVIVJVPYFYEVNVOXQBUTYIVIVKVLVEUJVF $.
$}
