$( tests/elaborator/reading-block-letters/a-for-all-line-in-membership, elaborated from tests/elaborator/reading-block-letters.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d k m x y $.
  tests.elaborator.reading-block-letters.a-for-all-line-in-membership $p |- ( ( A. x e. RR 0 <_ ( ( x ^ 2 ) + 1 ) /\ A. x e. RR ( sqrt ` ( ( x ^ 2 ) + 1 ) ) e. RR ) -> A. y e. RR ( ( sqrt ` ( ( y ^ 2 ) + 1 ) ) + 1 ) e. RR ) $=
    ( cc0 cv c2 cexp co c1 caddc cle wbr cr wral csqrt cfv wcel wa vm simpl id syl wi simpr wceq oveq1d breq2d rspcv mpd jca fveq2d eleq1d 1re a1i readdcld simprd ralrimiva wb vk cbvralvw bitr4i mpbid ) CADZEFGZHIGZJKZALMZVDNOZLPZALMZQZRDZEFGZHIGZNOZHIGZLPZRLMZBDZEFGZHIGZNOZHIGZLPZBLMZVJVPRLVJVKLPZQZCVMJKZVPWFWGVPWFVFWGWFVFWGQVFWFVFWGWFVJVFVJWESZVJVFVFVFVISZVFTZUAZUAZWFVFWGWLWFWEVFWGUBZVJWEUCZVEWGAVKLVBVKUDZVDVMCJWOVCVLHIWOVBVKEFWOTZUEZUEZUFZUGZUAZUHUIVFWGSUAXAUHWFVNHWFVIVNLPZWFVIXBQVIWFVIXBWFVJVIWHVFVIUCZUAZWFVIXBXDWFWEVIXBUBZWNVHXBAVKLWOVGVNLWOVDVMNWRUJZUKZUGZUAZUHUIVIXBSUAXIUHHLPWFULUMUNUIUOUPVQWDUQVJVQURDZEFGZHIGZNOZHIGZLPZURLMWDVPXORURLVKXJUDZVOXNLXPVNXMHIXPVMXLNXPVLXKHIXPVKXJEFXPTUEUEUJUEUKUSWCXOBURLVRXJUDZWBXNLXQWAXMHIXQVTXLNXQVSXKHIXQVRXJEFXQTUEUEUJUEUKUSUTUMVA $.
$}
