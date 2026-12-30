$( tests/elaborator/group-membership/a-defined-sum, elaborated from tests/elaborator/group-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  tests.elaborator.group-membership.a-defined-sum $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) -> ( ( ( 1r ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` B ) ) e. ( Base ` ( ( Z/nZ ` 2 ) MndRing A ) ) /\ ( ( ( ( 1r ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` B ) ) ( .r ` ( ( Z/nZ ` 2 ) MndRing A ) ) C ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( ( ( 1r ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( +g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ( ( ( Z/nZ ` 2 ) unitVec ( Base ` A ) ) ` B ) ) ( .r ` ( ( Z/nZ ` 2 ) MndRing A ) ) C ) ) = ( 0g ` ( ( Z/nZ ` 2 ) MndRing A ) ) ) ) $=
    ( cgrp wcel cbs cfv wa c2 czn cmnring co vm cv cur cuvc cplusg wceq wex cmulr c0g cvv ovex a1i elisset syl id simpld rwone eqid grpidcld rwel eqeltrd simprd rwadd simpr eleq1d bicomd mpbid eqidd rwsum eqtrd oveq12d rwzero rwnone2 rwmul eqcomd rwright rwnone1 rwleft rwsum0 rwsame eqtr4d jca oveq1d eqeq1d anbi12d ex exlimdv mpd ) ADEZBAFGZEZHZCIJGZAKLZFGZEZHZMNZWFOGZBWEWBPLZGZWFQGZLZRZMSZWOWGEZWOCWFTGZLZWTWNLZWFUAGZRZHZWIWOUBEZWQXEWIWKWMWNUCUDMWOUBUEUFWIWPXDMWIWPXDWIWPHZWJWGEZWJCWSLZXHWNLZXBRZHXDXFXGXJXFWRXGXFWKAWMXFWAWCXFWDWHXFWIWPXFUGZUHZUHZUHZXFWKAUAGZWLGZWGXFAXNUIZXFXOAXNXFWBAXOWBUJZXOUJZXNUKZULZUMZXFBAXNXFWAWCXMUNZULZUOZXFXGWRXFWJWOWGWIWPUPZUQZURZUSZXFXIXBXBXFXIXBXBXFXIXHXBWNLZYJWNLXBXFXHYJXHYJWNXFXHWJXBWNLZCXBWNLZWSLZYJXFWJYKCYLWSXFWJWJYKXFWJUTZXFAWJXNYIVAZVBZXFCCYLXFCUTZXFACXNXFWDWHXLUNZVAZVBZVCZXFWJYJXBYLAXBYJXNYIXFAXNVDZXFCAXBXNYRUUBUOZXFCXHXBWJAXBYJXNYRUUBYIXFXHUTZXFAWJXNYIVEZXFYJYJXBWNLZXFAYJXNXFXHAXBXNXFWJACXNYIYRVFZUUBUOZVAZVGZVHZXFAYLXNUUCVIZUUJVJZVBZUUNVCXFXHXBXBAXBXNUUGUUBUUBXFAXBXNUUBVKVLVBXFXBUTZVBUUOVMVNXFXGWRXJXCYGXFXIXAXBXFXHWTXHWTWNXFWJWOCWSYFVOZUUPVCVPVQUSVRVSVT $.
$}
