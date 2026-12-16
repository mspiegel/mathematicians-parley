$( tests/elaborator/a-sum-over-a-compound-of-a-defined-function/a-sum-of-squares-of-a-recursion, elaborated from tests/elaborator/a-sum-over-a-compound-of-a-defined-function.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j k l m o p s $.
  tests.elaborator.a-sum-over-a-compound-of-a-defined-function.a-sum-of-squares-of-a-recursion $p |- ( A. k e. NN0 ( ( ( s e. NN0 |-> ( frecs ( < , NN0 , ( m e. _V , p e. _V |-> if ( m = 0 , 1 , ( ( p ` ( m - 1 ) ) + 1 ) ) ) ) ` s ) ) ` k ) ^ 2 ) e. RR -> sum_ j e. ( 1 ... 1 ) ( ( ( s e. NN0 |-> ( frecs ( < , NN0 , ( m e. _V , p e. _V |-> if ( m = 0 , 1 , ( ( p ` ( m - 1 ) ) + 1 ) ) ) ) ` s ) ) ` j ) ^ 2 ) = ( ( ( s e. NN0 |-> ( frecs ( < , NN0 , ( m e. _V , p e. _V |-> if ( m = 0 , 1 , ( ( p ` ( m - 1 ) ) + 1 ) ) ) ) ` s ) ) ` 1 ) ^ 2 ) ) $=
    ( cv cn0 clt cvv cc0 wceq c1 cmin co cfv caddc cif cmpo cfrecs cmpt c2 cexp cr wcel wral vo wex cfz csu nn0ex a1i mptexg syl elisset wa cz cc 1z simpl id vl wb fveq2d oveq1d eleq1d cbvralvw simpr fveq1d ralbidva bitrd bicomd mpbid wi 1nn0 rspcv mpd recn jca fsum1 cbvsumv eqeq1i bitri sumeq2dv eqeq12d ex exlimdv ) BFZDGDFZGHCEIICFZJKZLWILMNZEFZOZLPNZQZRZSZOZTZOZUAUBNZUCUDZBGUEZUFFZWSKZUFUGZLLUHNZAFZWSOZUAUBNZAUIZLWSOZUAUBNZKZXCWSIUDZXFXCGIUDZXOXPXCUJUKDGWRIULUMUFWSIUNUMXCXEXNUFXCXEXNXCXEUOZXGXHXDOZUAUBNZAUIZLXDOZUAUBNZKZXNXQXGWGXDOZUAUBNZBUIZYBKZYCXQLUPUDZYBUQUDZUOYGXQYHYIYHXQURUKXQYBUCUDZYIXQYEUCUDZBGUEZYJXQXCYLXQXCXCXCXEUSXCUTUMXQYLXCXQYLVAFZWSOZUAUBNZUCUDZVAGUEZXCXQYLYMXDOZUAUBNZUCUDZVAGUEZYQYLUUAVBXQYKYTBVAGWGYMKZYEYSUCUUBYDYRUAUBUUBWGYMXDUUBUTZVCZVDZVEVFUKXQYTYPVAGXQYMGUDZUOZYSYOUCUUGYRYNUAUBUUGYMXDWSUUGXQXEXQUUFUSXCXEVGZUMVHVDVEVIVJYQXCVBXQYPXBVABGYMWGKZYOXAUCUUIYNWTUAUBUUIYMWGWSUUIUTVCVDVEVFUKVJVKVLXQLGUDZYLYJVMUUJXQVNUKYKYJBLGWGLKZYEYBUCUUKYDYAUAUBUUKWGLXDUUKUTZVCZVDZVEVOUMVPYBVQUMVRYEYBBLUUNVSUMYGYCVBXQYGXGYSVAUIZYBKYCYFUUOYBXGYEYSBVAUUEVTWAUUOXTYBXGYSXSVAAYMXHKZYRXRUAUBUUPYMXHXDUUPUTVCVDVTWAWBUKVLXQXTXKYBXMXQXGXSXJAXQXHXGUDZUOZXRXIUAUBUURXHXDWSUURXQXEXQUUQUSUUHUMVHVDWCXQYAXLUAUBXQLXDWSUUHVHVDWDVLWEWFVP $.
$}
