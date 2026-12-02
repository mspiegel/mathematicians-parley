$( tests/elaborator/case-conditions-as-their-lines-say-them/a-condition-denied-turned, elaborated from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  tests.elaborator.case-conditions-as-their-lines-say-them.a-condition-denied-turned $p |- ( ( A e. RR /\ -. 0 = A ) -> if ( A = 0 , 1 , A ) = A ) $=
    ( cr wcel cc0 wceq wn wa vk cv vm c1 cif cmpt wex cvv reex a1i mptexg syl elisset cfv simpr fveq1d eqid id eqeq1d eqidd ifbieq12d simpl 1ex elex jca ifexg fvmptd3 eqtrd neqcomd iffalse bitrd mpbid ex exlimdv mpd ) ABCZDAEZFZGZHIZJBJIZDEZKVHLZMZEZHNZADEZKALZAEZVFVKOCZVMVFBOCZVQVRVFPQJBVJORSHVKOTSVFVLVPHVFVLVPVFVLGZAVGUAZAEZVPVSVTVOAVSVTAVKUAZVOVSAVGVKVFVLUBZUCZVSJAVJVOBVKOVKUDZVHAEZVIVNKVHKAWFVHADWFUEZUFZWFKUGZWGUHZVSVFVCVFVLUIZVFVCVCVCVEUIZVCUEZSZSZVSKOCZAOCZGVOOCZVSWPWQWPVSUJQZVSVFWQWKVFVCWQWNABUKSSULVNKAOOUMSUNUOVSVNFVPVSDAVSVFVEWKVCVEUBSUPVNKAUQSUOVSWAWBAEVPVSVTWBAWDUFVSWBVOAVSJAVJVOBVKOWEWJWOVSWPVCGWRVSWPVCWSWOULVNKAOBUMSUNUFURUSUTVAVB $.
$}
