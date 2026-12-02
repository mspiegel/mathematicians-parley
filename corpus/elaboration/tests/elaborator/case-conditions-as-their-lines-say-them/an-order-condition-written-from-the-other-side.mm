$( tests/elaborator/case-conditions-as-their-lines-say-them/an-order-condition-written-from-the-other-side, elaborated from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  tests.elaborator.case-conditions-as-their-lines-say-them.an-order-condition-written-from-the-other-side $p |- ( ( A e. RR /\ 0 < A ) -> if ( 0 < A , 1 , A ) = 1 ) $=
    ( cr wcel cc0 clt wbr wa vk cv vm c1 cif cmpt wceq wex cvv reex a1i mptexg syl elisset cfv simpr fveq1d eqid id breq2d eqidd ifbieq12d simpl 1ex elex jca ifexg fvmptd3 eqtrd iftrue eqeq1d bitrd mpbid ex exlimdv mpd ) ABCZDAEFZGZHIZJBDJIZEFZKVHLZMZNZHOZVEKALZKNZVFVKPCZVMVFBPCZVPVQVFQRJBVJPSTHVKPUATVFVLVOHVFVLVOVFVLGZAVGUBZKNZVOVRVSVNKVRVSAVKUBZVNVRAVGVKVFVLUCZUDZVRJAVJVNBVKPVKUEZVHANZVIVEKVHKAWEVHADEWEUFZUGZWEKUHZWFUIZVRVFVDVFVLUJZVFVDVDVDVEUJZVDUFZTZTZVRKPCZAPCZGVNPCZVRWOWPWOVRUKRZVRVFWPWJVFVDWPWMABULTTUMVEKAPPUNTUOUPVRVEVOVRVFVEWJVDVEUCTVEKAUQTUPVRVTWAKNVOVRVSWAKWCURVRWAVNKVRJAVJVNBVKPWDWIWNVRWOVDGWQVRWOVDWRWNUMVEKAPBUNTUOURUSUTVAVBVC $.
$}
