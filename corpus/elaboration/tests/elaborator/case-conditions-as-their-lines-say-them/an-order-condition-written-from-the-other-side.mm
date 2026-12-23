$( tests/elaborator/case-conditions-as-their-lines-say-them/an-order-condition-written-from-the-other-side, elaborated from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  tests.elaborator.case-conditions-as-their-lines-say-them.an-order-condition-written-from-the-other-side $p |- ( ( A e. RR /\ 0 < A ) -> if ( 0 < A , 1 , A ) = 1 ) $=
    ( cr wcel cc0 clt wbr wa vk cv vm c1 cif cmpt wceq wex cvv reex a1i mptexg syl elisset cfv simpr fveq1d eqid id breq2d eqidd ifbieq12d simpl 1ex elex jca ifexg fvmptd3 eqtrd iftrue eqeq1d bitrd mpbid ex exlimdv mpd ) ABCZDAEFZGZHIZJBDJIZEFZKVHLZMZNZHOZVEKALZKNZVFVKPCZVMVFBPCZVPVQVFQRJBVJPSTHVKPUATVFVLVOHVFVLVOVFVLGZAVGUBZKNZVOVRVSVNKVRVSAVKUBZVNVRAVGVKVFVLUCZUDZVRJAVJVNBVKPVKUEZVHANZVIVEKVHKAWEVHADEWEUFZUGZWEKUHZWFUIZVRVFVDVFVLUJZVFVDVDVDVEUJZVDUFZTZTZVRKPCZAPCZGVNPCZVRWOWPWOVRUKRZVRVFWPWJVFVDWPWMABULTTUMVEKAPPUNTUOUPVRVEVOVRVFVEWJVDVEUCTVEKAUQTUPVRVTWAKNVOVRVSWAKWCURVRWAVNKVRJAVJVNBVKPWDWIWNVRWOVDGWQVRWOVDWRWNUMVEKAPBUNTUOURUSUTVAVBVC $.
$}
