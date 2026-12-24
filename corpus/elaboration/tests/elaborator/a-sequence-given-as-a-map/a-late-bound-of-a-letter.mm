$( tests/elaborator/a-sequence-given-as-a-map/a-late-bound-of-a-letter, elaborated from tests/elaborator/a-sequence-given-as-a-map.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/sequences/limit-at-most.mm $]

${
  $d i j k m n p q r $.
  $d A i j k m n p q r $.
  $d B i j k m n p q r $.
  tests.elaborator.a-sequence-given-as-a-map.a-late-bound-of-a-letter $p |- ( ( ( ( A : NN --> RR /\ B e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - B ) ) < k ) ) ) /\ A. i e. NN ( 1 <_ i -> ( A ` i ) <_ 1 ) ) -> B <_ 1 ) $=
    ( cn cr wf wcel wa cc0 cv clt wbr cle cfv cmin co cabs wi wral wrex c1 vq vp cdiv cmpt wceq wex cvv nnex a1i mptexg syl elisset vj simpl id simpr jca 1re 1nn wb vr breq2d fveq2d breq1d imbi12d cbvralvw bitr4i mpbid stdlib.sequences.limit-at-most ex exlimdv mpd ) GHAIZBHJZKZLDMZNOZEMZFMZPOZWCAQZBRSZTQZVTNOZUAZFGUBZEGUCZUAZDHUBZKZUDCMZPOZWOAQZUDPOZUAZCGUBZKZUEMZUFGUDUFMZUGSZUHZUIZUEUJZBUDPOZXAXEUKJZXGXAGUKJZXIXJXAULUMUFGXDUKUNUOUEXEUKUPUOXAXFXHUEXAXFXHXAXFKZWNUDHJZKZUDGJZKZUDUQMZPOZXPAQZUDPOZUAZUQGUBZKXHXKXOYAXKXMXNXKWNXLXKVSWMXKVQVRXKXAVQXAXFURZXAWNVQWNWTURZWNVSVQVSWMURZVSVQVQVQVRURVQUSUOUOUOUOXKXAVRYBXAWNVRYCWNVSVRYDVQVRUTUOUOUOVAXKXAWMYBXAWNWMYCVSWMUTUOUOVAXLXKVBUMVAXNXKVCUMVAXKWTYAXKXAWTYBWNWTUTUOWTYAVDXKWTUDVEMZPOZYEAQZUDPOZUAZVEGUBYAWSYICVEGWOYEUIZWPYFWRYHYJWOYEUDPYJUSZVFYJWQYGUDPYJWOYEAYKVGVHVIVJXTYIUQVEGXPYEUIZXQYFXSYHYLXPYEUDPYLUSZVFYLXRYGUDPYLXPYEAYMVGVHVIVJVKUMVLVAABUDUDUQDEFVMUOVNVOVP $.
$}
