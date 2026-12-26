$( tests/elaborator/a-symbol-define-read-at-a-point/a-symbol-define-read-at-a-point-of-a-named-set, elaborated from tests/elaborator/a-symbol-define-read-at-a-point.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m p q x $.
  $d A j k m p q x $.
  $d B j k m p q x $.
  tests.elaborator.a-symbol-define-read-at-a-point.a-symbol-define-read-at-a-point-of-a-named-set $p |- ( ( ( A : RR --> RR /\ B e. RR ) /\ 0 < B ) -> ( ( m e. { x e. RR | 0 < x } |-> ( ( A ` m ) / 2 ) ) ` B ) = ( ( A ` B ) / 2 ) ) $=
    ( cr wf wcel wa cc0 clt wbr vj cv vk crab wceq wex cfv c2 cdiv co cmpt cvv reex a1i rabexg syl elisset eqid id fveq2d oveq1d vp simpl simpr jca wb breq2d elrab mpbird eleq2d bicomd mpbid vq cbvrabv eqeq2i bitri eleq2i bitr4i ovex fvmptd3 eqcomd eqeq1d ex exlimdv mpd ) EEBFZCEGZHZICJKZHZLMZINMZJKZNEOZPZLQZCDIAMZJKZAEOZDMZBRZSTUAZUBZRZCBRZSTUAZPZWAWEUCGZWGWAEUCGZWSWTWAUDUEWDNEUCUFUGLWEUCUHUGWAWFWRLWAWFWRWAWFHZWQWQPZWRXBXAWQUIUEXAWQWOWQXAWOWQXADCWMWQWJWNUCWNUIWKCPZWLWPSTXCWKCBXCUJUKULXACIUMMZJKZUMEOZGZCWJGZXACWBGZXGXACWEGZXIXAXJVRVTHZXAVRVTXAWAVRWAWFUNZWAVSVRVSVTUNVQVRUOUGUGXAWAVTXLVSVTUOUGUPXJXKUQXAWDVTNCEWCCPZWCCIJXMUJURUSUEUTXAXIXJXAWBWECWAWFUOZVAVBVCXAWBXFCXAWFWBXFPZXNWFXOUQXAWFWBIVDMZJKZVDEOZPXOWEXRWBWDXQNVDEWCXPPZWCXPIJXSUJURVEVFXRXFWBXQXEVDUMEXPXDPZXPXDIJXTUJURVEVFVGUEVCVAVCXGXHUQXAXGCXRGXHXFXRCXEXQUMVDEXDXPPZXDXPIJYAUJURVEVHWJXRCWIXQAVDEWHXPPZWHXPIJYBUJURVEVHVIUEVCWQUCGXAWPSTVJUEVKVLVMVCVNVOVP $.
$}
