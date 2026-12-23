$( tests/stdlib/geometry/ruler-placement, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d f k m u $.
  $d A f k m u $.
  $d B f k m u $.
  tests.stdlib.geometry.ruler-placement $p |- ( ( ( A e. CC /\ B e. CC ) /\ -. A = B ) -> E. f e. ( RR ^m { u e. CC | ( A = B \/ ( ( u - A ) / ( B - A ) ) e. RR ) } ) ( ( ( f : { u e. CC | ( A = B \/ ( ( u - A ) / ( B - A ) ) e. RR ) } -1-1-onto-> RR /\ ( f ` A ) = 0 ) /\ 0 < ( f ` B ) ) /\ A. m e. { u e. CC | ( A = B \/ ( ( u - A ) / ( B - A ) ) e. RR ) } A. k e. { u e. CC | ( A = B \/ ( ( u - A ) / ( B - A ) ) e. RR ) } ( abs ` ( m - k ) ) = ( abs ` ( ( f ` m ) - ( f ` k ) ) ) ) ) $=
    ( cc wcel wa wceq wn wne cv cmin co cdiv cr wo crab wf1o cfv cc0 clt wbr cabs wral cmap wrex simpr wb df-ne a1i mpbird wi simpl syl id grulerplace mpd ) BGHZCGHZIZBCJZKZIZBCLZVCAMZBNOZCBNOZPOZQHZRZAGSZQDMZTZBVNUAZUBJZIZUBCVNUAZUCUDZIZFMZEMZNOZUEUAZWBVNUAZWCVNUAZNOZUEUAZJZEVMUFZFVMUFZIZDQVMUGOZUHZVEVFVDVBVDUIVFVDUJVEBCUKULUMVEVAVFWOUNZVEVBVAVBVDUOZUTVAUIUPVEUTVAWPUNVEVBUTWQVBUTUTUTVAUOUTUQUPUPFEABCDURUPUSUS $.
$}
