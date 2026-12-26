$( tests/stdlib/trigonometry/cos-nonneg, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.trigonometry.cos-nonneg $p |- ( A e. ( -u ( _pi / 2 ) [,] ( _pi / 2 ) ) -> 0 <_ ( cos ` A ) ) $=
    ( cpi c2 cdiv co cneg cicc wcel cc0 ccos cfv cle wbr id cosq14ge0 syl ) ABCDEZFZQGEZHZTIAJKLMTNAOP $.
$}
