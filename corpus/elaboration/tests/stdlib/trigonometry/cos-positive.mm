$( tests/stdlib/trigonometry/cos-positive, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.trigonometry.cos-positive $p |- ( A e. ( -u ( _pi / 2 ) (,) ( _pi / 2 ) ) -> 0 < ( cos ` A ) ) $=
    ( cpi c2 cdiv co cneg cioo wcel cc0 ccos cfv clt wbr id cosq14gt0 syl ) ABCDEZFZQGEZHZTIAJKLMTNAOP $.
$}
