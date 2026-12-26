$( tests/stdlib/trigonometry/cos-supplement, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.trigonometry.cos-supplement $p |- ( A e. RR -> ( cos ` ( ( ( ; ; 1 8 0 x. _pi ) / ; ; 1 8 0 ) - A ) ) = -u ( cos ` A ) ) $=
    ( cr wcel c1 c8 cdc cc0 cpi cmul co cdiv cmin ccos cfv cneg wceq id gcossupp syl ) ABCZTDEFZGFZHIJUBKJALJMNAMNOPTQARS $.
$}
