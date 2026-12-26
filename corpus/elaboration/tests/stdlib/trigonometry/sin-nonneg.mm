$( tests/stdlib/trigonometry/sin-nonneg, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.trigonometry.sin-nonneg $p |- ( A e. ( 0 [,] _pi ) -> 0 <_ ( sin ` A ) ) $=
    ( cc0 cpi cicc co wcel csin cfv cle wbr id sinq12ge0 syl ) ABCDEZFZOBAGHIJOKALM $.
$}
