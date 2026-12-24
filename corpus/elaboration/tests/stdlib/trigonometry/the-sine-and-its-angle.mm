$( tests/stdlib/trigonometry/the-sine-and-its-angle, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.trigonometry.the-sine-and-its-angle $p |- ( A e. ( 0 (,) ( _pi / 2 ) ) -> ( ( sin ` A ) < A /\ ( A x. ( cos ` A ) ) < ( sin ` A ) ) ) $=
    ( cc0 cpi c2 cdiv co cioo wcel csin cfv clt wbr ccos cmul wa id gsinbelow syl simpld simprd jca ) ABCDEFZGFZHZAIJZAKLZAAMJZNFZUEKLZUDUFUIUDUDUFUIOZUDPZAQZRZSUDUFUIUMTUA $.
$}
