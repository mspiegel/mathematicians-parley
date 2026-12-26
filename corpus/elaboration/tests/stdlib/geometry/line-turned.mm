$( tests/stdlib/geometry/line-turned, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  tests.stdlib.geometry.line-turned $p |- ( ( ( A e. CC /\ B e. CC ) /\ -. A = B ) -> { u e. CC | ( A = B \/ ( ( u - A ) / ( B - A ) ) e. RR ) } = { u e. CC | ( B = A \/ ( ( u - B ) / ( A - B ) ) e. RR ) } ) $=
    ( cc wcel wa wceq wn cv cmin co cdiv cr wo crab simpl id syl simpr jca glineturn ) BDEZCDEZFZBCGZHZFZUDUEAIZBJKCBJKLKMENADOCBGUHCJKBCJKLKMENADOGUGUBUCUGUDUBUDUFPZUDUBUBUBUCPUBQRRUGUDUCUIUBUCSRTABCUAR $.
$}
