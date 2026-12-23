$( tests/stdlib/trigonometry/arctan-values, elaborated from tests/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.trigonometry.arctan-values $p |- ( ( arctan ` 0 ) = 0 /\ ( arctan ` 1 ) = ( _pi / 4 ) ) $=
    ( cc0 catan cfv wceq c1 cpi c4 cdiv co wa wtru atan0 a1i atan1 jca mptru ) ABCZADZEBCZFGHIZDZJKRUARKLMUAKNMOP $.
$}
