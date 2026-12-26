$( tests/elaborator/factorials-by-arithmetic/the-factorial-of-zero, elaborated from tests/elaborator/factorials-by-arithmetic.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.factorials-by-arithmetic.the-factorial-of-zero $p |- ( ! ` 0 ) = 1 $=
    ( cc0 cfa cfv c1 wceq wtru eqid fveq2i fac0 eqtri eqtr4i a1i mptru ) ABCZDEZOFNDDNNDAABAGHIJDGKLM $.
$}
