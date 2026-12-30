$( tests/elaborator/a-permutation-put-and-applied/a-value-put-the-other-way, elaborated from tests/elaborator/a-permutation-put-and-applied.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-permutation-put-and-applied.a-value-put-the-other-way $p |- ( ( ( ( ( A e. ( Base ` ( SymGrp ` ZZ ) ) /\ B : ZZ --> ZZ ) /\ B = A ) /\ C e. ZZ ) /\ ( B ` C ) = ( C + 1 ) ) -> ( A ` C ) = ( C + 1 ) ) $=
    ( cz csymg cfv cbs wcel wf wa wceq c1 caddc co simpr simpl syl fveq1d eqeq1d mpbid ) ADEFZGFZHZDDBIZJZBAKZJZCDHZJZCBFZCLMNZKZJZULCAFZUKKUIULOUMUJUNUKUMCBAUMUIUFUIULPUIUGUFUGUHPUEUFOQQRST $.
$}
