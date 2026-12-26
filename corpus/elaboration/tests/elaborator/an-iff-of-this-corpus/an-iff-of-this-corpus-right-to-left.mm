$( tests/elaborator/an-iff-of-this-corpus/an-iff-of-this-corpus-right-to-left, elaborated from tests/elaborator/an-iff-of-this-corpus.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ tests/elaborator/an-iff-of-this-corpus/zero-divides-restated.mm $]

${
  tests.elaborator.an-iff-of-this-corpus.an-iff-of-this-corpus-right-to-left $p |- ( ( A e. ZZ /\ A = 0 ) -> 0 || A ) $=
    ( cz wcel cc0 wceq wa cdvds wbr simpr wb simpl id syl tests.elaborator.an-iff-of-this-corpus.zero-divides-restated mpbird ) ABCZADEZFZDAGHZQPQIRPSQJRPPPQKPLMANMO $.
$}
