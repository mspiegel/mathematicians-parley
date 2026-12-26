$( tests/elaborator/is-and-verb-phrases/a-larger-number-exceeds, elaborated from tests/elaborator/is-and-verb-phrases.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.is-and-verb-phrases.a-larger-number-exceeds $p |- ( ( ( A e. RR /\ B e. RR ) /\ B < A ) -> B < A ) $=
    ( cr wcel wa clt wbr simpr wb biid a1i mpbird ) ACDZBCDZEZBAFGZEZPPOPHPPIQPJKL $.
$}
