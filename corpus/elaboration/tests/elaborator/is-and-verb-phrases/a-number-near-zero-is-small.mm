$( tests/elaborator/is-and-verb-phrases/a-number-near-zero-is-small, elaborated from tests/elaborator/is-and-verb-phrases.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.is-and-verb-phrases.a-number-near-zero-is-small $p |- ( ( A e. RR /\ ( -u 1 < A /\ A < 1 ) ) -> ( -u 1 < A /\ A < 1 ) ) $=
    ( cr wcel c1 cneg clt wbr wa simpr simpl syl jca wb biid a1i mpbird ) ABCZDEZAFGZADFGZHZHZUAUAUBSTUBUASQUAIZSTJKUBUATUCSTIKLUAUAMUBUANOP $.
$}
