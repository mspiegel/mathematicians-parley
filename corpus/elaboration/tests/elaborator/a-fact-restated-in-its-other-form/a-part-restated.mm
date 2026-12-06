$( tests/elaborator/a-fact-restated-in-its-other-form/a-part-restated, elaborated from tests/elaborator/a-fact-restated-in-its-other-form.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-fact-restated-in-its-other-form.a-part-restated $p |- ( ( ( A e. _V /\ B e. _V ) /\ B e. ~P A ) -> B C_ A ) $=
    ( cvv wcel wa cpw wss simpr elpwi syl ) ACDZBCDZEZBAFZDZEOBAGMOHBAIJ $.
$}
