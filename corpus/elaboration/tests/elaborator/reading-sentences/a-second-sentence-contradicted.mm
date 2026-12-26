$( tests/elaborator/reading-sentences/a-second-sentence-contradicted, elaborated from tests/elaborator/reading-sentences.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-sentences.a-second-sentence-contradicted $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( A = 1 /\ -. B = 2 ) ) -> ( B = 2 -> A = 0 ) ) $=
    ( cr wcel wa c1 wceq c2 wn cc0 simpr simpl syl pm2.21dd ex ) ACDZBCDZEZAFGZBHGZIZEZEZTAJGZUCTEZTUDUCTKUEUBUAUEUCUBUCTLRUBKMSUAKMNO $.
$}
