$( tests/elaborator/a-count-over-another-letter/at-most-two-positive, elaborated from tests/elaborator/a-count-over-another-letter.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m t x $.
  $d A m t x $.
  tests.elaborator.a-count-over-another-letter.at-most-two-positive $p |- ( ( A e. ~P ZZ /\ ( # ` { x e. A | 0 < x } ) <_ 2 ) -> ( { x e. A | 0 < x } C_ A /\ ( # ` { x e. A | 0 < x } ) <_ 2 ) ) $=
    ( cz cpw wcel cc0 cv clt wbr crab chash cfv c2 cle wa wss vt ssrab2 a1i wb vm wceq id breq2d cbvrabv sseq1i bitr4i mpbid simpr jca ) BCDZEZFAGZHIZABJZKLZMNIZOZUOBPZUQURFQGZHIZQBJZBPZUSVCURVAQBRSVCUSTURVCFUAGZHIZUABJZBPUSVBVFBVAVEQUABUTVDUBZUTVDFHVGUCUDUEUFUOVFBUNVEAUABUMVDUBZUMVDFHVHUCUDUEUFUGSUHULUQUIUJ $.
$}
