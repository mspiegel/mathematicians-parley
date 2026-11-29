$( tests/elaborator/reading-equations/a-chain-pair-as-a-first-row, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-equations.a-chain-pair-as-a-first-row $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ ( A = B /\ B = C ) ) -> A <_ C ) $=
    ( cr wcel wa wceq simpl id syl simpr simpld simprd eqtrd eqled ) ADEZBDEZFZCDEZFZABGZBCGZFZFZACUDTPTUCHTRPRSHRPPPQHPIJJJUDABCUDUAUBTUCKZLUDUAUBUEMNO $.
$}
