$( tests/notations/combined-functions/the-domains-of-a-difference-with-a-number, elaborated from tests/notations/combined-functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.notations.combined-functions.the-domains-of-a-difference-with-a-number $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) -> dom ( B oF - ( dom B X. { C } ) ) = dom ( ( dom B X. { C } ) oF - B ) ) $=
    ( cr cpw wcel wf wa cdm csn cxp cmin cof co cvv w3a wceq simpl id syl elex simpr 3jca gofcdm2 gofcdm1 eqcomd eqtrd ) ADEZFZADBGZHZCDFZHZBBIZCJZKZLMZNZIZUNUPBUQNZIZUMAOFZUJULPZUSUNQUMVBUJULUMUIVBUMUKUIUKULRZUKUIUIUIUJRZUISZTZTZAUHUAZTZUMUKUJVDUIUJUBZTZUKULUBZUCZACLBOUDTUMVAUNUMVCVAUNQVNACLBOUETUFUG $.
$}
