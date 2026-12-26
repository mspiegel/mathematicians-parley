$( tests/notations/combined-functions/the-domains-of-a-difference-with-a-number, elaborated from tests/notations/combined-functions.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.notations.combined-functions.the-domains-of-a-difference-with-a-number $p |- ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) -> dom ( B oF - ( dom B X. { C } ) ) = dom ( ( dom B X. { C } ) oF - B ) ) $=
    ( cr cpw wcel wf wa cdm csn cxp cmin cof co cvv w3a wceq simpl id syl elex simpr 3jca gofcdm2 gofcdm1 eqcomd eqtrd ) ADEZFZADBGZHZCDFZHZBBIZCJZKZLMZNZIZUNUPBUQNZIZUMAOFZUJULPZUSUNQUMVBUJULUMUIVBUMUKUIUKULRZUKUIUIUIUJRZUISZTZTZAUHUAZTZUMUKUJVDUIUJUBZTZUKULUBZUCZACLBOUDTUMVAUNUMVCVAUNQVNACLBOUETUFUG $.
$}
