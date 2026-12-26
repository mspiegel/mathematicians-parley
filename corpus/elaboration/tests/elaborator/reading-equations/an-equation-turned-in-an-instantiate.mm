$( tests/elaborator/reading-equations/an-equation-turned-in-an-instantiate, elaborated from tests/elaborator/reading-equations.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  tests.elaborator.reading-equations.an-equation-turned-in-an-instantiate $p |- ( ( A e. RR /\ A. x e. RR x = ( x x. 1 ) ) -> ( A x. 1 ) = A ) $=
    ( cr wcel cv c1 cmul co wceq wral wa simpr wi simpl id syl oveq1d eqeq12d rspcv mpd cc recn mulrid eqeq2d mpbid eqeq1d mpbird ) BCDZAEZUIFGHZIZACJZKZBFGHZBIZBBIZUMBUNIZUPUMULUQUHULLUMUHULUQMUMUHUHUHULNZUHOZPZUKUQABCUIBIZUIBUJUNVAOZVAUIBFGVBQRSPTUMUNBBUMBUADZUOUMUHVCUTBUBZPZBUCZPZUDUEUMUNBBVGUFUG $.
$}
