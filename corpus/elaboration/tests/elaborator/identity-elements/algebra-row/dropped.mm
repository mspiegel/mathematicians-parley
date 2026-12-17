$( tests/elaborator/identity-elements/algebra-row/dropped, elaborated from tests/elaborator/identity-elements/algebra-row.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.algebra-row.dropped $p |- ( ( ( ( A : ZZ --> RR /\ B e. ZZ ) /\ C e. RR ) /\ ( A ` ( B + 0 ) ) <_ C ) -> ( A ` B ) <_ C ) $=
    ( cz cr wf wcel wa cc0 caddc co cfv cle wbr simpl id syl simpr ffvelcdm syl2anc cc wceq zcn addrid fveq2d breq1d mpbid jca simprd ) DEAFZBDGZHZCEGZHZBIJKZALZCMNZHZBALZEGZUSCMNZURUTVAURUJUKUTURUNUJUNUQOZUNULUJULUMOZULUJUJUJUKOUJPQQQURUNUKVBUNULUKVCUJUKRZQZQZDEBASTURUQVAUNUQRURUPUSCMURUOBAURBUAGZUOBUBURUKVGVFBUCQBUDQUEUFUGUHUI $.
$}
