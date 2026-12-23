$( tests/elaborator/identity-elements/algebra-row/dropped, elaborated from tests/elaborator/identity-elements/algebra-row.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.identity-elements.algebra-row.dropped $p |- ( ( ( ( A : ZZ --> RR /\ B e. ZZ ) /\ C e. RR ) /\ ( A ` ( B + 0 ) ) <_ C ) -> ( A ` B ) <_ C ) $=
    ( cz cr wf wcel wa cc0 caddc co cfv cle wbr simpl id syl simpr ffvelcdm syl2anc cc wceq zcn addrid fveq2d breq1d mpbid jca simprd ) DEAFZBDGZHZCEGZHZBIJKZALZCMNZHZBALZEGZUSCMNZURUTVAURUJUKUTURUNUJUNUQOZUNULUJULUMOZULUJUJUJUKOUJPQQQURUNUKVBUNULUKVCUJUKRZQZQZDEBASTURUQVAUNUQRURUPUSCMURUOBAURBUAGZUOBUBURUKVGVFBUCQBUDQUEUFUGUHUI $.
$}
