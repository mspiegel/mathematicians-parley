$( tests/elaborator/textbook-exercise-shapes/a-one-dropped-from-the-middle, elaborated from tests/elaborator/textbook-exercise-shapes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.textbook-exercise-shapes.a-one-dropped-from-the-middle $p |- ( ( ( A : ZZ --> RR /\ B e. ZZ ) /\ C e. NN0 ) -> ( ( ( A ` B ) x. ( 1 ^ C ) ) x. ( 1 ^ B ) ) = ( ( A ` B ) x. ( 1 ^ B ) ) ) $=
    ( cz cr wf wcel wa cn0 cfv c1 cexp co cmul wceq simpr nn0z syl 1exp oveq2d oveq1d cc simpl id ffvelcdm syl2anc recn mulrid eqtrd ) DEAFZBDGZHZCIGZHZBAJZKCLMZNMZKBLMZNMUOKNMZURNMUOURNMUNUQUSURNUNUPKUONUNCDGZUPKOUNUMUTULUMPCQRCSRTUAUNUSUOURNUNUOUBGZUSUOOUNUOEGZVAUNUJUKVBUNULUJULUMUCZULUJUJUJUKUCUJUDRRUNULUKVCUJUKPRDEBAUEUFUOUGRUOUHRUAUI $.
$}
