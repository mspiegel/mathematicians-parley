$( tests/elaborator/raised-exponents/a-raised-bracketed-exponent-of-a-number, elaborated from tests/elaborator/raised-exponents.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.raised-exponents.a-raised-bracketed-exponent-of-a-number $p |- ( ( A e. RR /\ B e. NN ) -> ( A ^ B ) = ( A ^ B ) ) $=
    ( cr wcel cn wa cexp co c1 cmul cc wceq simpl id syl recn cn0 simpr nnnn0 expcld exp1 eqcomd 1nn0 a1i mullid eqtrd eqtr4d ) ACDZBEDZFZABGHZIUKIGHZJHZUKUJUKULUMUJULUKUJUKKDZULUKLZUJABUJUHAKDZUJUHUHUHUIMZUHNZOZAPZOZUJUIBQDZUHUIRZBSZOZTZUKUAZOZUBZUJUMULUJULKDZUMULLZUJUKIVFIQDZUJUCUDZTZULUEZOZUBZUFZVRUG $.
$}
