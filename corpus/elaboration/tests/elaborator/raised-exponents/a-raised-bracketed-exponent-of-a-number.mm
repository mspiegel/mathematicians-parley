$( tests/elaborator/raised-exponents/a-raised-bracketed-exponent-of-a-number, elaborated from tests/elaborator/raised-exponents.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.raised-exponents.a-raised-bracketed-exponent-of-a-number $p |- ( ( A e. RR /\ B e. NN ) -> ( A ^ B ) = ( A ^ B ) ) $=
    ( cr wcel cn wa cexp co c1 cmul cc wceq simpl id syl recn cn0 simpr nnnn0 expcld exp1 eqcomd 1nn0 a1i mullid eqtrd eqtr4d ) ACDZBEDZFZABGHZIUKIGHZJHZUKUJUKULUMUJULUKUJUKKDZULUKLZUJABUJUHAKDZUJUHUHUHUIMZUHNZOZAPZOZUJUIBQDZUHUIRZBSZOZTZUKUAZOZUBZUJUMULUJULKDZUMULLZUJUKIVFIQDZUJUCUDZTZULUEZOZUBZUFZVRUG $.
$}
