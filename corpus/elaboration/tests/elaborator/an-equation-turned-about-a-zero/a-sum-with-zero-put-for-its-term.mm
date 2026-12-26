$( tests/elaborator/an-equation-turned-about-a-zero/a-sum-with-zero-put-for-its-term, elaborated from tests/elaborator/an-equation-turned-about-a-zero.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-equation-turned-about-a-zero.a-sum-with-zero-put-for-its-term $p |- ( ( ( A e. RR /\ B e. NN ) /\ ( A ^ B ) <_ 5 ) -> ( A ^ ( B + 0 ) ) <_ 5 ) $=
    ( cr wcel cn wa cexp co c5 cle wbr cc0 caddc simpr wceq c1 cmul cc simpl syl nncn exp1 eqcomd cn0 1nn0 a1i expcld mullid eqtrd eqtr4d addrid eqeq1d mpbird oveq2d breq1d mpbid ) ACDZBEDZFZABGHZIJKZFZVAABLMHZGHZIJKUSVANVBUTVDIJVBBVCAGVBVCBVBVCBOZBBOVBBPBPGHZQHZBVBBVFVGVBVFBVBBRDZVFBOZVBURVHVBUSURUSVASZUQURNZTZBUAZTZBUBZTZUCZVBVGVFVBVFRDZVGVFOZVBBPVNPUDDZVBUEUFZUGZVFUHZTZUCZUIZWFUJVBVCBBVBVHVEVNBUKTULUMUCUNUOUP $.
$}
