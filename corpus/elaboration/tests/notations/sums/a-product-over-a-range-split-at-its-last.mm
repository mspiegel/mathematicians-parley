$( tests/notations/sums/a-product-over-a-range-split-at-its-last, elaborated from tests/notations/sums.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.notations.sums.a-product-over-a-range-split-at-its-last $p |- ( ( A e. NN /\ B : ( 1 ... ( A + 1 ) ) --> RR ) -> prod_ k e. ( 1 ... ( A + 1 ) ) ( B ` k ) = ( prod_ k e. ( 1 ... A ) ( B ` k ) x. ( B ` ( A + 1 ) ) ) ) $=
    ( cn wcel c1 caddc co cfz cr wf wa cv cfv cuz cz cle wbr w3a 1z a1i simpl id syl nnz nnge1 3jca wb eluz2 mpbird cc simpr ffvelcdmda recn wceq fveq2d fprodp1 ) ADEZFAFGHZIHZJBKZLZCMZBNZUSBNCFAVBAFONZEZFPEZAPEZFAQRZSZVBVGVHVIVGVBTUAVBURVHVBURURURVAUBZURUCZUDZAUEUDVBURVIVMAUFUDUGVFVJUHVBFAUIUAUJVBVCUTELVDJEVDUKEVBUTJVCBURVAULUMVDUNUDVCUSUOZVCUSBVNUCUPUQ $.
$}
