$( tests/notations/pairs/a-function-on-pairs, elaborated from tests/notations/pairs.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d x y $.
  $d A x y $.
  tests.notations.pairs.a-function-on-pairs $p |- ( ( A : ( RR X. RR ) --> RR /\ A. x e. RR A. y e. RR ( A ` <. x , y >. ) = ( x + y ) ) -> ( A ` <. 1 , 2 >. ) = 3 ) $=
    ( cr cxp wf cv cop cfv caddc co wceq wral wa c1 c2 c3 simpr wcel wi 1re a1i simpl id syl opeq1d fveq2d oveq1d eqeq12d ralbidva rspcv mpd 2re opeq2d oveq2d eqid oveq12i 1p2e3 eqtri eqtr4i eqtrd ) DDEZDCFZAGZBGZHZCIZVDVEJKZLZBDMZADMZNZOPHZCIZOPJKZQVLOVEHZCIZOVEJKZLZBDMZVNVOLZVLVKVTVCVKRVLODSZVKVTTWBVLUAUBVJVTAODVDOLZVIVSBDWCVEDSZNZVGVQVHVRWEVFVPCWEVDOVEWEWCWCWCWDUCZWCUDZUEZUFUGWEVDOVEJWHUHUIUJUKUEULVLPDSZVTWATWIVLUMUBVSWABPDVEPLZVQVNVRVOWJVPVMCWJVEPOWJUDZUNUGWJVEPOJWKUOUIUKUEULVOQLVLVOQQVOVOQOOPPJOUPPUPUQURUSQUPUTUBVA $.
$}
