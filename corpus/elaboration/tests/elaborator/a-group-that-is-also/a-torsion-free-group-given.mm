$( tests/elaborator/a-group-that-is-also/a-torsion-free-group-given, elaborated from tests/elaborator/a-group-that-is-also.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d g k m n $.
  $d A g k m n $.
  $d B g k m n $.
  tests.elaborator.a-group-that-is-also.a-torsion-free-group-given $p |- ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ -. B = ( 0g ` A ) ) /\ A. g e. ( Base ` A ) A. n e. NN ( ( n ( .g ` A ) g ) = ( 0g ` A ) -> g = ( 0g ` A ) ) ) -> E. m e. Grp ( A. g e. ( Base ` m ) A. n e. NN ( ( n ( .g ` m ) g ) = ( 0g ` m ) -> g = ( 0g ` m ) ) /\ E. k e. ( Base ` m ) -. k = ( 0g ` m ) ) ) $=
    ( cgrp wcel cbs cfv wa c0g wceq wn cv cmg co wi cn wral wrex simpl id syl simpr jca eqeq1d notbid rspcev fveq2d oveqd eqeq12d eqeq2d imbi12d ralbidva raleqbidv rexeqbidv anbi12d ) AGHZBAIJZHZKZBALJZMZNZKZFOZCOZAPJZQZVCMZVHVCMZRZFSTZCUTTZKZUSVODOZVCMZNZDUTUAZKZKVGVHEOZPJZQZWBLJZMZVHWEMZRZFSTZCWBIJZTZVQWEMZNZDWJUAZKZEGUAVPUSWAVPVFUSVFVOUBZVFVBUSVBVEUBZVBUSUSUSVAUBUSUCUDUDUDVPVOVTVFVOUEVPVAVEKVTVPVAVEVPVFVAWPVFVBVAWQUSVAUEUDUDVPVFVEWPVBVEUEUDUFVSVEDBUTVQBMZVRVDWRVQBVCWRUCUGUHUIUDUFUFWOWAEAGWBAMZWKVOWNVTWSWIVNCWJUTWSWBAIWSUCZUJZWSWHVMFSWSVGSHZKZWFVKWGVLXCWDVJWEVCXCWCVIVGVHXCWBAPXCWSWSWSXBUBZWTUDZUJUKXCWBALXEUJZULXCWEVCVHXFUMUNUOUPWSWMVSDWJUTXAWSWLVRWSWEVCVQWSWBALWTUJUMUHUQURUIUD $.
$}
