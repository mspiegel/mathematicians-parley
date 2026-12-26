$( tests/elaborator/rectangular-matrices/a-product-distributes-over-rectangular-matrices, elaborated from tests/elaborator/rectangular-matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  $d D k $.
  $d E k $.
  tests.elaborator.rectangular-matrices.a-product-distributes-over-rectangular-matrices $p |- ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ E e. ( RR ^m ( ( 1 ... B ) X. ( 1 ... A ) ) ) ) -> ( ( C oF + D ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... A ) >. ) E ) = ( ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... A ) >. ) E ) oF + ( D ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... A ) >. ) E ) ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap ccnfld cotp cmmul caddc cof vk cfn fzfid xpfi syl2anc simpl simpr syl gmcress gmcamuclr gmcofaddcl gmcfn cv cfv cexp cmul cc wceq adantr gmvalcn exp1 eqcomd cn0 1nn0 a1i expcld mullid eqtrd oveq12d eqidd eqtr4d gmcofaddval 3eqtr4d eqfnfvd gmcamudi ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDWAGZHZEIVSVRMZNLZGZHZCEOVRVSVRPZQLZLZDEWKLZRSZLZWOCDWNLZEWKLZWOWITVRVRMZWOWOWIWRWOWIWRWLWMWIVRUAGZWSWRUAGZWIJAUBZXAVRVRUCZUDZWIVRVSVRCEXAWIJBUBZXAWIVTCWIWEWBWEWHUEZWEWCWBWCWDUEZVQWBUFZUGZUGZUHZWIWFEWEWHUFZUHZUIZWIVRVSVRDEXAXDXAWIVTDWIWEWDXEWCWDUFZUGZUHZXLUIZUJZUKZXSWITULZWRGZHZXTWLUMZXTWMUMZRLZYEXTWOUMZYFYBYEJYCJUNLZUOLZJYDJUNLZUOLZRLZYEYBYEYKYKYBYCYHYDYJRYBYCYGYHYBYGYCYBYCUPGZYGYCUQZYBWRXTWLWIWLUPWRNLZGZYAXMURZWIYAUFZUSZYCUTZUGZVAZYBYHYGYBYGUPGZYHYGUQZYBYCJYRJVBGZYBVCVDZVEZYGVFZUGZVAZVGZYBYDYIYJYBYIYDYBYDUPGZYIYDUQZYBWRXTWMWIWMYNGZYAXQURZYQUSZYDUTZUGZVAZYBYJYIYBYIUPGZYJYIUQZYBYDJUUOUUEVEZYIVFZUGZVAZVGZVHZYBYKVIZVGZUVHVJYBYFYEYEYBWRXTWLWMYBWSWSWTYBJAUBZUVIXBUDZYPUUNYQVKZYBYCYCYDYDRYBYCVIZYBYDVIZVHZVGZUVOVLVMWIWQWQWOWIWPWPEEWKWICCDDWNWICVIZWIDVIZVHWIEVIZVHWIWQWOWOWIVRVSVRCDEXAXDXAXJXPXLVNWIWLWLWMWMWNWIWLVIZWIWMVIZVHVGVGWIWLWLWMWMWNWIWLWLWLWICCEEWKUVPUVRVHUVSVGWIWMWMWMWIDDEEWKUVQUVRVHUVTVGVHVL $.
$}
