$( tests/elaborator/an-identity-a-cited-line-writes/an-identity-a-cited-line-writes, elaborated from tests/elaborator/an-identity-a-cited-line-writes.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ tests/elaborator/an-identity-a-cited-line-writes/an-identity-only-the-lemma-drops.mm $]

${
  $d j k m p x $.
  $d A j k m p x $.
  $d B j k m p x $.
  $d C j k m p x $.
  $d D j k m p x $.
  tests.elaborator.an-identity-a-cited-line-writes.an-identity-a-cited-line-writes $p |- ( ( ( ( ( ( ( A e. RR /\ B : RR --> RR ) /\ C : RR --> RR ) /\ D : RR --> RR ) /\ A. j e. RR ( D ` j ) = ( ( A x. ( B ` j ) ) - ( 1 x. ( C ` j ) ) ) ) /\ A. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( j - m ) (,) ( j + m ) ) C_ dom B ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - j ) ) /\ ( abs ` ( x - j ) ) < m ) -> ( abs ` ( ( ( ( B ` x ) - ( B ` j ) ) / ( x - j ) ) - 2 ) ) < k ) ) ) ) /\ A. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( j - m ) (,) ( j + m ) ) C_ dom C ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - j ) ) /\ ( abs ` ( x - j ) ) < m ) -> ( abs ` ( ( ( ( C ` x ) - ( C ` j ) ) / ( x - j ) ) - 3 ) ) < k ) ) ) ) -> A. j e. RR A. k e. RR ( 0 < k -> E. m e. RR ( ( 0 < m /\ ( ( j - m ) (,) ( j + m ) ) C_ dom D ) /\ A. x e. RR ( ( 0 < ( abs ` ( x - j ) ) /\ ( abs ` ( x - j ) ) < m ) -> ( abs ` ( ( ( ( D ` x ) - ( D ` j ) ) / ( x - j ) ) - ( ( A x. 2 ) - ( 1 x. 3 ) ) ) ) < k ) ) ) ) $=
    ( cr wcel wf wa cv cfv cmul co c1 cmin wceq wral cc0 clt wbr caddc cioo cdm wss cabs cdiv c2 wi wrex c3 vp ssid a1i sselda ralrimiva simpl id syl eleq1d rspcv mpd simpr jca tests.elaborator.an-identity-a-cited-line-writes.an-identity-only-the-lemma-drops ) BIJZIICKZLZIIDKZLZIIEKZLZFMZENZBVOCNZOPZQVODNZOPZRPZSZFITZLZUAGMZUBUCZUAHMZUBUCZVOWGRPZVOWGUDPZUEPZCUFZUGZLZUAAMZVORPZUHNZUBUCZWQWGUBUCZLZWOCNZVQRPZWPUIPZUJRPZUHNZWEUBUCZUKZAITZLZHIULZUKZGITZFITZLZWFWHWKDUFZUGZLZWTWODNZVSRPZWPUIPZUMRPZUHNZWEUBUCZUKZAITZLZHIULZUKZGITZFITZLZYKIIUGZLWFWHWKEUFUGLWTWOENVPRPWPUIPBUJOPQUMOPRPRPUHNWEUBUCUKAITLHIULUKGITFITYKYKYLYKXNYJYKWDXMYKVNWCYKVLVMYKVJVKYKVHVIYKUNMZIJZUNITZVHYKYNUNIYKIIYMYLYKIUOZUPZUQURYKVHYOVHUKYKXNVHXNYJUSZXNWDVHWDXMUSZWDVNVHVNWCUSZVNVLVHVLVMUSZVLVJVHVJVKUSZVJVHVHVHVIUSVHUTVAVAVAVAVAVAYNVHUNBIYMBSZYMBIUUCUTVBVCVAVDYKXNVIYRXNWDVIYSWDVNVIYTVNVLVIUUAVLVJVIUUBVHVIVEVAVAVAVAVAVFYKXNVKYRXNWDVKYSWDVNVKYTVNVLVKUUAVJVKVEVAVAVAVAVFYKXNVMYRXNWDVMYSWDVNVMYTVLVMVEVAVAVAVFYKXNWCYRXNWDWCYSVNWCVEVAVAVFYKXNXMYRWDXMVEVAVFXNYJVEVFYQVFABCDEFGHVGVA $.
$}
