$( tests/elaborator/identity-elements/matrix-power/dropped, elaborated from tests/elaborator/identity-elements/matrix-power.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  tests.elaborator.identity-elements.matrix-power.dropped $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( ( 2 + 0 ) ( .g ` ( mulGrp ` ( ( 1 ... A ) Mat CCfld ) ) ) B ) = ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa c2 cc0 caddc ccnfld cmat cmgp cfv cmg cotp cmmul wceq vm fzfid simpr gmcress gmcamuclr gmcfn cv cexp cmul cc adantr gmvalcn exp1 syl eqcomd cn0 1nn0 a1i expcld mullid eqtrd eqtr4d eqidd 3eqtr4d eqfnfvd 1p1e2 oveq1d gmcpowp1 eqtr3d 0p1e1 0nn0 crefld cur gmcpow0 oveq12d gmcamulid 2cn addrid eqeq1d mpbird ) ACDZBEFAGHZWDIZJHZDZKZLMNHZBWDOPHZQRZSRZHZBBOWDWDWDTZUAHZHZUBLBWLHZWPUBWHWPWPWQWPWHUCWEWPWPWHWEWPWHWDWDWDBBWHFAUDZWRWRWHWEBWCWGUEZUFZWTUGZUHZXBWHUCUIZWEDZKZXCWPRZXFXFXFXEXFFXFFUJHZUKHZXFXEXFXGXHXEXGXFXEXFULDZXGXFUBZXEWEXCWPWHWPULWEJHZDZXDXAUMZWHXDUEZUNZXFUOZUPZUQZXEXHXGXEXGULDZXHXGUBZXEXFFXOFURDZXEUSUTZVAZXGVBZUPZUQZVCZYGVDXEXFVEZYHVFVGWHWQFBWLHZBWOHZWPWHFFNHZBWLHWQYJWHYKLBWLYKLUBWHVHUTVIWHFWDBWRYAWHUSUTWTVJVKWHYJWPWPWHYIBBBWOWHYIMBWLHZBWOHZBWHMFNHZBWLHYIYMWHYNFBWLYNFUBWHVLUTVIWHMWDBWRMURDWHVMUTWTVJVKWHYMWDVNPHZVORZBWOHBWHYLYPBBWOWHWDBWRWTVPWHBVEZVQWHWDWDBWRWRWTVRVCVCYQVQWHWPVEZVCVCWHWPWPWPWHBBBBWOYQYQVQYRVCVFWHWMWQWPWHWILBWLWHLULDZWILUBYSWHVSUTLVTUPVIWAWB $.
$}
