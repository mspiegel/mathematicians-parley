$( tests/elaborator/identity-elements/matrix-power/control, elaborated from tests/elaborator/identity-elements/matrix-power.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  tests.elaborator.identity-elements.matrix-power.control $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) -> ( 2 ( .g ` ( mulGrp ` ( ( 1 ... A ) Mat CCfld ) ) ) B ) = ( B ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... A ) >. ) B ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa ccnfld cotp cmmul c2 cmat cmgp cfv cmg vm fzfid simpr gmcress gmcamuclr gmcfn cv cexp cmul cc wceq adantr gmvalcn exp1 syl eqcomd cn0 1nn0 a1i expcld mullid eqtrd eqtr4d eqidd 3eqtr4d eqfnfvd caddc 1p1e2 oveq1d gmcpowp1 eqtr3d cc0 0p1e1 0nn0 crefld cur gmcpow0 oveq12d gmcamulid ) ACDZBEFAGHZVTIZJHZDZKZBBLVTVTVTMZNHZHZWGOBVTLPHZQRZSRZHZWGWDTWAWGWGWDWAWGWDVTVTVTBBWDFAUAZWLWLWDWABVSWCUBZUCZWNUDZUEZWPWDTUFZWADZKZWQWGRZWTWTWTWSWTFWTFUGHZUHHZWTWSWTXAXBWSXAWTWSWTUIDZXAWTUJZWSWAWQWGWDWGUIWAJHZDZWRWOUKZWDWRUBZULZWTUMZUNZUOZWSXBXAWSXAUIDZXBXAUJZWSWTFXIFUPDZWSUQURZUSZXAUTZUNZUOZVAZYAVBWSWTVCZYBVDVEWDWKFBWJHZBWFHZWGWDFFVFHZBWJHWKYDWDYEOBWJYEOUJWDVGURVHWDFVTBWLXOWDUQURWNVIVJWDYDWGWGWDYCBBBWFWDYCVKBWJHZBWFHZBWDVKFVFHZBWJHYCYGWDYHFBWJYHFUJWDVLURVHWDVKVTBWLVKUPDWDVMURWNVIVJWDYGVTVNPHZVORZBWFHBWDYFYJBBWFWDVTBWLWNVPWDBVCZVQWDVTVTBWLWLWNVRVAVAYKVQWDWGVCZVAVAWDWGWGWGWDBBBBWFYKYKVQYLVAVD $.
$}
