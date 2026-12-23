$( tests/elaborator/rectangular-matrices/identities-of-two-sizes, elaborated from tests/elaborator/rectangular-matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A k $.
  $d B k $.
  $d C k $.
  tests.elaborator.rectangular-matrices.identities-of-two-sizes $p |- ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) -> ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... B ) >. ) C ) = ( C ( CCfld maMul <. ( 1 ... A ) , ( 1 ... B ) , ( 1 ... B ) >. ) ( 1r ` ( ( 1 ... B ) Mat RRfld ) ) ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap crefld cmat cur cfv ccnfld cotp cmmul vk simpr gmcress gmcfn cv cexp cmul cc wceq adantr gmvalcn exp1 syl eqcomd cn0 1nn0 a1i expcld mullid eqtrd eqtr4d eqidd 3eqtr4d eqfnfvd oveq12d fzfid gmcamulid gmcamurid ) ADEZBDEZFZCGHAIJZHBIJZKZLJZEZFZCCVKMNJZOPZCQVKVKVLRZSJZJZCVLMNJZOPZQVKVLVLRZSJZJZVPTVMCCVPVMCVPVMCVJVOUAZUBZUCZWIVPTUDZVMEZFZWJCPZWMWMWMWLWMHWMHUEJZUFJZWMWLWMWNWOWLWNWMWLWMUGEZWNWMUHZWLVMWJCVPCUGVMLJZEZWKWHUIZVPWKUAZUJZWMUKZULZUMZWLWOWNWLWNUGEZWOWNUHZWLWMHXBHUNEZWLUOUPZUQZWNURZULZUMZUSZXNUTWLWMVAZXOVBVCVPWAWACVPVRVRCCVTVPVRVAVPCVAZVDVPVKVLCVPHAVEZVPHBVEZWHVFUSVPWFWFCVPCCWCWCWEXPVPWCVAVDVPVKVLCXQXRWHVGUSVB $.
$}
