$( tests/elaborator/vectors/the-identity-times-a-vector, elaborated from tests/elaborator/vectors.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  tests.elaborator.vectors.the-identity-times-a-vector $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) -> ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... 1 ) >. ) B ) = B ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa vm cv crefld cmat cur cfv wceq wex ccnfld cotp cmmul cvv fvex a1i elisset syl vk simpl simpr gmcress gmcfn cexp cmul cc adantr gmvalcn exp1 eqcomd cn0 1nn0 expcld mullid eqtrd eqtr4d eqidd 3eqtr4d eqfnfvd oveq12d fzfid gmcamulid oveq1d eqeq1d bicomd mpbid ex exlimdv mpd ) ACDZBEFAGHZFFGHZIZJHZDZKZLMZVTNOHZPQZRZLSZWHBTVTVTWAUAZUBHZHZBRZWEWHUCDZWJWOWEWGPUDUELWHUCUFUGWEWIWNLWEWIWNWEWIKZWFBWLHZBRZWNWPWNWRWPBBWMBWPUHWBBBWPWBBWPWBBWPWEWDWEWIUIZVSWDUJZUGZUKZULZXCWPUHMZWBDZKZXDBQZXGXGXGXFXGFXGFUMHZUNHZXGXFXGXHXIXFXHXGXFXGUODZXHXGRZXFWBXDBWPBUOWBJHZDZXEXBUPZWPXEUJZUQZXGURZUGZUSZXFXIXHXFXHUODZXIXHRZXFXGFXPFUTDZXFVAUEZVBZXHVCZUGZUSZVDZYHVEXFXGVFZYIVGVHWPWMWMBWPWHWHBBWLWPWHVFWPBVFZVIWPVTWABWPFAVJWPFFVJXBVKVDYJVGWPWRWNWPWQWMBWPWFWHBWLWEWIUJZVLZVMZVNVOYMVOVPVQVR $.
$}
