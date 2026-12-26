$( tests/elaborator/vectors/the-identity-times-a-vector, elaborated from tests/elaborator/vectors.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  tests.elaborator.vectors.the-identity-times-a-vector $p |- ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) -> ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( CCfld maMul <. ( 1 ... A ) , ( 1 ... A ) , ( 1 ... 1 ) >. ) B ) = B ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa vm cv crefld cmat cur cfv wceq wex ccnfld cotp cmmul cvv fvex a1i elisset syl vk simpl simpr gmcress gmcfn cexp cmul cc adantr gmvalcn exp1 eqcomd cn0 1nn0 expcld mullid eqtrd eqtr4d eqidd 3eqtr4d eqfnfvd oveq12d fzfid gmcamulid oveq1d eqeq1d bicomd mpbid ex exlimdv mpd ) ACDZBEFAGHZFFGHZIZJHZDZKZLMZVTNOHZPQZRZLSZWHBTVTVTWAUAZUBHZHZBRZWEWHUCDZWJWOWEWGPUDUELWHUCUFUGWEWIWNLWEWIWNWEWIKZWFBWLHZBRZWNWPWNWRWPBBWMBWPUHWBBBWPWBBWPWBBWPWEWDWEWIUIZVSWDUJZUGZUKZULZXCWPUHMZWBDZKZXDBQZXGXGXGXFXGFXGFUMHZUNHZXGXFXGXHXIXFXHXGXFXGUODZXHXGRZXFWBXDBWPBUOWBJHZDZXEXBUPZWPXEUJZUQZXGURZUGZUSZXFXIXHXFXHUODZXIXHRZXFXGFXPFUTDZXFVAUEZVBZXHVCZUGZUSZVDZYHVEXFXGVFZYIVGVHWPWMWMBWPWHWHBBWLWPWHVFWPBVFZVIWPVTWABWPFAVJWPFFVJXBVKVDYJVGWPWRWNWPWQWMBWPWFWHBWLWEWIUJZVLZVMZVNVOYMVOVPVQVR $.
$}
