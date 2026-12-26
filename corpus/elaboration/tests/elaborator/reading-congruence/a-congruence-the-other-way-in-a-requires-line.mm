$( tests/elaborator/reading-congruence/a-congruence-the-other-way-in-a-requires-line, elaborated from tests/elaborator/reading-congruence.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.reading-congruence.a-congruence-the-other-way-in-a-requires-line $p |- ( ( ( ( A e. NN /\ B e. ( 0 ... ( A - 1 ) ) ) /\ C e. ( 0 ... ( A - 1 ) ) ) /\ A || ( C - B ) ) -> B = C ) $=
    ( cn wcel cc0 c1 cmin co cfz wa cdvds wbr wceq simpr cz simpl id syl nnz cn0 elfznn0 nn0z gcongcomd mpbid wi gfzocong0 mpd ) ADEZBFAGHIZJIZEZKZCUKEZKZACBHIZLMZKZABCHIZLMZBCNZURUQUTUOUQOURCBAURUIAPEURUOUIUOUQQZUOUMUIUMUNQZUMUIUIUIULQZUIRZSZSZSZATSURCUAEZCPEURUNVIURUOUNVBUMUNOZSZCUJUBSCUCSURBUAEZBPEURULVLURUOULVBUOUMULVCUIULOZSZSZBUJUBSBUCSUDUEURUNUTVAUFZVKURULUNVPUFZVOURUIULVQUFVHBCAUGSUHUHUH $.
$}
