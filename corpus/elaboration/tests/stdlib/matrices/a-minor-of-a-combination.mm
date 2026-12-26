$( tests/stdlib/matrices/a-minor-of-a-combination, elaborated from tests/stdlib/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.matrices.a-minor-of-a-combination $p |- ( ( ( ( ( ( ( A e. NN /\ B e. CC ) /\ C e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ D e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ E e. ( 1 ... A ) ) /\ F e. ( 1 ... A ) ) /\ 2 <_ A ) -> ( E ( subMat1 ` ( ( ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { B } ) oF x. C ) oF - D ) ) F ) = ( ( ( ( ( 1 ... ( A - 1 ) ) X. ( 1 ... ( A - 1 ) ) ) X. { B } ) oF x. ( E ( subMat1 ` C ) F ) ) oF - ( E ( subMat1 ` D ) F ) ) ) $=
    ( cn wcel cc wa c1 cfz co cxp cmap c2 cle wbr csn cmul cof cmin csmat cfv wceq simpr simpl id syl gmcminorcomb jca simprd ) AGHZBIHZJZCIKALMZUPNZOMZHZJZDURHZJZEUPHZJZFUPHZJZPAQRZJZVGEFUQBSZNZCTUAZMZDUBUAZMZUCUDZMZKAKUBMZLMZVRNZVINZEFCUCUDZMZVKMZEFDUCUDZMZVMMZUEZVHVGWGVFVGUFVHEFBACDVHVFUMVFVGUGZVFVDUMVDVEUGZVDVBUMVBVCUGZVBUTUMUTVAUGZUTUOUMUOUSUGZUOUMUMUMUNUGUMUHUIUIUIUIUIUIVHVFUNWHVFVDUNWIVDVBUNWJVBUTUNWKUTUOUNWLUMUNUFUIUIUIUIUIVHVFUSWHVFVDUSWIVDVBUSWJVBUTUSWKUOUSUFUIUIUIUIVHVFVAWHVFVDVAWIVDVBVAWJUTVAUFUIUIUIVHVFVCWHVFVDVCWIVBVCUFUIUIVHVFVEWHVDVEUFUIUJUKUL $.
$}
