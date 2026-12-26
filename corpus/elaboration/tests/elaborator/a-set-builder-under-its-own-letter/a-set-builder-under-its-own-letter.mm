$( tests/elaborator/a-set-builder-under-its-own-letter/a-set-builder-under-its-own-letter, elaborated from tests/elaborator/a-set-builder-under-its-own-letter.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m p q $.
  $d A j k m p q $.
  $d B j k m p q $.
  $d C j k m p q $.
  tests.elaborator.a-set-builder-under-its-own-letter.a-set-builder-under-its-own-letter $p |- ( ( ( A e. _V /\ B e. ~P A ) /\ C e. A ) -> A. k e. { m e. B | -. m = C } k e. { k e. A | -. k = C } ) $=
    ( cvv wcel cpw wa vj cv wceq wn crab wral wss simpl simpr syl elpwi wb id eqeq1d notbid elrab a1i mpbid jca ssel2 mpbird ralrimiva vq vp cbvrabv eleq2i ralbii eleq1d cbvralvw bitri bitr4i ) AFGZBAHZGZIZCAGZIZJKZVGCLZMZJANZGZJEKZCLZMZEBNZOZDKZVQCLZMZDANZGZDVOOZVFVGVNEANZGZJVOOZVPVFWDJVOVFVGVOGZIZWDVGAGZVIIZWGWHVIWGBAPZVGBGZIWHWGWJWKWGVCWJWGVFVCVFWFQVFVDVCVDVEQVAVCRSSBATSWGWKVIIZWKWGWFWLVFWFRZWFWLUAZWGVNVIEVGBVLVGLZVMVHWOVLVGCWOUBZUCZUDZUEZUFZUGZWKVIQSUHBAVGUISWGWLVIXAWKVIRSUHWDWIUAWGVNVIEVGAWRUEUFUJUKWEVPUAVFWEULKZUMKZCLZMZUMANZGZULVOOZVPWEVGXFGZJVOOZXHWDXIJVOWCXFVGVNXEEUMAVLXCLZVMXDXKVLXCCXKUBUCUDUNUOUPXIXGJULVOVGXBLZVGXBXFXLUBZUQZURZUSVPXJXHVKXIJVOVJXFVGVIXEJUMAVGXCLZVHXDXPVGXCCXPUBZUCZUDZUNZUOZUPZXOUSZUTUFUGVPWBUAVFVPXHWBYCWBVQXFGZDVOOXHWAYDDVOVTXFVQVSXEDUMAVQXCLZVRXDYEVQXCCYEUBUCUDUNUOUPYDXGDULVOVQXBLZVQXBXFYFUBUQURUSUTUFUG $.
$}
