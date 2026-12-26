$( tests/elaborator/real-arithmetic-trigonometry/a-cosine-of-pi, elaborated from tests/elaborator/real-arithmetic-trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.real-arithmetic-trigonometry.a-cosine-of-pi $p |- ( cos ` _pi ) = -u 1 $=
    ( cpi ccos cfv c1 cneg wceq wtru cc0 caddc co cmul cexp cc wcel cr pire a1i recnd exp1 syl eqcomd cn0 1nn0 expcld mullid eqtrd ax-1cn mulridi oveq12d wa jca mul4 eqtr4d eqidd mulcld addlid fveq2d 0cn cosppi cos0 negeqd mptru ) ABCZDEZFGVCVDVDGVCVDVDGVCHAIJZBCZVDGAVEBGADAKJZVEGADADLJZKJZVGGAVHVIGVHAGAMNZVHAFZGAAONZGPQZRZASZTZUAZGVIVHGVHMNZVIVHFZGADVNDUBNZGUCQZUDZVHUEZTZUAZUFZGVGDDKJZVIKJZVIGDWGAVIKGWGDWGDFZGDUGUHZQZUAZWFUIZGWHWHVIGDMNZWNUJZWNVRUJZUJZWHWHFZGWOWPGWNWNWNGUGQZWSUKZGWNVRWSWBUKZUKZDDDVHULZTZGWGDVIVHKWKWDUIZUFZUFZUMGVGVIVEXGGVEHVIIJZVIGHHAVIIGHUNWFUIGVIMNXHVIFGDVHWSWBUOVIUPTUFUMUFUQGVFHBCZEZVDGHMNZVFXJFXKGURQHUSTGXIDXIDFGUTQVAUFUFGVDUNZUFXLUMVB $.
$}
