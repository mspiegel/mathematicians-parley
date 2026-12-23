$( tests/elaborator/signed-divisibility/a-negative-number, elaborated from tests/elaborator/signed-divisibility.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.signed-divisibility.a-negative-number $p |- 2 || -u 8 $=
    ( c2 c8 cneg cdvds wbr wtru c4 cmul co cz wcel 2nn nnzi 4nn0 nn0zi dvdsmul1 mp2an 2t4e8 breqtri a1i wb 8nn0 dvdsnegb sylib eqidd breq12d mpbird mptru ) ABCZDEZFUJUJFABDEZUJUKFAAGHIZBDAJKZGJKAULDEALMZGNOAGPQRSTUMBJKUKUJUAUNBUBOABUCQUDFAAUIUIDFAUEFUIUEUFUGUH $.
$}
