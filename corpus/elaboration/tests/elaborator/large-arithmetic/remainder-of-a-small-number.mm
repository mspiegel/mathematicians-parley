$( tests/elaborator/large-arithmetic/remainder-of-a-small-number, elaborated from tests/elaborator/large-arithmetic.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.large-arithmetic.remainder-of-a-small-number $p |- ( 4 mod 7 ) = 4 $=
    ( c4 c7 cmo co wceq wtru eqid oveq12i cr wcel crp wa cc0 cle wbr clt 4re cn 7nn nnrp ax-mp pm3.2i 4nn0 nn0ge0i 4lt7 modid mp2an eqtri eqtr4i a1i mptru ) ABCDZAEZUMFULAAULULAAABBCAGZBGHAIJZBKJZLMANOZABPOZLUMUOUPQBRJUPSBTUAUBUQURAUCUDUEUBABUFUGUHUNUIUJUK $.
$}
