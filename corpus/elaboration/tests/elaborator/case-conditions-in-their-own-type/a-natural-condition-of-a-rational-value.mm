$( tests/elaborator/case-conditions-in-their-own-type/a-natural-condition-of-a-rational-value, elaborated from tests/elaborator/case-conditions-in-their-own-type.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j m $.
  $d A j m $.
  tests.elaborator.case-conditions-in-their-own-type.a-natural-condition-of-a-rational-value $p |- ( ( A e. NN0 /\ 5 < A ) -> if ( 5 < A , ( 1 / 2 ) , ( 1 / 3 ) ) = ( 1 / 2 ) ) $=
    ( cn0 wcel c5 clt wbr wa vj cv vm c1 c2 cdiv co c3 cif cmpt wceq wex cvv nn0ex a1i mptexg syl elisset cfv simpr fveq1d eqid id breq2d eqidd ifbieq12d simpl ovex jca ifexg fvmptd3 eqtrd iftrue eqeq1d bitrd mpbid ex exlimdv mpd ) ABCZDAEFZGZHIZJBDJIZEFZKLMNZKOMNZPZQZRZHSZVHVMVNPZVMRZVIVPTCZVRVIBTCZWAWBVIUAUBJBVOTUCUDHVPTUEUDVIVQVTHVIVQVTVIVQGZAVJUFZVMRZVTWCWDVSVMWCWDAVPUFZVSWCAVJVPVIVQUGZUHZWCJAVOVSBVPTVPUIZVKARZVLVHVMVNVMVNWJVKADEWJUJZUKZWJVMULZWJVNULZUMZWCVIVGVIVQUNZVIVGVGVGVHUNZVGUJZUDZUDZWCVMTCZVNTCZGZVSTCZWCXAXBXAWCKLMUOZUBZXBWCKOMUOZUBZUPZVHVMVNTTUQZUDZURZUSWCVHVTWCVIVHWPVGVHUGUDVHVMVNUTUDUSWCWEWFVMRVTWCWDWFVMWHVAWCWFVSVMXLVAVBVCVDVEVF $.
$}
