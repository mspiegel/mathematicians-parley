$( tests/elaborator/case-conditions-in-their-own-type/conditions-in-two-types-of-one-define, elaborated from tests/elaborator/case-conditions-in-their-own-type.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j m $.
  $d A j m $.
  $d B j m $.
  tests.elaborator.case-conditions-in-their-own-type.conditions-in-two-types-of-one-define $p |- ( ( ( ( A e. RR /\ B e. ZZ ) /\ -. A = ( sqrt ` 2 ) ) /\ B = 0 ) -> if ( A = ( sqrt ` 2 ) , ( 1 / 2 ) , if ( B = 0 , ( 1 / 3 ) , ( 1 / 4 ) ) ) = ( 1 / 3 ) ) $=
    ( cr wcel cz wa c2 csqrt cfv wceq wn cc0 vj cv vm c1 cdiv co c3 c4 cif cmpt wex cvv zex a1i mptexg syl elisset simpr fveq1d eqid biidd eqidd id eqeq1d ifbieq12d simpl ovex jca ifexg fvmptd3 eqtrd iffalse iftrue bitrd mpbid ex exlimdv mpd ) ACDZBEDZFZAGHIZJZKZFZBLJZFZMNZOEVOPGQRZONZLJZPSQRZPTQRZUAZUAZUBZJZMUCZVOWAVRWDWEUAZUAZWDJZVSWHUDDZWJVSEUDDZWNWOVSUEUFOEWGUDUGUHMWHUDUIUHVSWIWMMVSWIWMVSWIFZBVTIZWDJZWMWPWQWKWDWPWQWLWKWPWQBWHIZWLWPBVTWHVSWIUJZUKZWPOBWGWLEWHUDWHULZWBBJZVOVOWAWFWAWKXCVOUMZXCWAUNZXCWCVRWDWEWDWEXCWBBLXCUOZUPZXCWDUNZXCWEUNZUQZUQZWPVSVLVSWIURZVSVQVLVQVRURZVQVMVLVMVPURZVKVLUJZUHZUHZUHZWPWAUDDZWKUDDZFZWLUDDZWPXSXTXSWPPGQUSZUFZWPWDUDDZWEUDDZFZXTWPYEYFYEWPPSQUSZUFZYFWPPTQUSZUFZUTZVRWDWEUDUDVAZUHZUTZVOWAWKUDUDVAZUHZVBZVCWPVPWLWKJWPVSVPXLVSVQVPXMVMVPUJUHUHVOWAWKVDUHVCWPVRWKWDJWPVSVRXLVQVRUJUHVRWDWEVEUHVCWPWRWSWDJWMWPWQWSWDXAUPWPWSWLWDYRUPVFVGVHVIVJ $.
$}
