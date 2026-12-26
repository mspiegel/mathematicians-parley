$( tests/elaborator/case-conditions-as-their-lines-say-them/a-condition-turned-inside-an-and, elaborated from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  tests.elaborator.case-conditions-as-their-lines-say-them.a-condition-turned-inside-an-and $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( 0 = A /\ B = 0 ) ) -> if ( ( A = 0 /\ B = 0 ) , 1 , A ) = 1 ) $=
    ( cr wcel wa cc0 wceq vk cv vm c1 cif cmpt wex cvv reex a1i mptexg syl elisset cfv simpr fveq1d eqid id eqeq1d anbi1d eqidd ifbieq12d simpl 1ex elex jca ifexg fvmptd3 eqtrd wb eqcom mpbid iftrue bitrd ex exlimdv mpd ) ACDZBCDZEZFAGZBFGZEZEZHIZJCJIZFGZVIEZKVMLZMZGZHNZAFGZVIEZKALZKGZVKVQODZVSVKCODZWDWEVKPQJCVPORSHVQOTSVKVRWCHVKVRWCVKVREZAVLUAZKGZWCWFWGWBKWFWGAVQUAZWBWFAVLVQVKVRUBZUCZWFJAVPWBCVQOVQUDZVMAGZVOWAKVMKAWMVNVTVIWMVMAFWMUEZUFZUGZWMKUHZWNUIZWFVKVEVKVRUJZVKVGVEVGVJUJZVGVEVEVEVFUJZVEUEZSZSZSZWFKODZAODZEWBODZWFXFXGXFWFUKQZWFVKXGWSVKVEXGXDACULSSUMWAKAOOUNSUOUPWFWAWCWFVJWAWFVKVJWSVGVJUBSWFVHVTVIVHVTUQWFFAURQUGUSWAKAUTSUPWFWHWIKGWCWFWGWIKWKUFWFWIWBKWFJAVPWBCVQOWLWRXEWFXFVEEXHWFXFVEXIXEUMWAKAOCUNSUOUFVAUSVBVCVD $.
$}
