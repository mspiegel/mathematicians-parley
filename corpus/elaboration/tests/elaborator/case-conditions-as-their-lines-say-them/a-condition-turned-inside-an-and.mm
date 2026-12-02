$( tests/elaborator/case-conditions-as-their-lines-say-them/a-condition-turned-inside-an-and, elaborated from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  tests.elaborator.case-conditions-as-their-lines-say-them.a-condition-turned-inside-an-and $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( 0 = A /\ B = 0 ) ) -> if ( ( A = 0 /\ B = 0 ) , 1 , A ) = 1 ) $=
    ( cr wcel wa cc0 wceq vk cv vm c1 cif cmpt wex cvv reex a1i mptexg syl elisset cfv simpr fveq1d eqid id eqeq1d anbi1d eqidd ifbieq12d simpl 1ex elex jca ifexg fvmptd3 eqtrd wb eqcom mpbid iftrue bitrd ex exlimdv mpd ) ACDZBCDZEZFAGZBFGZEZEZHIZJCJIZFGZVIEZKVMLZMZGZHNZAFGZVIEZKALZKGZVKVQODZVSVKCODZWDWEVKPQJCVPORSHVQOTSVKVRWCHVKVRWCVKVREZAVLUAZKGZWCWFWGWBKWFWGAVQUAZWBWFAVLVQVKVRUBZUCZWFJAVPWBCVQOVQUDZVMAGZVOWAKVMKAWMVNVTVIWMVMAFWMUEZUFZUGZWMKUHZWNUIZWFVKVEVKVRUJZVKVGVEVGVJUJZVGVEVEVEVFUJZVEUEZSZSZSZWFKODZAODZEWBODZWFXFXGXFWFUKQZWFVKXGWSVKVEXGXDACULSSUMWAKAOOUNSUOUPWFWAWCWFVJWAWFVKVJWSVGVJUBSWFVHVTVIVHVTUQWFFAURQUGUSWAKAUTSUPWFWHWIKGWCWFWGWIKWKUFWFWIWBKWFJAVPWBCVQOWLWRXEWFXFVEEXHWFXFVEXIXEUMWAKAOCUNSUOUFVAUSVBVCVD $.
$}
