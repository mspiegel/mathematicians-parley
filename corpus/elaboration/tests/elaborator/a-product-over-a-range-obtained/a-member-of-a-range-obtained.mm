$( tests/elaborator/a-product-over-a-range-obtained/a-member-of-a-range-obtained, elaborated from tests/elaborator/a-product-over-a-range-obtained.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x y $.
  $d A k m x y $.
  $d B k m x y $.
  tests.elaborator.a-product-over-a-range-obtained.a-member-of-a-range-obtained $p |- ( ( A e. NN /\ B e. ( ( 1 ... A ) X. ( 1 ... A ) ) ) -> E. x e. ( 1 ... A ) E. y e. ( 1 ... A ) B = <. x , y >. ) $=
    ( cn wcel c1 cfz co cxp wa vm cv vk cop wceq wrex simpr wb elxp2 a1i mpbid simpl syl jca id opeq2d eqeq2d rspcev opeq1d rexbidva ex rexlimdvva mpd ) CEFZDGCHIZUPJZFZKZDLMZNMZOZPZNUPQZLUPQZDAMZBMZOZPZBUPQZAUPQZUSURVEUOURRURVESUSLNDUPUPTUAUBUSVCVKLNUPUPUSUTUPFZVAUPFZKZKZVCVKVOVCKZVLDUTVGOZPZBUPQZKVKVPVLVSVPVOVLVOVCUCZVOVNVLUSVNRZVLVMUCUDUDVPVMVCKVSVPVMVCVPVOVMVTVOVNVMWAVLVMRUDUDVOVCRUEVRVCBVAUPVGVAPZVQVBDWBVGVAUTWBUFUGUHUIUDUEVJVSAUTUPVFUTPZVIVRBUPWCVGUPFZKZVHVQDWEVFUTVGWEWCWCWCWDUCWCUFUDUJUHUKUIUDULUMUN $.
$}
