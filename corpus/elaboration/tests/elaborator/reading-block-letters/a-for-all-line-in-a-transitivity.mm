$( tests/elaborator/reading-block-letters/a-for-all-line-in-a-transitivity, elaborated from tests/elaborator/reading-block-letters.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x y $.
  $d A k m x y $.
  tests.elaborator.reading-block-letters.a-for-all-line-in-a-transitivity $p |- ( ( A e. RR /\ A. x e. RR x < ( x + 1 ) ) -> A. y e. RR ( ( y + 1 ) < A -> y < A ) ) $=
    ( cr wcel cv c1 caddc co clt wbr wral wa vm wi simpl simpr syl 1re a1i readdcld id wceq oveq1d breq12d rspcv mpd jca lttrd ex ralrimiva wb vk breq1d imbi12d cbvralvw bitr4i mpbid ) CDEZAFZUTGHIZJKZADLZMZNFZGHIZCJKZVECJKZOZNDLZBFZGHIZCJKZVKCJKZOZBDLZVDVINDVDVEDEZMZVGVHVRVGMZVEVFCVSVRVQVRVGPZVDVQQZRZVSVEGWBGDEVSSTUAVSVRUSVTVRVDUSVDVQPZVDUSUSUSVCPUSUBRRRVSVCVEVFJKZVSVCWDMZVCVSVRWEVTVRVCWDVRVDVCWCUSVCQZRZVRVCWDWGVRVQVCWDOZWAVBWDAVEDUTVEUCZUTVEVAVFJWIUBZWIUTVEGHWJUDZUEZUFZRUGUHRVCWDPRVSVQWHWBWMRUGVRVGQUIUJUKVJVPULVDVJUMFZGHIZCJKZWNCJKZOZUMDLVPVIWRNUMDVEWNUCZVGWPVHWQWSVFWOCJWSVEWNGHWSUBZUDUNWSVEWNCJWTUNUOUPVOWRBUMDVKWNUCZVMWPVNWQXAVLWOCJXAVKWNGHXAUBZUDUNXAVKWNCJXBUNUOUPUQTUR $.
$}
