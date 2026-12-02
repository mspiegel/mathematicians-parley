$( tests/stdlib/geometry/between-apart, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.between-apart $p |- ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ ( B =/= A /\ ( ( C - A ) / ( B - A ) ) e. RR /\ ( ( C - A ) / ( B - A ) ) < 0 ) ) -> ( -. B = A /\ -. C = A ) ) $=
    ( cc wcel wa wne cmin co cdiv cr cc0 clt wbr w3a wceq wn simpr simp1d wb df-ne a1i mpbid mpbird simp2d simp3d 3jca wi simpl id syl gbetne0 mpd simpld simprd jca ) ADEZBDEZFZCDEZFZBAGZCAHIZBAHIZJIZKEZVELMNZOZFZBAPZQZCAPZQZVIVBVKVIVBCAGZVIVHVBVNFZVIVBVFVGVIVBVKVIVBVKVIVBVFVGVAVHRZSZVBVKTZVIBAUAZUBZUCZVTUDZVIVBVFVGVPUEZVIVBVFVGVPUFZUGZVIUQURUTOZVHVOUHZVIUQURUTVIVAUQVAVHUIZVAUSUQUSUTUIZUSUQUQUQURUIZUQUJZUKZUKZUKZVIVAURWHVAUSURWIUQURRZUKZUKZVIVAUTWHUSUTRZUKZUGZABCULZUKZUMZUNVTUCVIVNVMVIVBVNXCUOVNVMTVICAUAUBUCUP $.
$}
