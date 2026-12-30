$( tests/elaborator/a-subgroup-of-a-group-there-is/a-subgroup-that-is-all, elaborated from tests/elaborator/a-subgroup-of-a-group-there-is.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m p $.
  tests.elaborator.a-subgroup-of-a-group-there-is.a-subgroup-that-is-all $p |- ( E. m e. Grp A. k e. ~P ( Base ` m ) ( k e. ( SubGrp ` m ) -> k = ( Base ` m ) ) -> E. j e. Grp A. k e. ~P ( Base ` j ) ( k e. ( SubGrp ` j ) -> k = ( Base ` j ) ) ) $=
    ( cv csubg cfv wcel cbs wceq wi cpw wral cgrp wrex vp id wb fveq2d pweqd eleq2d eqeq2d imbi12d raleqbidv cbvrexvw a1i mpbid wa simpl simpr syl jca rspcev ex rexlimdva mpd ) BDZCDZEFZGZUPUQHFZIZJZBUTKZLZCMNZUPODZEFZGZUPVFHFZIZJZBVIKZLZOMNZUPADZEFZGZUPVOHFZIZJZBVRKZLZAMNZVEVEVNVEPVEVNQVEVDVMCOMUQVFIZVBVKBVCVLWDUTVIWDUQVFHWDPZRZSWDUSVHVAVJWDURVGUPWDUQVFEWERTWDUTVIUPWFUAUBUCUDUEUFVEVMWCOMVEVFMGZUGZVMWCWHVMUGZWGVMUGWCWIWGVMWIWHWGWHVMUHVEWGUIUJWHVMUIUKWBVMAVFMVOVFIZVTVKBWAVLWJVRVIWJVOVFHWJPZRZSWJVQVHVSVJWJVPVGUPWJVOVFEWKRTWJVRVIUPWLUAUBUCULUJUMUNUO $.
$}
