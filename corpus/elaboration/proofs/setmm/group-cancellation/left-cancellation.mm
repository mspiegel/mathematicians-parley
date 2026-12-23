$( proofs/setmm/group-cancellation/left-cancellation, elaborated from proofs/setmm/group-cancellation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/group-cancellation/the-left-inverse.mm $]
$[ proofs/setmm/group-cancellation/the-left-identity.mm $]

${
  proofs.setmm.group-cancellation.left-cancellation $p |- ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) /\ D e. ( Base ` A ) ) -> ( ( D ( +g ` A ) B ) = ( D ( +g ` A ) C ) <-> B = C ) ) $=
    ( cgrp wcel cbs cfv wa cplusg co wceq c0g cminusg simpl id syl simpr jca proofs.setmm.group-cancellation.the-left-identity eqcomd w3a eqid grpinvcl 3jca grpass proofs.setmm.group-cancellation.the-left-inverse oveq1d eqeq1d mpbid oveq2d eqeq2d eqtrd impbida ) AEFZBAGHZFZIZCUPFZIZDUPFZIZDBAJHZKZDCVCKZLZBCLZVBVFIZBAMHZCVCKZCVHBDANHZHZVEVCKZVJVHBVIBVCKZVMVHVNBVHURVNBLVHUOUQVHVBUOVBVFOZVBUTUOUTVAOZUTURUOURUSOZURUOUOUOUQOZUOPZQZQZQZQZVHVBUQVOVBUTUQVPUTURUQVQUOUQRZQZQZQZSABTQUAVHVNVLVDVCKZLZVNVMLVHVLDVCKZBVCKZWHLZWIVHUOVLUPFZVAUQUBZIWLVHUOWNWCVHWMVAUQVHUOVAIZWMVHUOVAWCVHVBVAVOUTVARZQZSZUPAVKDUPUCZVKUCZUDZQZWQWGUESUPVCAVLDBWSVCUCZUFQVHWKVNWHVHWJVIBVCVHWOWJVILZWRADUGZQZUHUIUJVHWHVMVNVHVDVEVLVCVBVFRUKULUJUMVHVJVMVHWJCVCKZVMLZVJVMLVHUOWMVAUSUBZIXHVHUOXIWCVHWMVAUSXBWQVHVBUSVOVBUTUSVPURUSRZQZQZUESUPVCAVLDCWSXCUFQVHXGVJVMVHWJVICVCXFUHUIUJUAUMVHUOUSIVJCLVHUOUSWCXLSACTQUMVBVGIBCDVCVBVGRUKUN $.
$}
