$( proofs/setmm/group-cancellation/quotient-is-identity, elaborated from proofs/setmm/group-cancellation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/group-cancellation/quotient-times-divisor.mm $]
$[ proofs/setmm/group-cancellation/the-left-identity.mm $]

${
  proofs.setmm.group-cancellation.quotient-is-identity $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) -> ( ( B ( +g ` A ) ( ( invg ` A ) ` C ) ) = ( 0g ` A ) <-> B = C ) ) $=
    ( cgrp wcel cbs cfv wa cminusg cplusg co c0g wceq simpl id syl simpr jca proofs.setmm.group-cancellation.quotient-times-divisor oveq1d eqeq1d mpbid eqcomd proofs.setmm.group-cancellation.the-left-identity eqtrd eqid grprinv impbida ) ADEZBAFGZEZHZCUJEZHZBCAIGZGZAJGZKZALGZMZBCMZUNUTHZBUSCUQKZCVBVCBVBURCUQKZBMZVCBMVBUNVEVBULUMVBUIUKVBUNUIUNUTNZUNULUIULUMNZULUIUIUIUKNZUIOZPZPZPZVBUNUKVFUNULUKVGUIUKQPPRVBUNUMVFULUMQZPZRABCSPVBVDVCBVBURUSCUQUNUTQTUAUBUCVBUIUMHZVCCMVBUIUMVLVNRACUDPUEUNVAHZURCUPUQKZUSVPBCUPUQUNVAQTVPVOVQUSMVPUIUMVPUNUIUNVANZVKPVPUNUMVRVMPRUJUQAUOCUSUJUFUQUFUSUFUOUFUGPUEUH $.
$}
