$( proofs/setmm/limit-unique/limit-unique, elaborated from proofs/setmm/limit-unique.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/limit-unique/limit-at-most.mm $]

${
  $d A n $.
  $d B n $.
  $d C n $.
  proofs.setmm.limit-unique.limit-unique $p |- ( ( ( ( ( A : NN --> RR /\ B e. RR ) /\ C e. RR ) /\ ( n e. NN |-> ( A ` n ) ) ~~> B ) /\ ( n e. NN |-> ( A ` n ) ) ~~> C ) -> B = C ) $=
    ( cn cr wf wcel wa cv cfv cmpt cli wbr wceq cle simpl id syl simpr jca proofs.setmm.limit-unique.limit-at-most wb letri3 syl2anc mpbird ) EFAGZBFHZIZCFHZIZDEDJZAKZLZBMNZIZUNCMNZIZBCOZBCPNZCBPNZIZURUTVAURURUTURUPUQURUKUOURUIUJURUGUHURUPUGUPUQQZUPUKUGUKUOQZUKUIUGUIUJQZUIUGUGUGUHQZUGRZSZSZSZSZURUPUHVCUPUKUHVDUKUIUHVEUGUHTZSZSZSZUAURUPUJVCUPUKUJVDUIUJTZSZSZUAURUPUOVCUKUOTZSZUAUPUQTZUAABCDUBSURUGUJIZUHIZUQIZUOIVAURWDUOURWCUQURWBUHURUGUJVKVRUAVOUAWAUAVTUAACBDUBSUAURUHUJUSVBUCVOVRBCUDUEUF $.
$}
