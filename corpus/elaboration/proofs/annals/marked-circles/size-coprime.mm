$( proofs/annals/marked-circles/size-coprime, elaborated from proofs/annals/marked-circles.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.annals.marked-circles.size-coprime $p |- ( ( ( ( ( A e. ZZ /\ B e. NN ) /\ ( A = B \/ A = -u B ) ) /\ C e. ZZ ) /\ ( C gcd B ) = 1 ) -> ( A gcd C ) = 1 ) $=
    ( cz wcel cn wa wceq cneg wo cgcd co c1 simpl simpr syl nnz jca gcdcom eqtrd eqcomd oveq1d eqeq1d mpbid neggcd mpjaodan ) ADEZBFEZGZABHZABIZHZJZGZCDEZGZCBKLZMHZGZUJACKLZMHZULUSUJGZBCKLZMHZVAVBUSVDUSUJNUSVCUQMUSBDEZUOGZVCUQHZUSVEUOUSUHVEUSUPUHUPURNZUPUNUHUNUONZUNUIUHUIUMNZUGUHOZPZPZPZBQZPZUSUPUOVHUNUOOZPZRZBCSZPZUPUROZTZPVBVCUTMVBBACKVBABUSUJOUAUBUCUDUSULGZUTVCMWDUTUKCKLZVCWDAUKCKUSULOUBWDVFWEVCHWDVEUOWDUHVEWDUSUHUSULNZVNPVOPWDUSUOWFVRPRBCUEPTWDUSVDWFWCPTUSUPUMVHUPUNUMVIUIUMOPPUF $.
$}
