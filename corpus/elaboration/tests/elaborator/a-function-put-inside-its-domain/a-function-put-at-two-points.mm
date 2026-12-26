$( tests/elaborator/a-function-put-inside-its-domain/a-function-put-at-two-points, elaborated from tests/elaborator/a-function-put-inside-its-domain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A t $.
  $d B t $.
  $d C t $.
  tests.elaborator.a-function-put-inside-its-domain.a-function-put-at-two-points $p |- ( ( ( ( A : ( RR \ { 0 } ) --> RR /\ B e. ( RR \ { 0 } ) ) /\ C e. ( RR \ { 0 } ) ) /\ A = ( t e. ( RR \ { 0 } ) |-> ( t + 1 ) ) ) -> ( ( A ` B ) x. ( A ` C ) ) = ( ( B + 1 ) x. ( C + 1 ) ) ) $=
    ( cr cc0 csn cdif wf wcel wa cv c1 caddc co cmpt wceq cfv cmul simpr fveq1d oveq12d cvv eqid id oveq1d simpl syl ovex a1i fvmptd3 eqtrd ) EFGZHZEBIZCUNJZKZDUNJZKZBAUNALZMNOZPZQZKZCBRZDBRZSOCVBRZDVBRZSOCMNOZDMNOZSOVDVEVGVFVHSVDCBVBUSVCTZUAVDDBVBVKUAUBVDVGVIVHVJSVDACVAVIUNVBUCVBUDZUTCQZUTCMNVMUEUFVDUSUPUSVCUGZUSUQUPUQURUGUOUPTUHUHVIUCJVDCMNUIUJUKVDADVAVJUNVBUCVLUTDQZUTDMNVOUEUFVDUSURVNUQURTUHVJUCJVDDMNUIUJUKUBUL $.
$}
