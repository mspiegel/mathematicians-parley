$( tests/elaborator/a-define-cited-as-a-step/a-define-cited-as-a-step, elaborated from tests/elaborator/a-define-cited-as-a-step.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m x $.
  $d A j k m x $.
  $d B j k m x $.
  tests.elaborator.a-define-cited-as-a-step.a-define-cited-as-a-step $p |- ( ( A e. _V /\ B : A --> A ) -> ( x e. A |-> ( B ` x ) ) Fn A ) $=
    ( cvv wcel wf wa vk cv vm cfv cmpt wceq wex wfn simpl id syl mptexg elisset wral vj fvex a1i ralrimiva fveq2d eleq1d cbvralvw sylib eqid mptfng simpr fneq1d mpbird wb cbvmptv fneq1i bitr4i bitrd mpbid ex exlimdv mpd ) BDEZBBCFZGZHIZJBJIZCKZLZMZHNZABAIZCKZLZBOZVFVJDEZVLVFVDVQVFVDVDVDVEPVDQRJBVIDSRHVJDTRVFVKVPHVFVKVPVFVKGZVGBOZVPVRVSVJBOZVRVIDEZJBUAZVTVRUBIZCKZDEZUBBUAWBVRWEUBBWEVRWCBEGWCCUCUDUEWEWAUBJBWCVHMZWDVIDWFWCVHCWFQUFUGUHUIJBVIVJVJUJUKUIVRBVGVJVFVKULZUMZUNVRVSVTVPWHVTVPUOVRVTUBBWDLZBOVPBVJWIJUBBVIWDVHWCMZVHWCCWJQUFUPUQBVOWIAUBBVNWDVMWCMZVMWCCWKQUFUPUQURUDUSUTVAVBVC $.
$}
