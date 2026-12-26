$( tests/elaborator/an-interval-member-is-cited/a-member-of-an-interval-is-a-number, elaborated from tests/elaborator/an-interval-member-is-cited.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A x $.
  $d B x $.
  tests.elaborator.an-interval-member-is-cited.a-member-of-an-interval-is-a-number $p |- ( ( A e. RR /\ B e. RR ) -> A. x e. ( A [,] B ) ( ( x x. 2 ) + A ) e. RR ) $=
    ( cr wcel wa cv c2 cmul co caddc cicc simpl id syl simpr geliccre syl3anc 2re a1i remulcld readdcld ralrimiva ) BDEZCDEZFZAGZHIJZBKJDEABCLJZUFUGUIEZFZUHBUKUGHUKUDUEUJUGDEUKUFUDUFUJMZUFUDUDUDUEMZUDNZOZOZUKUFUEULUDUEPOUFUJPBCUGQRHDEUKSTUAUPUBUC $.
$}
