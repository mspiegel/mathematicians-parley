$( tests/elaborator/an-item-at-a-member/an-item-at-a-member-as-a-step, elaborated from tests/elaborator/an-item-at-a-member.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  tests.elaborator.an-item-at-a-member.an-item-at-a-member-as-a-step $p |- ( A : ZZ --> RR -> A. m e. NN sum_ k e. ( 1 ... m ) ( A ` k ) e. RR ) $=
    ( cz cr wf c1 cv cfz co cfv csu wcel cn wa cfn fzfi a1i simpl id syl adantr simpr elfznn nnz ffvelcdmd fsumrecl ralrimiva ) DEAFZGCHZIJZBHZAKZBLEMCNUIUJNMZOZUKUMBUKPMUOGUJQRUOULUKMZOZDEULAUOUIUPUOUIUIUIUNSUITUAUBUQULNMZULDMUQUPURUOUPUCULUJUDUAULUEUAUFUGUH $.
$}
