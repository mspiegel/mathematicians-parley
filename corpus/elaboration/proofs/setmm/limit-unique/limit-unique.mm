$( proofs/setmm/limit-unique/limit-unique, elaborated from proofs/setmm/limit-unique.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/limit-unique/limit-at-most.mm $]

${
  $d k m n $.
  $d A k m n $.
  $d B k m n $.
  $d C k m n $.
  proofs.setmm.limit-unique.limit-unique $p |- ( ( ( ( ( A : NN --> RR /\ B e. RR ) /\ C e. RR ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - B ) ) < k ) ) ) /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( A ` n ) - C ) ) < k ) ) ) -> B = C ) $=
    ( cn cr wf wcel wa cc0 cv clt wbr cle cfv cmin co cabs wi wral wrex wceq simpl id syl simpr jca proofs.setmm.limit-unique.limit-at-most wb letri3 syl2anc mpbird ) GHAIZBHJZKZCHJZKZLDMZNOZEMZFMZPOZVCAQZBRSZTQZUTNOZUAZFGUBZEGUCZUAZDHUBZKZVAVDVECRSZTQZUTNOZUAZFGUBZEGUCZUAZDHUBZKZBCUDZBCPOZCBPOZKZWCWEWFWCWCWEWCVNWBWCUSVMWCUQURWCUOUPWCVNUOVNWBUEZVNUSUOUSVMUEZUSUQUOUQURUEZUQUOUOUOUPUEZUOUFZUGZUGZUGZUGZWCVNUPWHVNUSUPWIUSUQUPWJUOUPUHZUGZUGZUGZUIWCVNURWHVNUSURWIUQURUHZUGZUGZUIWCVNVMWHUSVMUHZUGZUIVNWBUHZUIABCDEFUJUGWCUOURKZUPKZWBKZVMKWFWCXIVMWCXHWBWCXGUPWCUOURWPXCUIWTUIXFUIXEUIACBDEFUJUGUIWCUPURWDWGUKWTXCBCULUMUN $.
$}
