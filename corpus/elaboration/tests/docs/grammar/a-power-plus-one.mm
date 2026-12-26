$( tests/docs/grammar/a-power-plus-one, elaborated from tests/docs/grammar.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j m p $.
  $d A j m p $.
  $d B j m p $.
  tests.docs.grammar.a-power-plus-one $p |- ( ( A e. ZZ /\ B e. NN0 ) -> ( ( A ^ B ) + 1 ) e. ZZ ) $=
    ( cz wcel cn0 wa vj cv vm cn c1 caddc co cmul c2 cdiv cmpt wceq wex cexp cvv nnex a1i mptexg syl elisset vp cpr prex simpl id simpr zexpcld 1z jca zaddcl ex exlimdv mpd ) ACDZBEDZFZGHZIJIHZVDKLMZNMZOPMZQZRZGSZABTMZKLMZCDZVBVHUADZVJVBJUADZVNVOVBUBUCIJVGUAUDUEGVHUAUFUEVBVIVMGVBVIVMVBVIFZUGHZKOUHZRZUGSZVMVPVRUADZVTWAVPKOUIUCUGVRUAUFUEVPVSVMUGVPVSVMVPVSFZVKCDZKCDZFVMWBWCWDWBABWBVPUTVPVSUJZVPVBUTVBVIUJZVBUTUTUTVAUJUTUKUEUEUEWBVPVAWEVPVBVAWFUTVAULUEUEUMWDWBUNUCUOVKKUPUEUQURUSUQURUS $.
$}
