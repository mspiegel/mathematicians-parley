$( tests/elaborator/a-calculation-asks-no-membership/a-calculation-asks-no-membership, elaborated from tests/elaborator/a-calculation-asks-no-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-calculation-asks-no-membership.a-calculation-asks-no-membership $p |- ( ( ( ( A e. NN /\ B e. RR ) /\ B <_ ( 2 x. ( ! ` A ) ) ) /\ ( 2 x. ( ! ` A ) ) < ( ( 2 x. ( ! ` A ) ) x. 2 ) ) -> B < ( ( 2 x. ( ! ` A ) ) x. 2 ) ) $=
    ( cn wcel cr wa c2 cfa cfv cmul co cle wbr clt cxr simpl simpr syl lerelxr brel simpld simprd ltrelxr xrlelttrd ) ACDZBEDZFZBGAHIZJKZLMZFZUIUIGJKZNMZFZBUIULUNBODZUIODZUNUJUOUPFZUNUKUJUKUMPZUGUJQZRZBUIOOLSTZRZUAUNUOUPVBUBUNUPULODZUNUMUPVCFUKUMQZUIULOONUCTRUBUTVDUD $.
$}
