$( tests/elaborator/group-membership/a-product-of-elements, elaborated from tests/elaborator/group-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.group-membership.a-product-of-elements $p |- ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) /\ D e. ZZ ) -> ( ( ( ( invg ` A ) ` B ) ( +g ` A ) ( D ( .g ` A ) ( C ( +g ` A ) ( 0g ` A ) ) ) ) ( +g ` A ) ( 2 ( .g ` A ) B ) ) e. ( Base ` A ) ) $=
    ( cgrp wcel cbs cfv wa cz cminusg c0g cplusg co cmg c2 id simpld eqid simprd grpinvcld simpr grpidcld gwcl gwmulcl 2z a1i ) AEFZBAGHZFZIZCUIFZIZDJFZIZABAKHZHZDCALHZAMHZNZAOHZNZUSNPBVANUOUHUJUOUKULUOUMUNUOQZRZRZRZUOAUQVBVFUOUIAUPBUISZUPSVFUOUHUJVETZUAUOADUTVFUMUNUBUOACURVFUOUKULVDTUOUIAURVGURSVFUCUDUEUDUOAPBVFPJFUOUFUGVHUEUD $.
$}
