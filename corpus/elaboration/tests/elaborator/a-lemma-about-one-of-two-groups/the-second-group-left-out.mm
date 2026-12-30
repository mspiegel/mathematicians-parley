$( tests/elaborator/a-lemma-about-one-of-two-groups/the-second-group-left-out, elaborated from tests/elaborator/a-lemma-about-one-of-two-groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.a-lemma-about-one-of-two-groups.the-second-group-left-out $p |- ( ( ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. Grp ) /\ D e. ( Base ` C ) ) /\ ( D ( +g ` C ) D ) = ( 0g ` C ) ) -> ( B ( +g ` A ) ( 0g ` A ) ) = B ) $=
    ( cgrp wcel cbs cfv wa cplusg co c0g wceq c1 cmg id simpld simprd gwone eqidd oveq12d cz 1z a1i gwmulcl gwid2 eqtrd eqtr4d ) AEFZBAGHZFZIZCEFZIZDCGHZFZIZDDCJHZKZCLHZMZIZBALHZAJHZKZNBAOHZKZBVBVEVGVCVDKVGVBBVGVCVCVDVBABVBUIUKVBULUMVBUNUPVBUQVAVBPZQZQZQZRZSZVBVCTUAVBAVGVBUIUKVKQZVBANBVNNUBFVBUCUDVLUEUFUGVMUH $.
$}
