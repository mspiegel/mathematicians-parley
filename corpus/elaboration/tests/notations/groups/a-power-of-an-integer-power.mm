$( tests/notations/groups/a-power-of-an-integer-power, elaborated from tests/notations/groups.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.notations.groups.a-power-of-an-integer-power $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ZZ ) -> ( -u 1 ( .g ` A ) ( C ( .g ` A ) B ) ) = ( ( invg ` A ) ` ( C ( .g ` A ) B ) ) ) $=
    ( cgrp wcel cbs cfv wa cz cmg co c1 cneg cminusg wceq simpl id syl w3a simpr 3jca eqid mulgcl jca mulgm1 ) ADEZBAFGZEZHZCIEZHZUFCBAJGZKZUGEZHLMUMULKUMANGZGOUKUFUNUKUIUFUIUJPZUIUFUFUFUHPZUFQZRZRZUKUFUJUHSUNUKUFUJUHUTUIUJTUKUIUHUPUFUHTRUAUGULACBUGUBZULUBZUCRUDUGULAUOUMVAVBUOUBUER $.
$}
