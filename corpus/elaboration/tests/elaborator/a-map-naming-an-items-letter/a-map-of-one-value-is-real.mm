$( tests/elaborator/a-map-naming-an-items-letter/a-map-of-one-value-is-real, elaborated from tests/elaborator/a-map-naming-an-items-letter.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m x $.
  $d A m x $.
  $d B m x $.
  tests.elaborator.a-map-naming-an-items-letter.a-map-of-one-value-is-real $p |- ( ( A e. ~P RR /\ B e. RR ) -> A. x e. A ( ( x e. A |-> B ) ` x ) e. RR ) $=
    ( cr cpw wcel wa cv cmpt cfv simpl simpr syl vm wceq eqid a1i cbvmptv fveq1d cvv elex fvmptd3 eqtrd eqcomd eleq1d mpbid ralrimiva ) BDEZFZCDFZGZAHZABCIZJZDFZABUKULBFZGZUJUOUQUKUJUKUPKZUIUJLZMUQCUNDUQUNCUQUNULNBCIZJCUQULUMUTUMUTOUQANBCCCCOZULNHZOCPZQRQSUQNULCCBUTTUTPVAVBULOVCQUKUPLUQUKCTFZURUKUJVDUSCDUAMMUBUCUDUEUFUG $.
$}
