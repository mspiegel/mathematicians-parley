$( tests/elaborator/a-group-named-by-a-rule/elements-with-an-inverse-in-a-set, elaborated from tests/elaborator/a-group-named-by-a-rule.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m t x $.
  $d A m t x $.
  $d B m t x $.
  tests.elaborator.a-group-named-by-a-rule.elements-with-an-inverse-in-a-set $p |- ( ( A e. Grp /\ B e. ~P ( Base ` A ) ) -> { x e. ( Base ` A ) | ( ( invg ` A ) ` x ) e. B } C_ ( Base ` A ) ) $=
    ( cgrp wcel cbs cfv cpw wa vt cv cminusg crab wss ssrab2 a1i wb vm wceq id fveq2d eleq1d cbvrabv sseq1i bitr4i mpbid ) BDEZCBFGZHZEZIZJKZBLGZGZCEZJUHMZUHNZAKZUMGZCEZAUHMZUHNZUQUKUOJUHOPUQVBQUKUQRKZUMGZCEZRUHMZUHNVBUPVFUHUOVEJRUHULVCSZUNVDCVGULVCUMVGTUAUBUCUDVAVFUHUTVEARUHURVCSZUSVDCVHURVCUMVHTUAUBUCUDUEPUF $.
$}
