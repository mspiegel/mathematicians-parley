$( tests/elaborator/a-range-end-a-defined-name/values-of-a-function-to-an-odd-end, elaborated from tests/elaborator/a-range-end-a-defined-name.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.elaborator.a-range-end-a-defined-name.values-of-a-function-to-an-odd-end $p |- ( ( A e. NN0 /\ B : ( 0 ... ( ( 2 x. A ) + 1 ) ) --> CC ) -> A. k e. ( 0 ... ( ( 2 x. A ) + 1 ) ) ( B ` k ) e. CC ) $=
    ( cn0 wcel cc0 c2 cmul co c1 caddc cfz cc wf wa cv cfv simpl simpr syl ffvelcdm syl2anc ralrimiva ) ADEZFGAHIZJKIZLIZMBNZOZCPZBQZMEZCUGUIUJUGEZOZUHUMULUNUIUHUIUMRUDUHSTUIUMSUGMUJBUAUBUC $.
$}
