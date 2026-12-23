$( tests/elaborator/a-named-value-of-a-function/a-named-value-of-a-function, elaborated from tests/elaborator/a-named-value-of-a-function.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  tests.elaborator.a-named-value-of-a-function.a-named-value-of-a-function $p |- ( ( ( A e. NN /\ B : ( 1 ... A ) --> RR ) /\ C e. ( 1 ... A ) ) -> 0 <_ ( ( B ` C ) ^ 2 ) ) $=
    ( cn wcel c1 cfz co cr wf wa vm cv cfv wceq wex cc0 c2 cexp cle wbr cvv fvex a1i elisset syl simpr simpl ffvelcdm syl2anc eqeltrd sqge0 jca oveq1d breqtrd ex exlimdv mpd ) ADEZFAGHZIBJZKZCUTEZKZLMZCBNZOZLPZQVFRSHZTUAZVDVFUBEZVHVKVDCBUCUDLVFUBUEUFVDVGVJLVDVGVJVDVGKZQVERSHZVITVLVEIEZQVMTUAVLVEVFIVDVGUGZVLVAVCVFIEZVLVDVAVDVGUHZVDVBVAVBVCUHZUSVAUGZUFZUFZVLVDVCVQVBVCUGZUFZUTICBUIZUJZUKZVEULUFVLVEVFRSVLVGVNKVGVLVGVNVOWFUMVGVNUHUFUNUOUPUQUR $.
$}
