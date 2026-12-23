$( tests/elaborator/let-be-the/a-value-named-in-words, elaborated from tests/elaborator/let-be-the.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  tests.elaborator.let-be-the.a-value-named-in-words $p |- ( ( A e. ~P RR /\ B : A --> RR ) -> dom B = A ) $=
    ( cr cpw wcel wf wa vm cv cdm wceq wex cvv simpr simpl id syl elex fex syl2anc dmexg elisset fdm eqtrd eqeq1d mpbid ex exlimdv mpd ) ACDZEZACBFZGZHIZBJZKZHLZUOAKZUMUOMEZUQUMBMEZUSUMULAMEZUTUKULNZUMUKVAUMUKUKUKULOUKPQAUJRQACMBSTBMUAQHUOMUBQUMUPURHUMUPURUMUPGZUNAKURVCUNUOAUMUPNZVCULURVCUMULUMUPOVBQACBUCQUDVCUNUOAVDUEUFUGUHUI $.
$}
