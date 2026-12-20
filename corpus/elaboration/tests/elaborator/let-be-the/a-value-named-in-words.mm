$( tests/elaborator/let-be-the/a-value-named-in-words, elaborated from tests/elaborator/let-be-the.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  tests.elaborator.let-be-the.a-value-named-in-words $p |- ( ( A e. ~P RR /\ B : A --> RR ) -> dom B = A ) $=
    ( cr cpw wcel wf wa vm cv cdm wceq wex cvv simpr simpl id syl elex fex syl2anc dmexg elisset fdm eqtrd eqeq1d mpbid ex exlimdv mpd ) ACDZEZACBFZGZHIZBJZKZHLZUOAKZUMUOMEZUQUMBMEZUSUMULAMEZUTUKULNZUMUKVAUMUKUKUKULOUKPQAUJRQACMBSTBMUAQHUOMUBQUMUPURHUMUPURUMUPGZUNAKURVCUNUOAUMUPNZVCULURVCUMULUMUPOVBQACBUCQUDVCUNUOAVDUEUFUGUHUI $.
$}
