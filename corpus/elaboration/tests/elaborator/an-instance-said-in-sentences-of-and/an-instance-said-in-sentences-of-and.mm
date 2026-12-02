$( tests/elaborator/an-instance-said-in-sentences-of-and/an-instance-said-in-sentences-of-and, elaborated from tests/elaborator/an-instance-said-in-sentences-of-and.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  tests.elaborator.an-instance-said-in-sentences-of-and.an-instance-said-in-sentences-of-and $p |- ( ( A e. NN /\ A. k e. NN ( ( 1 <_ k /\ 2 <_ ( k + 1 ) ) /\ 3 <_ ( k + 2 ) ) ) -> ( ( 1 <_ A /\ 2 <_ ( A + 1 ) ) /\ 3 <_ ( A + 2 ) ) ) $=
    ( cn wcel c1 cv cle wbr c2 caddc co wa c3 wral simpr wi simpl id syl wceq breq2d oveq1d anbi12d rspcv mpd ) ACDZEBFZGHZIUGEJKZGHZLZMUGIJKZGHZLZBCNZLZUOEAGHZIAEJKZGHZLZMAIJKZGHZLZUFUOOUPUFUOVCPUPUFUFUFUOQUFRSUNVCBACUGATZUKUTUMVBVDUHUQUJUSVDUGAEGVDRZUAVDUIURIGVDUGAEJVEUBUAUCVDULVAMGVDUGAIJVEUBUAUCUDSUE $.
$}
