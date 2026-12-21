$( tests/elaborator/an-instantiation-beside-a-subset/an-instantiation-beside-a-subset, elaborated from tests/elaborator/an-instantiation-beside-a-subset.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A x $.
  $d B x $.
  $d C x $.
  $d D x $.
  $d E x $.
  tests.elaborator.an-instantiation-beside-a-subset.an-instantiation-beside-a-subset $p |- ( ( ( ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. RR ) /\ D e. RR ) /\ E e. RR ) /\ ( ( ( ( C - D ) (,) ( C + D ) ) \ { C } ) C_ dom B /\ A. x e. RR ( ( 0 < ( abs ` ( x - C ) ) /\ ( abs ` ( x - C ) ) < D ) -> ( abs ` ( ( B ` x ) - C ) ) < 1 ) ) ) /\ ( 0 < ( abs ` ( E - C ) ) /\ ( abs ` ( E - C ) ) < D ) ) -> ( abs ` ( ( B ` E ) - C ) ) < 1 ) $=
    ( cr cpw wcel wf wa cmin co caddc cioo csn cdif cdm wss cc0 cv cabs cfv clt wbr c1 wi wral simpr simpl syl wceq id oveq1d fveq2d breq2d breq1d anbi12d imbi12d rspcv mpd ) BGHZIZBGCJZKZDGIZKZEGIZKZFGIZKZDELMZDENMZOMZDPZQZCRZSZTAUAZDLMZUBUCZUDUEZWAEUDUEZKZVSCUCZDLMZUBUCZUFUDUEZUGZAGUHZKZKZTFDLMZUBUCZUDUEZWNEUDUEZKZKZWQFCUCZDLMZUBUCZUFUDUEZWLWQUIWRWJWQXBUGZWRWKWJWRWLWKWLWQUJZVKWKUIUKVRWJUIUKWRVJWJXCUGWRWLVJXDWLVKVJVKWKUJVIVJUIUKUKWIXCAFGVSFULZWDWQWHXBXEWBWOWCWPXEWAWNTUDXEVTWMUBXEVSFDLXEUMZUNZUOZUPXEWAWNEUDXHUQURXEWGXAUFUDXEWFWTUBXEWEWSDLXEVSFCXFUOUNUOUQUSUTUKVAVA $.
$}
