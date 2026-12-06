$( tests/elaborator/case-conditions-as-their-lines-say-them/a-recursion-condition-a-range-implies, elaborated from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j p q r $.
  $d A j p q r $.
  $d B j p q r $.
  tests.elaborator.case-conditions-as-their-lines-say-them.a-recursion-condition-a-range-implies $p |- ( ( ( A e. NN0 /\ B e. ZZ ) /\ B e. ( 1 ... 9 ) ) -> ( ( p e. NN0 |-> ( seq 0 ( ( ( j e. _V |-> if ( 1 <_ B , 0 , ( j + 1 ) ) ) o. 1st ) , ( NN0 X. { 1 } ) ) ` p ) ) ` ( A + 1 ) ) = 0 ) $=
    ( cn0 wcel cz wa c1 c9 cfz co vq cv cvv cle wbr cc0 caddc cif cmpt c1st ccom csn cxp cseq cfv wceq wex nn0ex a1i mptexg syl elisset simpr fveq1d eqid id fveq2d simpl 1nn0 nn0addcld fvex fvmptd3 eqtrd nn0uz 0zd 1ex wf c0ex ovex ifex fmpti algrp1 mpdan vr biidd eqidd oveq1d ifbieq12d cbvmptv jca ifexg elfzle1 iftrue eqeq1d mpbid ex exlimdv mpd ) AEFZBGFZHZBIJKLZFZHZMNZDEDNZCOIBPQZRCNZISLZTZUAZUBUCZEIUDZUEZRUFZUGZUAZUHZMUIZAISLZXIUGZRUHZWPXIOFZXKWPEOFZXOXPWPUJUKDEXHOULUMMXIOUNUMWPXJXNMWPXJXNWPXJHZXLWQUGZRUHXNXQXRWSRAXGUGZISLZTZRXQXRXLXGUGZYAXQXRXMYBXQXLWQXIWPXJUOZUPZXQDXLXHYBEXIOXIUQWRXLUHZWRXLXGYEURUSXQAIXQWPWKWPXJUTZWPWMWKWMWOUTZWMWKWKWKWLUTZWKURZUMZUMZUMZIEFXQVAUKVBYBOFXQXLXGVCUKVDVEXQYBXSXCUGZYAXQWKYBYMUHYLXQIXGOXCAREVFXGUQXQVGIOFXQVHUKOOXCVIXQCOOXBXCXCUQXBOFWTOFWSRXAVJWTISVKVLUKVMUKVNVOXQVPXSWSRVPNZISLZTZYAOXCOCVPOXBYPWTYNUHZWSWSRXARYOYQWSVQYQRVRYQWTYNISYQURVSVTWAYNXSUHZWSWSRYORXTYRWSVQYRRVRYRYNXSISYRURVSVTXSOFXQAXGVCUKXQROFZXTOFZHYAOFXQYSYTYSXQVJUKYTXQXSISVKUKWBWSRXTOOWCUMVDVEVEXQWSYARUHXQWOWSXQWPWOYFWMWOUOUMBIJWDUMWSRXTWEUMVEXQXRXMRYDWFWGWHWIWJ $.
$}
