$( tests/elaborator/matrix-membership/a-matrix-by-cases, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d j m $.
  $d A j m $.
  $d B j m $.
  $d C j m $.
  tests.elaborator.matrix-membership.a-matrix-by-cases $p |- ( ( ( A e. NN /\ B : ( 0 ... ( A - 1 ) ) --> ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ZZ ) -> if ( C e. ( 0 ... ( A - 1 ) ) , ( B ` C ) , ( ( ( 1 ... A ) X. ( 1 ... A ) ) X. { 0 } ) ) e. ( CC ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) $=
    ( cn wcel cc0 c1 cmin co cfz cc cxp cmap wf wa cz vj cv vm cfv csn cif cmpt wceq wex cvv zex a1i mptexg syl elisset simpl simpr id simprd ffvelcdm syl2anc wn cfn fzfid xpfi gmczerocl ifclda eqid eleq1d fveq2d eqidd ifbieq12d fvex ovex jca xpexg snex ifexg fvmptd3 eqcomd fveq1d bicomd bitrd mpbid ex exlimdv mpd ) ADEZFAGHIZJIZKGAJIZWGLZMIZBNZOZCPEZOZQRZSPSRZWFEZWOBTZWHFUAZLZUBZUCZUDZQUEZCWFEZCBTZWSUBZWIEZWMXAUFEZXCWMPUFEZXHXIWMUGUHSPWTUFUIUJQXAUFUKUJWMXBXGQWMXBXGWMXBOZCWNTZWIEZXGXJXGXLXJXDXEWSWIXJXDOZWJXDXEWIEXMXJWJXJXDULXJWMWJWMXBULZWMWKWJWKWLULWDWJUMUJUJUJXMXJXDXMUNUOWFWICBUPUQXJXDURZOZWHXPWGUSEZXQWHUSEXPGAUTZXRWGWGVAUQVBVCXJXGCXATZWIEZXLXJXFXSWIXJXSXFXJSCWTXFPXAUFXAVDZWOCUDZWPXDWQWSXEWSYBWOCWFYBUNZVEZYBWOCBYCVFZYBWSVGZVHZXJWMWLXNWKWLUMZUJZXJXEUFEZWSUFEZOZXFUFEZXJYJYKYJXJCBVIZUHZXJWHUFEZWRUFEZOZYKXJYPYQXJWGUFEZYSOZYPXJYSYSYSXJGAJVJZUHZUUBVKZWGWGUFUFVLZUJZYQXJFVMZUHZVKZWHWRUFUFVLZUJZVKZXDXEWSUFUFVNZUJZVOZVPVEXJXLXTXJXKXSWIXJCWNXAWMXBUMZVQZVEZVRVSVTXJXLXTXGUUQXJXSXFWIUUNVEVSVTWAWBWC $.
$}
