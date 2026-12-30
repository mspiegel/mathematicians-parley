$( tests/elaborator/an-and-from-separate-lines/four-parts-from-four-lines, elaborated from tests/elaborator/an-and-from-separate-lines.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ tests/elaborator/an-and-from-separate-lines/a-sum-of-four.mm $]

${
  tests.elaborator.an-and-from-separate-lines.four-parts-from-four-lines $p |- ( ( ( ( ( ( ( ( A e. RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ 0 < A ) /\ 0 < B ) /\ 0 < C ) /\ 0 < D ) -> 0 < ( ( ( A + B ) + C ) + D ) ) $=
    ( cr wcel wa cc0 clt wbr caddc co simpl id syl simpr jca tests.elaborator.an-and-from-separate-lines.a-sum-of-four ) AEFZBEFZGZCEFZGZDEFZGZHAIJZGZHBIJZGZHCIJZGZHDIJZGZUEUFUHGZUJGZULGZGHABKLCKLDKLIJUMUEUPUMUCUDUMUAUBUMSTUMUKSUKULMZUKUISUIUJMZUIUGSUGUHMZUGUESUEUFMZUEUCSUCUDMZUCUASUAUBMZUASSSTMSNOOOOOOOUMUKTUQUKUITURUIUGTUSUGUETUTUEUCTVAUCUATVBSTPOOOOOOQUMUKUBUQUKUIUBURUIUGUBUSUGUEUBUTUEUCUBVAUAUBPOOOOOQUMUKUDUQUKUIUDURUIUGUDUSUGUEUDUTUCUDPOOOOQUMUOULUMUNUJUMUFUHUMUKUFUQUKUIUFURUIUGUFUSUEUFPOOOUMUKUHUQUKUIUHURUGUHPOOQUMUKUJUQUIUJPOQUKULPQQABCDRO $.
$}
