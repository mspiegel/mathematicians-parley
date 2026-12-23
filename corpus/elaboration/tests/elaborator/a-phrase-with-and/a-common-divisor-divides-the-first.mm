$( tests/elaborator/a-phrase-with-and/a-common-divisor-divides-the-first, elaborated from tests/elaborator/a-phrase-with-and.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-phrase-with-and.a-common-divisor-divides-the-first $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ C e. ZZ ) /\ ( ( ( C e. ZZ /\ C || A ) /\ C || B ) /\ 0 < C ) ) -> C || A ) $=
    ( cz wcel wa cdvds wbr cc0 clt simpr simpld wb biid a1i mpbid simprd ) ADEZBDEZFZCDEZFZUACAGHZFZCBGHZFZICJHZFZFZUAUCUIUDUEUIUFUFUIUFUGUBUHKLUFUFMUIUFNOPLQ $.
$}
