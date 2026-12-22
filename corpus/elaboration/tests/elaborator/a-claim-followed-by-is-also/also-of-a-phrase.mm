$( tests/elaborator/a-claim-followed-by-is-also/also-of-a-phrase, elaborated from tests/elaborator/a-claim-followed-by-is-also.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j k m $.
  $d A j k m $.
  tests.elaborator.a-claim-followed-by-is-also.also-of-a-phrase $p |- ( ( A e. ZZ /\ E. m e. ZZ ( ( m e. NN /\ E. k e. NN m = ( ( 2 x. k ) ^ 2 ) ) /\ A < m ) ) -> E. m e. ZZ ( ( m e. NN /\ E. k e. NN m = ( ( 2 x. k ) ^ 2 ) ) /\ A < m ) ) $=
    ( cz wcel cv cn c2 cmul co cexp wceq wrex wa clt wbr vj simpr wb id eleq1d simpl syl eqeq1d rexbidva anbi12d breq2d cbvrexvw a1i mpbid jca rspcev ex rexlimdva mpd ) ADEZCFZGEZUQHBFZIJZHKJZLZBGMZNZAUQOPZNZCDMZNZQFZGEZVIVALZBGMZNZAVIOPZNZQDMZVGVHVGVPUPVGRVGVPSVHVFVOCQDUQVILZVDVMVEVNVQURVJVCVLVQUQVIGVQTZUAZVQVBVKBGVQUSGEZNZUQVIVAWAVQVQVQVTUBZVRUCZUDZUEZUFZVQUQVIAOVRUGZUFZUHUIUJVHVOVGQDVHVIDEZNZVOVGWJVONZWIVONVGWKWIVOWKWJWIWJVOUBVHWIRUCWKVMVNWKVOVMWJVORZVMVNUBUCWKVOVNWLVMVNRUCUKUKVFVOCVIDWHULUCUMUNUO $.
$}
