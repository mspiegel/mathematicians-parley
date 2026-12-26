$( tests/elaborator/a-claim-followed-by-is-also/also-of-a-phrase, elaborated from tests/elaborator/a-claim-followed-by-is-also.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m $.
  $d A j k m $.
  tests.elaborator.a-claim-followed-by-is-also.also-of-a-phrase $p |- ( ( A e. ZZ /\ E. m e. ZZ ( ( m e. NN /\ E. k e. NN m = ( ( 2 x. k ) ^ 2 ) ) /\ A < m ) ) -> E. m e. ZZ ( ( m e. NN /\ E. k e. NN m = ( ( 2 x. k ) ^ 2 ) ) /\ A < m ) ) $=
    ( cz wcel cv cn c2 cmul co cexp wceq wrex wa clt wbr vj simpr wb id eleq1d simpl syl eqeq1d rexbidva anbi12d breq2d cbvrexvw a1i mpbid jca rspcev ex rexlimdva mpd ) ADEZCFZGEZUQHBFZIJZHKJZLZBGMZNZAUQOPZNZCDMZNZQFZGEZVIVALZBGMZNZAVIOPZNZQDMZVGVHVGVPUPVGRVGVPSVHVFVOCQDUQVILZVDVMVEVNVQURVJVCVLVQUQVIGVQTZUAZVQVBVKBGVQUSGEZNZUQVIVAWAVQVQVQVTUBZVRUCZUDZUEZUFZVQUQVIAOVRUGZUFZUHUIUJVHVOVGQDVHVIDEZNZVOVGWJVONZWIVONVGWKWIVOWKWJWIWJVOUBVHWIRUCWKVMVNWKVOVMWJVORZVMVNUBUCWKVOVNWLVMVNRUCUKUKVFVOCVIDWHULUCUMUNUO $.
$}
