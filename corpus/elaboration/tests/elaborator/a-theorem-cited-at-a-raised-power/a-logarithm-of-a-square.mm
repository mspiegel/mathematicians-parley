$( tests/elaborator/a-theorem-cited-at-a-raised-power/a-logarithm-of-a-square, elaborated from tests/elaborator/a-theorem-cited-at-a-raised-power.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-theorem-cited-at-a-raised-power.a-logarithm-of-a-square $p |- ( ( A e. RR /\ 0 < A ) -> ( log ` ( A ^ 2 ) ) = ( 2 x. ( log ` A ) ) ) $=
    ( cr wcel cc0 clt wbr wa crp c2 cz cexp co clog cfv cmul wceq simpl id syl simpr jca wb elrp a1i mpbird 2z relogexp ) ABCZDAEFZGZAHCZIJCZGAIKLMNIAMNOLPUJUKULUJUKUJUJUHUIUJUHUHUHUIQUHRSUHUITUAUKUJUBUJAUCUDUEULUJUFUDUAAIUGS $.
$}
