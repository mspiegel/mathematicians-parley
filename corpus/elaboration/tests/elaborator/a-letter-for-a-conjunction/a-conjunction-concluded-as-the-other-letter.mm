$( tests/elaborator/a-letter-for-a-conjunction/a-conjunction-concluded-as-the-other-letter, elaborated from tests/elaborator/a-letter-for-a-conjunction.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-letter-for-a-conjunction.a-conjunction-concluded-as-the-other-letter $p |- ( ( ( A e. RR /\ ( ( 0 <_ A /\ A < 1 ) <-> A = 0 ) ) /\ A = 0 ) -> ( 0 <_ A /\ A < 1 ) ) $=
    ( cr wcel cc0 cle wbr c1 clt wa wceq wb simpr simpl syl mpbird ) ABCZDAEFZAGHFZIZADJZKZIZTIZSTUBTLUCUBUAUBTMPUALNO $.
$}
