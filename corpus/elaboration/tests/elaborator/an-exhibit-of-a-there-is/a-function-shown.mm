$( tests/elaborator/an-exhibit-of-a-there-is/a-function-shown, elaborated from tests/elaborator/an-exhibit-of-a-there-is.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d f g $.
  $d A f g $.
  $d B f g $.
  tests.elaborator.an-exhibit-of-a-there-is.a-function-shown $p |- ( ( ( A e. ~P ZZ /\ B : A --> ZZ ) /\ E. g e. A ( B ` g ) = 5 ) -> E. f e. ( ZZ ^m A ) E. g e. A ( f ` g ) = 5 ) $=
    ( cz cpw wcel wf wa cv cfv c5 wceq wrex cmap co simpl simpr syl cvv wb zex a1i id elex jca elmapg mpbird fveq1d eqeq1d rexbidva rspcev ) AEFZGZAEBHZIZDJZBKZLMZDANZIZBEAOPZGZUTIUQCJZKZLMZDANZCVBNVAVCUTVAVCUOVAUPUOUPUTQZUNUORSVAETGZATGZIVCUOUAVAVIVJVIVAUBUCVAUNVJVAUPUNVHUPUNUNUNUOQUNUDSSAUMUESUFEABTTUGSUHUPUTRUFVGUTCBVBVDBMZVFUSDAVKUQAGZIZVEURLVMUQVDBVMVKVKVKVLQVKUDSUIUJUKULS $.
$}
