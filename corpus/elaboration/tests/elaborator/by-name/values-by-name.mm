$( tests/elaborator/by-name/values-by-name, elaborated from tests/elaborator/by-name.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m x y $.
  $d A m x y $.
  $d B m x y $.
  tests.elaborator.by-name.values-by-name $p |- ( ( ( ( A e. ZZ /\ B e. ZZ ) /\ B = ( A x. 2 ) ) /\ A. x e. ZZ A. y e. ZZ ( x + y ) e. ZZ ) -> ( A || B /\ ( A + 1 ) e. ZZ ) ) $=
    ( cz wcel wa c2 cmul co wceq cv caddc wral cdvds wbr c1 vm wrex 2z a1i simpl simpr syl wb eqcom mpbid jca id oveq2d eqeq1d rspcev divides cc zcn mulcomd rexbidva bitrd mpbird wi oveq1d eleq1d ralbidva rspcv mpd 1z ) CEFZDEFZGZDCHIJZKZGZALZBLZMJZEFZBENZAENZGZCDOPZCQMJZEFZVSVTCRLZIJZDKZRESZVSHEFZVJDKZGWFVSWGWHWGVSTUAVSVKWHVSVLVKVLVRUBZVIVKUCUDVKWHUEVSDVJUFUAUGUHWEWHRHEWCHKZWDVJDWJWCHCIWJUIUJUKULUDVSVTWCCIJZDKZRESZWFVSVIVTWMUEVSVGVHVSVLVGWIVLVIVGVIVKUBZVIVGVGVGVHUBZVGUIZUDZUDZUDZVSVLVHWIVLVIVHWNVGVHUCUDUDUHRCDUMUDVSWLWEREVSWCEFZGZWKWDDXAWCCXAWTWCUNFVSWTUCWCUOUDXAVGCUNFXAVSVGVSWTUBWSUDCUOUDUPUKUQURUSVSCVNMJZEFZBENZWBVSVRXDVLVRUCVSVGVRXDUTWSVQXDACEVMCKZVPXCBEXEVNEFZGZVOXBEXGVMCVNMXGXEXEXEXFUBXEUIUDVAVBVCVDUDVEVSQEFZXDWBUTXHVSVFUAXCWBBQEVNQKZXBWAEXIVNQCMXIUIUJVBVDUDVEUH $.
$}
