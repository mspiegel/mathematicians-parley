$( tests/notations/matrices/a-column-replaced, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d m u $.
  $d A m u $.
  $d B m u $.
  $d C m u $.
  $d D m u $.
  tests.notations.matrices.a-column-replaced $p |- ( ( ( ( ( A e. NN /\ B e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... A ) ) ) ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... 1 ) ) ) ) /\ D e. ( 1 ... A ) ) /\ ( ( ( 1 ... A ) maDet CCfld ) ` ( ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( ( 1 ... A ) matRepV CCfld ) ( u e. ( 1 ... A ) |-> ( u C 1 ) ) ) ` D ) ) = ( ( ( 1 ... A ) maDet CCfld ) ` B ) ) -> ( ( ( 1 ... A ) maDet CCfld ) ` B ) = ( ( ( 1 ... A ) maDet CCfld ) ` ( ( ( 1r ` ( ( 1 ... A ) Mat RRfld ) ) ( ( 1 ... A ) matRepV CCfld ) ( u e. ( 1 ... A ) |-> ( u C 1 ) ) ) ` D ) ) ) $=
    ( cn wcel cr c1 cfz co cxp cmap wa crefld cmat cur cfv cv cmpt ccnfld cmatrepV cmdat wceq vm wex cvv fvex a1i elisset syl simpl simpr oveq1d fveq1d fveq2d eqeq1d bicomd mpbid wb eqcom eqeq2d ex exlimdv mpd ) BFGZCHIBJKZVGLZMKZGZNZDHVGIIJKZLZMKZGZNZEVGGZNZEVGOPKZQRZAVGASZIDKZTZVGUAUBKZKZRZVGUAUCKZRZCWGRZUDZNZUESZVTUDZUEUFZWIWHUDZWKVTUGGZWNWPWKVSQUHUIUEVTUGUJUKWKWMWOUEWKWMWOWKWMNZWIEWLWCWDKZRZWGRZUDZWOWQWTWIUDZXAWQWJXBWQWKWJWKWMULVRWJUMUKWQXBWJWQWTWHWIWQWSWFWGWQEWRWEWQWLVTWCWDWKWMUMZUNZUOZUPZUQURUSXBXAUTWQWTWIVAUIUSWQWTWHWIXFVBUSVCVDVE $.
$}
