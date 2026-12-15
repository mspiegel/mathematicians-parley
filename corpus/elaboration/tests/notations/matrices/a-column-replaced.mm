$( tests/notations/matrices/a-column-replaced, elaborated from tests/notations/matrices.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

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
