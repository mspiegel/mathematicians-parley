$( tests/elaborator/integral/integral-of-a-named-function, elaborated from tests/elaborator/integral.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d i j k m n p q t x $.
  $d A i j k m n p q t x $.
  $d B i j k m n p q t x $.
  $d C i j k m n p q t x $.
  tests.elaborator.integral.integral-of-a-named-function $p |- ( ( ( A e. RR /\ B e. RR ) /\ C : RR --> RR ) -> ( iota_ p e. RR A. i e. RR ( 0 < i -> E. j e. RR ( ( 0 < j /\ ( A [,] B ) C_ dom C ) /\ A. n e. NN A. x e. ( ( A [,] B ) ^m ( 0 ... n ) ) A. t e. ( ( A [,] B ) ^m ( 1 ... n ) ) ( ( ( ( ( x ` 0 ) = A /\ ( x ` n ) = B ) /\ A. k e. ( 1 ... n ) ( 0 <_ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) /\ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) < j ) ) /\ A. m e. ( 1 ... n ) ( ( x ` ( m - 1 ) ) <_ ( t ` m ) /\ ( t ` m ) <_ ( x ` m ) ) ) -> ( abs ` ( sum_ m e. ( 1 ... n ) ( ( C ` ( t ` m ) ) x. ( ( x ` m ) - ( x ` ( m - 1 ) ) ) ) - p ) ) < i ) ) ) ) = ( iota_ p e. RR A. i e. RR ( 0 < i -> E. j e. RR ( ( 0 < j /\ ( A [,] B ) C_ dom C ) /\ A. n e. NN A. x e. ( ( A [,] B ) ^m ( 0 ... n ) ) A. t e. ( ( A [,] B ) ^m ( 1 ... n ) ) ( ( ( ( ( x ` 0 ) = A /\ ( x ` n ) = B ) /\ A. k e. ( 1 ... n ) ( 0 <_ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) /\ ( ( x ` k ) - ( x ` ( k - 1 ) ) ) < j ) ) /\ A. m e. ( 1 ... n ) ( ( x ` ( m - 1 ) ) <_ ( t ` m ) /\ ( t ` m ) <_ ( x ` m ) ) ) -> ( abs ` ( sum_ m e. ( 1 ... n ) ( ( C ` ( t ` m ) ) x. ( ( x ` m ) - ( x ` ( m - 1 ) ) ) ) - p ) ) < i ) ) ) ) ) $=
    ( cr wcel wa wf vq cv cc0 clt wbr cicc co cdm wss cfv wceq c1 cmin cle cfz wral cmul csu cabs wi cmap cn wrex crio wex cvv riotaex a1i elisset syl simpr eqeq1d mpbid ex exlimdv mpd ) CLMZDLMZNZLLEOZNZPQZRFQZSTZRGQZSTZCDUAUBZEUCZUDZNZRAQZUEZCUFZJQZWFUEZDUFZNZRHQZWFUEZWMUGUHUBZWFUEZUHUBZUITZWQVTSTZNZHUGWIUJUBZUKZNZIQZUGUHUBZWFUEZXDBQZUEZUITZXHXDWFUEZUITZNZIXAUKZNZXAXHEUEZXJXFUHUBZULUBZIUMZKQZUHUBZUNUEZVRSTZUOZBWBXAUPUBZUKZAWBRWIUJUBZUPUBZUKZJUQUKZNZGLURZUOZFLUKZKLUSZUFZPUTZYNYNUFZVPYNVAMZYPYRVPYMKLVBVCPYNVAVDVEVPYOYQPVPYOYQVPYONZYOYQVPYOVFZYSVQYNYNYTVGVHVIVJVK $.
$}
