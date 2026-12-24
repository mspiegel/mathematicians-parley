$( tests/elaborator/series-define/a-file-define-inside-a-formula-under-a-limit, elaborated from tests/elaborator/series-define.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d g j k l m n o p q s t $.
  $d A g j k l m n o p q s t $.
  tests.elaborator.series-define.a-file-define-inside-a-formula-under-a-limit $p |- ( ( A e. RR /\ A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( ( j e. NN |-> ( sum_ p e. ( 1 ... j ) ( 1 / p ) / j ) ) ` n ) - A ) ) < k ) ) ) -> A. k e. RR ( 0 < k -> E. m e. NN A. n e. NN ( m <_ n -> ( abs ` ( ( ( j e. NN |-> ( sum_ p e. ( 1 ... j ) ( 1 / p ) / j ) ) ` n ) - A ) ) < k ) ) ) $=
    ( cr wcel cc0 cv clt wbr cle cn c1 cfz co cdiv csu cmpt cfv cmin cabs wi wral wrex wa vt vq vs wceq wex cvv nnex a1i mptexg syl elisset vg vo cn0 vl nn0ex simpl simpr ex exlimdv mpd ) AGHZICJZKLZDJZEJZMLZVMBNOBJZPQZOFJZRQZFSZVORQZTZUAZAUBQZUCUAZVJKLZUDZENUEZDNUFZUDZCGUEZUGZUHJZUINOUIJZPQZOUJJZRQZUJSZTZUKZUHULZWJWKWRUMHZWTWKNUMHZXAXBWKUNUOUINWQUMUPUQUHWRUMURUQWKWSWJUHWKWSWJWKWSUGZUSJZUTVAOUTJZPQZOVBJZRQZVBSZTZUKZUSULZWJXCXJUMHZXLXCVAUMHZXMXNXCVCUOUTVAXIUMUPUQUSXJUMURUQXCXKWJUSXCXKWJXCXKUGXCWJXCXKVDXCWKWJWKWSVDVIWJVEUQUQVFVGVHVFVGVH $.
$}
