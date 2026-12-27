$( tests/elaborator/a-condition-written-greater/a-condition-written-greater-cited, elaborated from tests/elaborator/a-condition-written-greater.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ tests/elaborator/a-condition-written-greater/a-condition-written-greater.mm $]

${
  $d j k m s t u x $.
  $d A j k m s t u x $.
  $d B j k m s t u x $.
  tests.elaborator.a-condition-written-greater.a-condition-written-greater-cited $p |- ( ( ( ( A e. NN /\ B e. ZZ ) /\ A. s e. ( 1 ... A ) A. t e. ( 1 ... A ) ( if ( A < ( 2 x. ( ( B x. s ) mod A ) ) , ( A - ( ( B x. s ) mod A ) ) , ( ( B x. s ) mod A ) ) = if ( A < ( 2 x. ( ( B x. t ) mod A ) ) , ( A - ( ( B x. t ) mod A ) ) , ( ( B x. t ) mod A ) ) -> s = t ) ) /\ ( x e. ( 1 ... A ) |-> if ( A < ( 2 x. ( ( B x. x ) mod A ) ) , ( A - ( ( B x. x ) mod A ) ) , ( ( B x. x ) mod A ) ) ) : ( 1 ... A ) --> ( 1 ... A ) ) -> ( x e. ( 1 ... A ) |-> if ( A < ( 2 x. ( ( B x. x ) mod A ) ) , ( A - ( ( B x. x ) mod A ) ) , ( ( B x. x ) mod A ) ) ) : ( 1 ... A ) -1-1-> ( 1 ... A ) ) $=
    ( cn wcel cz wa c2 cv cmul co cmo clt wbr cmin cif wceq wi c1 cfz wral cmpt wf vk vm wex wf1 cvv ovex a1i mptexg syl elisset vu simpl id simpr jca tests.elaborator.a-condition-written-greater.a-condition-written-greater wb vj oveq2d oveq1d breq2d ifbieq12d cbvmptv gf1eq1i bitr4i mpbid f1eq1 bicomd bitrd ex exlimdv mpd ) CFGZDHGZIZCJDEKZLMZCNMZLMZOPZCWCQMZWCRZCJDBKZLMZCNMZLMZOPZCWJQMZWJRZSZWAWHSZTZBUACUBMZUCZEWRUCZIZWRWRAWRCJDAKZLMZCNMZLMZOPZCXDQMZXDRZUDZUEZIZUFKZUGWRCJDUGKZLMZCNMZLMZOPZCXOQMZXORZUDZSZUFUHZWRWRXIUIZXKXTUJGZYBXKWRUJGZYDYEXKUACUBUKULUGWRXSUJUMUNUFXTUJUOUNXKYAYCUFXKYAYCXKYAIZWRWRXLUIZYCYFWRWRUPWRCJDUPKZLMZCNMZLMZOPZCYJQMZYJRZUDZUIZYGYFYCYPYFXKYCYFXAXJYFVTWTYFVRVSYFXKVRXKYAUQZXKXAVRXAXJUQZXAVTVRVTWTUQZVTVRVRVRVSUQVRURUNUNUNUNYFXKVSYQXKXAVSYRXAVTVSYSVRVSUSUNUNUNUTYFXKWTYQXKXAWTYRVTWTUSUNUNUTYFXKXJYQXAXJUSUNUTABCDEVAUNYCYPVBYFYCWRWRVCWRCJDVCKZLMZCNMZLMZOPZCUUBQMZUUBRZUDZUIZYPWRWRXIUUGAVCWRXHUUFXBYTSZXFUUDXGXDUUEUUBUUIXEUUCCOUUIXDUUBJLUUIXCUUACNUUIXBYTDLUUIURZVDZVEZVDZVFZUUIXDUUBCQUULVDZUULVGZVHZVIZWRWRYOUUGUPVCWRYNUUFYHYTSZYLUUDYMYJUUEUUBUUSYKUUCCOUUSYJUUBJLUUSYIUUACNUUSYHYTDLUUSURZVDZVEZVDZVFZUUSYJUUBCQUVBVDZUVBVGZVHZVIZVJULVKYFYPWRWRXTUIZYGYPUVIVBYFYPUUHUVIUVHWRWRXTUUGUGVCWRXSUUFXMYTSZXQUUDXRXOUUEUUBUVJXPUUCCOUVJXOUUBJLUVJXNUUACNUVJXMYTDLUVJURZVDZVEZVDZVFZUVJXOUUBCQUVMVDZUVMVGZVHZVIZVJULYFYGUVIYFYAYGUVIVBZXKYAUSZWRWRXLXTVLZUNZVMVNVKYFYGUVIYCUWCUVIYCVBYFUVIUUHYCUVSUURVJULVNVKVOVPVQ $.
$}
