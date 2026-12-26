$( tests/elaborator/a-phrase-of-two-parts-as-one-condition/obtained-whole, elaborated from tests/elaborator/a-phrase-of-two-parts-as-one-condition.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d g h m s $.
  $d A g h m s $.
  tests.elaborator.a-phrase-of-two-parts-as-one-condition.obtained-whole $p |- ( ( ( A e. RR /\ E. h e. ( RR ^m RR ) ( ( ( h ` 0 ) = 0 /\ ( h ` 1 ) = A ) /\ A. s e. RR ( h ` s ) <_ A ) ) /\ A. g e. ( RR ^m RR ) ( ( ( ( g ` 0 ) = 0 /\ ( g ` 1 ) = A ) /\ A. s e. RR ( g ` s ) <_ A ) -> ( ( g ` 1 ) x. ( g ` 1 ) ) < 3 ) ) -> E. h e. ( RR ^m RR ) ( ( h ` 1 ) x. ( h ` 1 ) ) < 3 ) $=
    ( cr wcel cc0 cv cfv wceq c1 wa cle wbr wral cmap co wrex cmul c3 clt wi vm simpl simpr syl wb id fveq1d eqeq1d anbi12d breq1d ralbidva cbvrexvw a1i mpbid wf elmapi cvv reex jca elmapg mpbird oveq12d imbi12d rspcv mpd rspcev ex rexlimdva ) AEFZGCHZIZGJZKVLIZAJZLZDHZVLIZAMNZDEOZLZCEEPQZRZLZGBHZIZGJZKWFIZAJZLZVRWFIZAMNZDEOZLZWIWISQZTUANZUBZBWCOZLZGUCHZIZGJZKXAIZAJZLZVRXAIZAMNZDEOZLZUCWCRZVOVOSQZTUANZCWCRZWTWDXKWTWEWDWEWSUDVKWDUEUFWDXKUGWTWBXJCUCWCVLXAJZVQXFWAXIXOVNXCVPXEXOVMXBGXOGVLXAXOUHZUIUJXOVOXDAXOKVLXAXPUIZUJUKXOVTXHDEXOVREFZLZVSXGAMXSVRVLXAXSXOXOXOXRUDXPUFUIULUMUKUNUOUPWTXJXNUCWCWTXAWCFZLZXJXNYAXJLZXTXDXDSQZTUANZLXNYBXTYDYBXTEEXAUQZYBXTYEYBYAXTYAXJUDZWTXTUEZUFZXAEEURZUFZYBEUSFZYKLZXTYEUGZYBYKYKYKYBUTUOZYNVAZEEXAUSUSVBZUFZVCZYBXJYDYAXJUEYBWSXJYDUBZYBYAWSYFYAWTWSWTXTUDWEWSUEUFUFYBXTWSYSUBYRWRYSBXAWCWFXAJZWOXJWQYDYTWKXFWNXIYTWHXCWJXEYTWGXBGYTGWFXAYTUHZUIUJYTWIXDAYTKWFXAUUAUIZUJUKYTWMXHDEYTXRLZWLXGAMUUCVRWFXAUUCYTYTYTXRUDUUAUFUIULUMUKYTWPYCTUAYTWIXDWIXDSUUBUUBVDULVEVFUFVGVGVAXMYDCXAWCXOXLYCTUAXOVOXDVOXDSXQXQVDULVHUFVIVJVG $.
$}
