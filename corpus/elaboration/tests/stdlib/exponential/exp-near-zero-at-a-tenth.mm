$( tests/stdlib/exponential/exp-near-zero-at-a-tenth, elaborated from tests/stdlib/exponential.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/exponential/exp-near-zero.mm $]

${
  tests.stdlib.exponential.exp-near-zero-at-a-tenth $p |- ( ( A e. RR /\ ( abs ` ( A / 5 ) ) <_ ( 1 / 2 ) ) -> ( abs ` ( ( ( exp ` ( A / 5 ) ) - 1 ) - ( A / 5 ) ) ) <_ ( 2 x. ( ( A / 5 ) ^ 2 ) ) ) $=
    ( cr wcel c5 cdiv co cabs cfv c1 c2 cle wbr wa ce cmin cexp cmul simpl id syl 5re a1i cc0 wne 5ne0 redivcld simpr jca stdlib.exponential.exp-near-zero ) ABCZADEFZGHZIJEFZKLZMZUKBCZUNMUKNHIOFUKOFGHJUKJPFQFKLUOUPUNUOADUOUJUJUJUNRUJSTDBCUOUAUBDUCUDUOUEUBUFUJUNUGUHUKUIT $.
$}
