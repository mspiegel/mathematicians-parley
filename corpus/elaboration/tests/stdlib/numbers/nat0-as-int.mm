$( tests/stdlib/numbers/nat0-as-int, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.nat0-as-int $p |- ( A e. RR -> ( A e. NN0 <-> ( A e. ZZ /\ 0 <_ A ) ) ) $=
    ( cn0 wcel cz cc0 cle wbr wa wb cr elnn0z a1i ) ABCADCEAFGHIAJCAKL $.
$}
