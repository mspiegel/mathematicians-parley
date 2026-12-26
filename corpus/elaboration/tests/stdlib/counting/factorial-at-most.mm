$( tests/stdlib/counting/factorial-at-most, elaborated from tests/stdlib/counting.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.counting.factorial-at-most $p |- ( ( ( A e. NN0 /\ B e. NN0 ) /\ A <_ B ) -> ( ! ` A ) <_ ( ! ` B ) ) $=
    ( cn0 wcel wa cle wbr w3a cfa cfv simpl id syl simpr 3jca facwordi ) ACDZBCDZEZABFGZEZQRTHAIJBIJFGUAQRTUASQSTKZSQQQRKQLMMUASRUBQRNMSTNOABPM $.
$}
