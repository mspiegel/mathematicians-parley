$( tests/elaborator/an-identity-on-a-required-number/an-identity-on-a-required-number, elaborated from tests/elaborator/an-identity-on-a-required-number.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-identity-on-a-required-number.an-identity-on-a-required-number $p |- ( ( A : ZZ --> NN /\ B e. ZZ ) -> ( ( A ` B ) x. ( A ` B ) ) = ( 1 x. ( ( A ` B ) x. ( A ` B ) ) ) ) $=
    ( cz cn wf wcel wa cfv cmul co c1 wceq c2 cexp cc cr simpl id syl simpr ffvelcdm syl2anc nnre recn exp1 eqcomd cn0 1nn0 a1i expcld mullid eqtrd oveq12d ax-1cn jca mul4 mulridi eqidd caddc expadd syl3anc 1p1e2 oveq2d eqtr4d mulcld eqeq2d mpbird ) CDAEZBCFZGZBAHZVKIJZKVLIJZLVLVLLVJVLKVKMNJZIJZVLVJVLKVKKNJZIJZVQIJZVOVJVKVQVKVQIVJVKVPVQVJVPVKVJVKOFZVPVKLZVJVKPFZVSVJVKDFZWAVJVHVIWBVJVHVHVHVIQZVHRZSZVHVITZCDBAUAZUBZVKUCZSZVKUDZSZVKUEZSZUFZVJVQVPVJVPOFZVQVPLZVJVKKWLKUGFZVJUHUIZUJZVPUKZSZUFZULZXDUMZVJVRKKIJZVPVPIJZIJZVOVJKOFZWPGZXJGZVRXHLZVJXJXJVJXIWPXIVJUNUIZWTUOZXNUOZKVPKVPUPZSZVJXFKXGVNIXFKLZVJKUNUQZUIZVJXGXGVNVJXGURZVJXGVKKKUSJZNJZVNVJYCXGVJVSWRWRYCXGLZWLWSWSVKKKUTZVAZUFZVJYBMVKNYBMLZVJVBUIZVCZULZULZUMZULZULZYOVDVJVMVLVLVJVLOFVMVLLVJVKVKWLWLVEVLUKSVFVG $.
$}
