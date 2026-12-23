$( tests/elaborator/records-products-gcds-preimages/a-preimage-in-the-domain, elaborated from tests/elaborator/records-products-gcds-preimages.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.records-products-gcds-preimages.a-preimage-in-the-domain $p |- ( ( A : RR --> RR /\ B e. ~P RR ) -> ( `' A " B ) C_ RR ) $=
    ( cr wf cpw wcel wa ccnv cima wss simpl id syl gpreimass ) CCADZBCEZFZGZOAHBICJROOOQKOLMCCBANM $.
$}
