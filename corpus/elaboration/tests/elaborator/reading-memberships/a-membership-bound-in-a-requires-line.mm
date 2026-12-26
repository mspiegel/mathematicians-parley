$( tests/elaborator/reading-memberships/a-membership-bound-in-a-requires-line, elaborated from tests/elaborator/reading-memberships.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.reading-memberships.a-membership-bound-in-a-requires-line $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. NN0 ) /\ A <_ B ) -> ( A x. C ) <_ ( B x. C ) ) $=
    ( cr wcel wa cn0 cle wbr cc0 w3a cmul co simpl id syl simpr nn0re nn0ge0 jca 3jca lemul1a ) ADEZBDEZFZCGEZFZABHIZFZUCUDCDEZJCHIZFZKZUHFACLMBCLMHIUIUMUHUIUCUDULUIUGUCUGUHNZUGUEUCUEUFNZUEUCUCUCUDNUCOPPPUIUGUDUNUGUEUDUOUCUDQPPUIUJUKUIUFUJUIUGUFUNUEUFQZPZCRPUIUFUKUQCSPTUAUGUHQTABCUBP $.
$}
