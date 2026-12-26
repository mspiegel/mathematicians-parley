$( tests/elaborator/a-membership-a-bare-from-builds/a-product-membership-from-a-line, elaborated from tests/elaborator/a-membership-a-bare-from-builds.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-membership-a-bare-from-builds.a-product-membership-from-a-line $p |- ( ( ( ( ( ( ( A : NN --> NN /\ B e. NN ) /\ C e. ZZ ) /\ D e. ZZ ) /\ E e. ZZ ) /\ ( C x. ( A ` B ) ) || D ) /\ ( C x. ( A ` B ) ) || E ) -> ( C x. ( A ` B ) ) || ( D gcd E ) ) $=
    ( cn wf wcel wa cz cfv cmul co cdvds wbr cgcd simpl simpr syl jca w3a wi id ffvelcdm syl2anc nnz zmulcld 3jca dvdsgcd mpd ) FFAGZBFHZIZCJHZIZDJHZIZEJHZIZCBAKZLMZDNOZIZVAENOZIZVBVDIZVADEPMZNOZVEVBVDVEVCVBVCVDQZUSVBRSVCVDRTVEVAJHZUPURUAVFVHUBVEVJUPURVECUTVEVCUNVIVCUSUNUSVBQZUSUQUNUQURQZUQUOUNUOUPQZUMUNRSSSSVEUTFHZUTJHVEUKULVNVEVCUKVIVCUSUKVKUSUQUKVLUQUOUKVMUOUMUKUMUNQZUMUKUKUKULQUKUCSSSSSSVEVCULVIVCUSULVKUSUQULVLUQUOULVMUOUMULVOUKULRSSSSSFFBAUDUEUTUFSUGVEVCUPVIVCUSUPVKUSUQUPVLUOUPRSSSVEVCURVIVCUSURVKUQURRSSUHVADEUISUJ $.
$}
