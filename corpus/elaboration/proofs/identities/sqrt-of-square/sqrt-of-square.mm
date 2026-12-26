$( proofs/identities/sqrt-of-square/sqrt-of-square, elaborated from proofs/identities/sqrt-of-square.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.identities.sqrt-of-square.sqrt-of-square $p |- ( A e. RR -> ( sqrt ` ( A ^ 2 ) ) = ( abs ` A ) ) $=
    ( cr wcel cc0 c2 cexp co cle wbr csqrt cfv cabs wceq id sqge0 syl wa cn0 2nn0 a1i reexpcld jca resqrtcl sqrtge0 resqrtth simpr absresq eqcomd eqtrd simprd wb simpl cc recn abscld absge0 sq11 mpbid ) ABCZDAEFGZHIZUTJKZALKZMZUSVAVDUSUSVAUSNZAOZPZUSVBEFGZVCEFGZMZVDUSVAVJUSVAVJVGUSVHUTVIUSVBBCZDVBHIZQZVHUTMZQZVNUSVMVNUSVKVLUSUTBCZVAQZVKUSVPVAUSAEVEERCZUSSTZUAZVGUBZUTUCZPZUSVQVLWAUTUDZPZUBZUSVQVNWAUTUEZPZUBZVMVNUFPUSVIUTUSUSVIUTMVEAUGPUHUIUBUJUSVMVCBCZDVCHIZQZQVJVDUKUSVMWLUSVKVLUSVMVKUSVOVMWIVMVNULZPZVKVLULPUSVMVLWNVKVLUFPUBUSWJWKUSAUSUSAUMCZVEAUNZPZUOUSWOWKWQAUPPUBUBVBVCUQPURUBUJ $.
$}
