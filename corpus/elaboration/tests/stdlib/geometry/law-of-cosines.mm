$( tests/stdlib/geometry/law-of-cosines, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.law-of-cosines $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = B ) /\ -. C = B ) /\ -. A = C ) -> ( ( abs ` ( C - A ) ) ^ 2 ) = ( ( ( ( abs ` ( A - B ) ) ^ 2 ) + ( ( abs ` ( B - C ) ) ^ 2 ) ) - ( 2 x. ( ( ( abs ` ( A - B ) ) x. ( abs ` ( B - C ) ) ) x. ( cos ` ( abs ` ( ( A - B ) ang ( C - B ) ) ) ) ) ) ) ) $=
    ( cc wcel wa wceq wn w3a cmin co cabs cfv c2 cexp caddc cmul cang ccos simpl id syl simpr 3jca wne wb df-ne a1i bicomd mpbid jca glawcos ) ADEZBDEZFZCDEZFZABGZHZFZCBGZHZFZACGZHZFZUMUNUPIZUSVBFZFCAJKLMNOKABJKZLMZNOKBCJKZLMZNOKPKNVJVLQKVICBJKRKLMSMQKQKJKGVFVGVHVFUMUNUPVFVCUMVCVETZVCUTUMUTVBTZUTUQUMUQUSTZUQUOUMUOUPTZUOUMUMUMUNTUMUAUBUBUBUBUBVFVCUNVMVCUTUNVNUTUQUNVOUQUOUNVPUMUNUCUBUBUBUBVFVCUPVMVCUTUPVNUTUQUPVOUOUPUCUBUBUBUDVFUSVBVFABUEZUSVFUSVQVFVCUSVMVCUTUSVNUQUSUCUBUBVFVQUSVQUSUFZVFABUGZUHZUIUJVTUJVFCBUEZVBVFVBWAVFVCVBVMUTVBUCUBVFWAVBWAVBUFZVFCBUGZUHZUIUJWDUJUKUKABCULUB $.
$}
