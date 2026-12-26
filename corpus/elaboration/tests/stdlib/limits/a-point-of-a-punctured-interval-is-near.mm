$( tests/stdlib/limits/a-point-of-a-punctured-interval-is-near, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/limits/punctured-interval-distance.mm $]

${
  tests.stdlib.limits.a-point-of-a-punctured-interval-is-near $p |- ( ( A e. RR /\ B e. ( ( ( A - 2 ) (,) ( A + 2 ) ) \ { A } ) ) -> ( 0 < ( abs ` ( B - A ) ) /\ ( abs ` ( B - A ) ) < 2 ) ) $=
    ( cr wcel c2 cmin co caddc cioo csn cdif wa cc0 cabs cfv clt wbr simpl id syl 2re a1i jca simpr stdlib.limits.punctured-interval-distance ) ACDZBAEFGZAEHGZIGZAJZKZDZLZUFECDZLZULLMBAFGZNOZPQUQEPQLUMUOULUMUFUNUMUFUFUFULRUFSTUNUMUAUBUCUFULUDUCAEBUET $.
$}
