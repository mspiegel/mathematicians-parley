$( tests/stdlib/limits/a-point-of-a-punctured-interval-is-near, elaborated from tests/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/limits/punctured-interval-distance.mm $]

${
  tests.stdlib.limits.a-point-of-a-punctured-interval-is-near $p |- ( ( A e. RR /\ B e. ( ( ( A - 2 ) (,) ( A + 2 ) ) \ { A } ) ) -> ( 0 < ( abs ` ( B - A ) ) /\ ( abs ` ( B - A ) ) < 2 ) ) $=
    ( cr wcel c2 cmin co caddc cioo csn cdif wa cc0 cabs cfv clt wbr simpl id syl 2re a1i jca simpr stdlib.limits.punctured-interval-distance ) ACDZBAEFGZAEHGZIGZAJZKZDZLZUFECDZLZULLMBAFGZNOZPQUQEPQLUMUOULUMUFUNUMUFUFUFULRUFSTUNUMUAUBUCUFULUDUCAEBUET $.
$}
