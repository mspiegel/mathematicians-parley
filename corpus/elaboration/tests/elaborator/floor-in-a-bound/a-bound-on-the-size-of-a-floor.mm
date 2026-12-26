$( tests/elaborator/floor-in-a-bound/a-bound-on-the-size-of-a-floor, elaborated from tests/elaborator/floor-in-a-bound.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.floor-in-a-bound.a-bound-on-the-size-of-a-floor $p |- ( ( ( A e. RR /\ ( abs ` ( |_ ` A ) ) = ( |_ ` A ) ) /\ ( |_ ` A ) <_ 1 ) -> ( abs ` ( |_ ` A ) ) <_ 1 ) $=
    ( cr wcel cfl cfv cabs wceq wa c1 cle wbr cz simpl id syl flcl zre simpr eqbrtrd jca simprd ) ABCZADEZFEZUCGZHZUCIJKZHZUCBCZUDIJKZUHUIUJUHUCLCZUIUHUBUKUHUFUBUFUGMZUFUBUBUBUEMUBNOOAPOUCQOUHUDUCIJUHUFUEULUBUEROUFUGRSTUA $.
$}
