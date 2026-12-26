$( tests/elaborator/floor-in-a-bound/a-rounding-error-at-most-a-half, elaborated from tests/elaborator/floor-in-a-bound.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.floor-in-a-bound.a-rounding-error-at-most-a-half $p |- ( ( ( A e. RR /\ 0 <_ ( ( |_ ` ( A + ( 1 / 2 ) ) ) - A ) ) /\ ( ( |_ ` ( A + ( 1 / 2 ) ) ) - A ) <_ ( 1 / 2 ) ) -> ( abs ` ( ( |_ ` ( A + ( 1 / 2 ) ) ) - A ) ) <_ ( 1 / 2 ) ) $=
    ( cr wcel cc0 c1 c2 cdiv co caddc cfl cfv cmin cle wbr wa cabs cz simpl id syl cq cn 1z a1i 2nn znq syl2anc qre readdcld flcl zre wceq resubcld simpr jca absid eqbrtrd simprd ) ABCZDAEFGHZIHZJKZALHZMNZOZVCUTMNZOZVBBCZVCPKZUTMNZVGVHVJVGVBQCZVHVGVABCZVKVGAUTVGVEUSVEVFRZVEUSUSUSVDRZUSSZTZTZVGUTUACZUTBCZVGEQCZFUBCZVRVTVGUCUDZWAVGUEUDZEFUFZUGZUTUHZTZUIZVAUJZTZVBUKZTZVGVIVCUTMVGVCBCZVDOVIVCULVGWMVDVGVBAWLVQUMVGVEVDVMUSVDUNTUOVCUPTVEVFUNUQUOUR $.
$}
