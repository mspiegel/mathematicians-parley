$( tests/stdlib/geometry/area-by-sine, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.area-by-sine $p |- ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. A = C ) /\ -. B = C ) /\ -. B = A ) -> ( ( ( 1 / 2 ) x. ( ( abs ` ( B - C ) ) x. ( abs ` ( A - C ) ) ) ) x. ( abs ` ( sin ` ( ( B - C ) ang ( A - C ) ) ) ) ) = ( ( ( 1 / 2 ) x. ( ( abs ` ( B - C ) ) x. ( abs ` ( A - C ) ) ) ) x. ( sin ` ( abs ` ( ( B - C ) ang ( A - C ) ) ) ) ) ) $=
    ( cc wcel wa wceq wn wne c1 c2 cdiv co cmin cabs cfv cmul cang csin simpl simpr syl wb df-ne a1i mpbird jca w3a wi id 3jca garea mpd ) ADEZBDEZFZCDEZFZACGZHZFZBCGZHZFZBAGZHZFZACIZBCIZFZJKLMZBCNMZOPZACNMZOPZQMZQMZVLVNRMZSPZOPZQMZVQVROPZSPZQMZGZVGVHVIVGVHUTVGVDUTVDVFTZVDVAUTVAVCTZURUTUAUBUBVHUTUCVGACUDUEUFVGVIVCVGVDVCWFVAVCUAUBVIVCUCVGBCUDUEUFUGVGUNUOUQUHVJWEUIVGUNUOUQVGVDUNWFVDVAUNWGVAURUNURUTTZURUPUNUPUQTZUPUNUNUNUOTUNUJUBUBUBUBUBVGVDUOWFVDVAUOWGVAURUOWHURUPUOWIUNUOUAUBUBUBUBVGVDUQWFVDVAUQWGVAURUQWHUPUQUAUBUBUBUKABCULUBUM $.
$}
