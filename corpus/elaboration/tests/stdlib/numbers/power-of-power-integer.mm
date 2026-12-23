$( tests/stdlib/numbers/power-of-power-integer, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.numbers.power-of-power-integer $p |- ( ( ( ( A e. CC /\ -. A = 0 ) /\ B e. ZZ ) /\ C e. ZZ ) -> ( A ^ ( B x. C ) ) = ( ( A ^ B ) ^ C ) ) $=
    ( cc wcel cc0 wceq wn wa cz cexp co cmul wne w3a simpl id syl simpr wb df-ne a1i mpbird 3jca expne0i mpbid jca expmulz simprd ) ADEZAFGZHZIZBJEZIZCJEZIZABKLZFGZHZABCMLZKLZURCKLZGZUQUTVDUQURFNZUTUQUJAFNZUNOVEUQUJVFUNUQUOUJUOUPPZUOUMUJUMUNPZUMUJUJUJULPZUJQZRZRZRZUQVFULUQUOULVGUOUMULVHUJULSZRZRZVFULTZUQAFUAZUBZUCZUQUOUNVGUMUNSZRZUDABUERVEUTTUQURFUAUBUFUQUJVFIZUNUPIZIVDUQWCWDUQUJVFVMVTUGUQUNUPWBUOUPSUGUGABCUHRUGUI $.
$}
