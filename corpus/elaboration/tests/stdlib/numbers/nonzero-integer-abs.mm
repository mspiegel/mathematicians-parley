$( tests/stdlib/numbers/nonzero-integer-abs, elaborated from tests/stdlib/numbers.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.numbers.nonzero-integer-abs $p |- ( ( A e. ZZ /\ -. A = 0 ) -> 1 <_ ( abs ` A ) ) $=
    ( cz wcel cc0 wceq wn wa wne c1 cabs cfv cle wbr simpl id syl simpr wb df-ne a1i mpbird jca gzabsge1 ) ABCZADEZFZGZUDADHZGIAJKLMUGUDUHUGUDUDUDUFNUDOPUGUHUFUDUFQUHUFRUGADSTUAUBAUCP $.
$}
