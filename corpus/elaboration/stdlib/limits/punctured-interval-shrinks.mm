$( stdlib/limits/punctured-interval-shrinks, elaborated from corpus/stdlib/limits.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/limits/punctured-interval-distance.mm $]
$[ stdlib/limits/punctured-interval-member.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  $d D m $.
  stdlib.limits.punctured-interval-shrinks $p |- ( ( ( ( ( A e. ~P RR /\ B e. RR ) /\ C e. RR ) /\ D e. RR ) /\ ( ( ( B - C ) (,) ( B + C ) ) \ { B } ) C_ A ) -> ( ( ( B - if ( C <_ D , C , D ) ) (,) ( B + if ( C <_ D , C , D ) ) ) \ { B } ) C_ A ) $=
    ( cr cpw wcel wa cmin co caddc cioo csn cdif wss cle wbr cif vm cv wral simpl simpr syl cc0 cabs cfv clt eldifi elioore jca ifcl stdlib.limits.punctured-interval-distance w3a wb cc recn subcld abscld 3jca ltmin mpbid simpld simprd stdlib.limits.punctured-interval-member ssel2 ralrimiva dfss3 a1i mpbird ) AEFZGZBEGZHZCEGZHZDEGZHZBCIJZBCKJZLJZBMZNZAOZHZBCDPQZCDRZIJZBWGKJZLJZWBNZAOZSTZAGZSWKUAZWEWNSWKWEWMWKGZHZWDWMWCGZHWNWQWDWRWQWEWDWEWPUBZVRWDUCUDWQWMEGZVMHZVOHZUEWMBIJZUFUGZUHQZXDCUHQZHZHWRWQXBXGWQXAVOWQWTVMWQWMWJGZWTWQWPXHWEWPUCZWMWJWBUIZUDZWMWHWIUJZUDZWQWEVMWSWEVRVMVRWDUBZVRVPVMVPVQUBZVPVNVMVNVOUBZVLVMUCZUDZUDZUDZUDZUKWQWEVOWSWEVRVOXNVRVPVOXOVNVOUCZUDZUDZUDZUKWQXEXFWQXEXDWGUHQZHZXEWQVMWGEGZHZWPHZYGWQYIWPWQVMYHYAWQVOVQHZYHWQVOVQYEWQWEVQWSWEVRVQXNVPVQUCZUDZUDZUKZWFCDEULZUDZUKZXIUKZBWGWMUMZUDZXEYFUBUDWQXFXDDUHQZHZXFWQXFUUBWQXFUUBWQYFUUCWQYGYFUUAXEYFUCZUDZWQXDEGZVOVQUNZYFUUCUOZWQUUFVOVQWQXCWQWMBWQWTWMUPGZXMWMUQZUDZWQVMBUPGZYABUQZUDZURZUSZYEYNUTZXDCDVAZUDZVBZVCWQXFUUBUUTVDUKXFUUBUBUDUKUKWMBCVEUDUKWCAWMVFUDVGWLWOUOWESWKAVHVIVJ $.
$}
