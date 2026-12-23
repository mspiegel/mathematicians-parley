$( tests/stdlib/geometry/ray, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A u $.
  $d B u $.
  $d C u $.
  tests.stdlib.geometry.ray $p |- ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ -. B = C ) /\ ( ( ( A = B \/ A = C ) \/ ( B =/= A /\ ( ( C - A ) / ( B - A ) ) e. RR /\ ( ( C - A ) / ( B - A ) ) < 0 ) ) \/ ( B =/= C /\ ( ( A - C ) / ( B - C ) ) e. RR /\ ( ( A - C ) / ( B - C ) ) < 0 ) ) ) -> A e. { u e. CC | ( B = C \/ ( ( ( u - B ) / ( C - B ) ) e. RR /\ 0 <_ ( ( u - B ) / ( C - B ) ) ) ) } ) $=
    ( cc wcel wa wceq wn wo wne cmin co cdiv cr cc0 clt wbr w3a cv cle crab simpr wb simpl id syl jca neqcomd df-ne a1i eqcom bicomd notbid bitrd mpbid grayel mpbird ) BEFZCEFZGZDEFZGZCDHZIZGZBCHZBDHZJZCBKZDBLMZCBLMZNMZOFZVMPQRZSZJZCDKZBDLMZCDLMZNMZOFZWAPQRZSZJZGZBVDATZCLMZDCLMZNMZOFZPWJUARZGZJZAEUBZFZWEVFWEUCWFVCVRGWPWEUDWFVCVRWFVAVBWFUSUTWFVFUSVFWEUEZVFVCUSVCVEUEZVCVAUSVAVBUEZVAUSUSUSUTUEUSUFUGUGUGUGWFVFUTWQVFVCUTWRVCVAUTWSUSUTUCUGUGUGUHWFVFVBWQVFVCVBWRVAVBUCUGUGUHWFDCHZIZVRWFCDWFVFVEWQVCVEUCUGUIWFVRXAWFVRVEXAVRVEUDWFCDUJUKWFVDWTWFWTVDWTVDUDWFDCULUKUMUNUOUMUPUHACDBUQUGUR $.
$}
