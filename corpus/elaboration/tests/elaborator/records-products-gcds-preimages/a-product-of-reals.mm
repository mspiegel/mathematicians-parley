$( tests/elaborator/records-products-gcds-preimages/a-product-of-reals, elaborated from tests/elaborator/records-products-gcds-preimages.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A k $.
  $d B k $.
  tests.elaborator.records-products-gcds-preimages.a-product-of-reals $p |- ( ( ( A e. ZZ /\ 1 <_ A ) /\ B : ( 1 ... ( A + 1 ) ) --> RR ) -> prod_ k e. ( 1 ... ( A + 1 ) ) ( B ` k ) = ( prod_ k e. ( 1 ... A ) ( B ` k ) x. ( B ` ( A + 1 ) ) ) ) $=
    ( cz wcel c1 cle wbr wa caddc co cfz cr wf cv cfv cuz w3a 1z a1i simpl id syl simpr 3jca wb eluz2 mpbird cc ffvelcdmda recn wceq fveq2d fprodp1 ) ADEZFAGHZIZFAFJKZLKZMBNZIZCOZBPZURBPCFAVAAFQPZEZFDEZUOUPRZVAVFUOUPVFVASTVAUQUOUQUTUAZUQUOUOUOUPUAUOUBUCUCVAUQUPVHUOUPUDUCUEVEVGUFVAFAUGTUHVAVBUSEIVCMEVCUIEVAUSMVBBUQUTUDUJVCUKUCVBURULZVBURBVIUBUMUN $.
$}
