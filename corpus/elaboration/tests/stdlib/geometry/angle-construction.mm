$( tests/stdlib/geometry/angle-construction, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  $d D m $.
  tests.stdlib.geometry.angle-construction $p |- ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. RR ) /\ ( ( ( -. A = B /\ -. B = C ) /\ -. A = C ) /\ -. ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( ( 0 x. _pi ) / ; ; 1 8 0 ) < D ) /\ D < ( ( ; ; 1 8 0 x. _pi ) / ; ; 1 8 0 ) ) -> E. m e. CC ( 0 < ( ( Im ` ( ( m - A ) / ( B - A ) ) ) x. ( Im ` ( ( C - A ) / ( B - A ) ) ) ) /\ ( abs ` ( ( B - A ) ang ( m - A ) ) ) = D ) ) $=
    ( cc wcel wa cr wceq wn cmin co cdiv cc0 cpi cmul c1 c8 cdc clt wbr cv cim cfv cang cabs wrex simpl id syl simpr jca wne simpld wb df-ne a1i bicomd mpbid simprd gangconsm ) AFGZBFGZHZCFGZHZDIGZHZABJZKZBCJZKZHZACJZKZHZCALMZBALMZNMZIGZKZHZHZOPQMZRSTZOTZNMZDUAUBZHZDWGPQMZWGNMZUAUBZHZWNOEUCZALMZVSNMUDUEVTUDUEQMUAUBVSWPUFMUGUEDJHEFUHWNWJWMWNWDWIWNVIWCWNVGVHWNVEVFWNVCVDWNWJVCWJWMUIZWJWDVCWDWIUIZWDVIVCVIWCUIZVIVGVCVGVHUIZVGVEVCVEVFUIZVEVCVCVCVDUIVCUJUKUKUKUKUKUKWNWJVDWQWJWDVDWRWDVIVDWSVIVGVDWTVGVEVDXAVCVDULUKUKUKUKUKUMWNWJVFWQWJWDVFWRWDVIVFWSVIVGVFWTVEVFULUKUKUKUKUMWNWJVHWQWJWDVHWRWDVIVHWSVGVHULUKUKUKUMWNVQWBWNVNVPWNVKVMWNABUNZVKWNVKXBWNVKVMWNVNVPWNVQWBWNWJWCWQWJWDWCWRVIWCULZUKZUKZUOZUOZUOWNXBVKXBVKUPZWNABUQZURZUSUTXJUTWNBCUNZVMWNVMXKWNVKVMXGVAWNXKVMXKVMUPZWNBCUQZURZUSUTXNUTUMWNACUNZVPWNVPXOWNVNVPXFVAWNXOVPXOVPUPZWNACUQZURZUSUTXRUTUMWNVQWBXEVAUMUMWNWJWIWQWDWIULUKUMWJWMULUMEABCDVBUK $.
$}
