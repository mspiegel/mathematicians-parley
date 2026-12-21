$( tests/elaborator/a-let-requiring-a-value-membership/a-let-whose-requires-line-reads-a-value-membership-off-its-lines, elaborated from tests/elaborator/a-let-requiring-a-value-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  $d D m $.
  tests.elaborator.a-let-requiring-a-value-membership.a-let-whose-requires-line-reads-a-value-membership-off-its-lines $p |- ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. A ) /\ D e. RR ) -> D <_ if ( D <_ ( ( B ` C ) + 1 ) , ( ( B ` C ) + 1 ) , D ) ) $=
    ( cr cpw wcel wf wa vm cv cfv c1 caddc co cle wbr cif wceq wex cvv ovex a1i simpr jca ifexg syl elisset simpl ffvelcdm syl2anc 1re readdcld max1 ifcl eqeltrd breq2d bicomd mpbid max2 ex exlimdv mpd ) AEFZGZAEBHZIZCAGZIZDEGZIZJKZDCBLZMNOZPQZVNDRZSZJTZDVPPQZVKVPUAGZVRVKVNUAGZVJIVTVKWAVJWAVKVMMNUBUCVIVJUDZUEVOVNDUAEUFUGJVPUAUHUGVKVQVSJVKVQVSVKVQIZDVLPQZVSWCWDVNVLPQZIWDWCWDWEWCVSWDWCVJVNEGZIZVSWCVJWFWCVKVJVKVQUIZWBUGZWCVMMWCVFVHVMEGZWCVKVFWHVKVIVFVIVJUIZVIVGVFVGVHUIZVEVFUDZUGZUGZUGZWCVKVHWHVKVIVHWKVGVHUDZUGZUGZAECBUJZUKZMEGZWCULUCZUMZUEZDVNUNUGWCWDVSWCVLVPDPWCVQVLEGZIZVQWCVQXFVKVQUDZWCVLVPEXHWCWFVJIZVPEGZWCWFVJXDWIUEZVOVNDEUOZUGZUPZUEZVQXFUIZUGZUQZURUSWCVNVPPQZWEWCWGXSXEDVNUTUGWCWEXSWCVLVPVNPXQUQURUSUEWDWEUIUGXRUSVAVBVC $.
$}
