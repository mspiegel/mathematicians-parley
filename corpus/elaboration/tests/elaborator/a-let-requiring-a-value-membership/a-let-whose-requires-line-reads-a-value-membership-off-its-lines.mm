$( tests/elaborator/a-let-requiring-a-value-membership/a-let-whose-requires-line-reads-a-value-membership-off-its-lines, elaborated from tests/elaborator/a-let-requiring-a-value-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d A m $.
  $d B m $.
  $d C m $.
  $d D m $.
  tests.elaborator.a-let-requiring-a-value-membership.a-let-whose-requires-line-reads-a-value-membership-off-its-lines $p |- ( ( ( ( A e. ~P RR /\ B : A --> RR ) /\ C e. A ) /\ D e. RR ) -> D <_ if ( D <_ ( ( B ` C ) + 1 ) , ( ( B ` C ) + 1 ) , D ) ) $=
    ( cr cpw wcel wf wa vm cv cfv c1 caddc co cle wbr cif wceq wex cvv ovex a1i simpr jca ifexg syl elisset simpl ffvelcdm syl2anc 1re readdcld max1 ifcl eqeltrd breq2d bicomd mpbid max2 ex exlimdv mpd ) AEFZGZAEBHZIZCAGZIZDEGZIZJKZDCBLZMNOZPQZVNDRZSZJTZDVPPQZVKVPUAGZVRVKVNUAGZVJIVTVKWAVJWAVKVMMNUBUCVIVJUDZUEVOVNDUAEUFUGJVPUAUHUGVKVQVSJVKVQVSVKVQIZDVLPQZVSWCWDVNVLPQZIWDWCWDWEWCVSWDWCVJVNEGZIZVSWCVJWFWCVKVJVKVQUIZWBUGZWCVMMWCVFVHVMEGZWCVKVFWHVKVIVFVIVJUIZVIVGVFVGVHUIZVEVFUDZUGZUGZUGZWCVKVHWHVKVIVHWKVGVHUDZUGZUGZAECBUJZUKZMEGZWCULUCZUMZUEZDVNUNUGWCWDVSWCVLVPDPWCVQVLEGZIZVQWCVQXFVKVQUDZWCVLVPEXHWCWFVJIZVPEGZWCWFVJXDWIUEZVOVNDEUOZUGZUPZUEZVQXFUIZUGZUQZURUSWCVNVPPQZWEWCWGXSXEDVNUTUGWCWEXSWCVLVPVNPXQUQURUSUEWDWEUIUGXRUSVAVBVC $.
$}
