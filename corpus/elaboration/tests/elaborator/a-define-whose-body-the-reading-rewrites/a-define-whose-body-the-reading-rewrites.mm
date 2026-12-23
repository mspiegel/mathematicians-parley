$( tests/elaborator/a-define-whose-body-the-reading-rewrites/a-define-whose-body-the-reading-rewrites, elaborated from tests/elaborator/a-define-whose-body-the-reading-rewrites.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m x $.
  $d A j k m x $.
  $d B j k m x $.
  tests.elaborator.a-define-whose-body-the-reading-rewrites.a-define-whose-body-the-reading-rewrites $p |- ( ( ( A e. RR /\ B e. RR ) /\ ( abs ` B ) = A ) -> B e. { x e. RR | ( abs ` x ) = A } ) $=
    ( cr wcel wa cabs cfv wceq vk cv vm crab wex cvv reex a1i rabexg syl elisset simpl simpr jca wb id fveq2d eqeq1d elrab mpbird eleq2d bicomd mpbid vj cbvrabv eleq2i bitr4i bitrd ex exlimdv mpd ) BDEZCDEZFZCGHZBIZFZJKZLKZGHZBIZLDMZIZJNZCAKZGHZBIZADMZEZVFVKOEZVMVFDOEZVSVTVFPQVJLDORSJVKOTSVFVLVRJVFVLVRVFVLFZCVGEZVRWACVKEZWBWAWCVBVEFZWAVBVEWAVFVBVFVLUAZVFVCVBVCVEUAVAVBUBSSWAVFVEWEVCVEUBSUCWCWDUDWAVJVELCDVHCIZVIVDBWFVHCGWFUEUFUGUHQUIWAWBWCWAVGVKCVFVLUBZUJZUKULWAWBWCVRWHWCVRUDWAWCCUMKZGHZBIZUMDMZEVRVKWLCVJWKLUMDVHWIIZVIWJBWMVHWIGWMUEUFUGUNUOVQWLCVPWKAUMDVNWIIZVOWJBWNVNWIGWNUEUFUGUNUOUPQUQULURUSUT $.
$}
