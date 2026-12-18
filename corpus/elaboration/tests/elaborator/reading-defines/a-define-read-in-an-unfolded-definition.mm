$( tests/elaborator/reading-defines/a-define-read-in-an-unfolded-definition, elaborated from tests/elaborator/reading-defines.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j k m p $.
  $d A j k m p $.
  $d B j k m p $.
  tests.elaborator.reading-defines.a-define-read-in-an-unfolded-definition $p |- ( ( ( A e. ZZ /\ B e. ZZ ) /\ ( A + 1 ) = ( 2 x. B ) ) -> E. k e. ZZ ( A + 1 ) = ( 2 x. k ) ) $=
    ( cz wcel wa c1 caddc co c2 cmul wceq vm cv wex wrex cvv ovex a1i elisset syl vj simpl simpr eqcomd eqeq1d mpbid jca id oveq2d eqeq2d rspcev wb biid vp cbvrexvw bitri bitrd mpbird ex exlimdv mpd ) ADEZBDEZFZAGHIZJBKIZLZFZMNZVFLZMOZVFJCNZKIZLZCDPZVIVFQEZVLVQVIAGHRSMVFQTUAVIVKVPMVIVKVPVIVKFZVPVFJUBNZKIZLZUBDPZVRVDVHFWBVRVDVHVRVIVDVIVKUCZVIVEVDVEVHUCVCVDUDUAUAVRVJVGLZVHVRVHWDVRVIVHWCVEVHUDUAVRVFVJVGVRVJVFVIVKUDZUEUFUGVRVJVFVGWEUFUGUHWAVHUBBDVSBLZVTVGVFWFVSBJKWFUIUJUKULUAVRVPVPWBVPVPUMVRVPUNSVPWBUMVRVPVFJUONZKIZLZUODPWBVOWICUODVMWGLZVNWHVFWJVMWGJKWJUIUJUKUPWIWAUOUBDWGVSLZWHVTVFWKWGVSJKWKUIUJUKUPUQSURUSUTVAVB $.
$}
