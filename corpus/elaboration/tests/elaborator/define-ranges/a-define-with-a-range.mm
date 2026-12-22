$( tests/elaborator/define-ranges/a-define-with-a-range, elaborated from tests/elaborator/define-ranges.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d j k m $.
  $d A j k m $.
  $d B j k m $.
  tests.elaborator.define-ranges.a-define-with-a-range $p |- ( ( ( A e. RR /\ B e. RR ) /\ A. m e. RR ( 0 < m -> ( abs ` ( A - B ) ) < m ) ) -> A. k e. RR ( 0 < k -> ( abs ` ( A - B ) ) < k ) ) $=
    ( cr wcel wa cc0 cv clt wbr cmin co cabs cfv wi wral simpr wb biid a1i mpbid vj wceq id breq2d imbi12d cbvralvw bitr4i ) AEFZBEFZGZHDIZJKZABLMZNOZUMJKZPZDEQZGZUSHCIZJKZUPVAJKZPZCEQZUTUSUSULUSRUSUSSUTUSTUAUBUSVESUTUSHUCIZJKZUPVFJKZPZUCEQVEURVIDUCEUMVFUDZUNVGUQVHVJUMVFHJVJUEZUFVJUMVFUPJVKUFUGUHVDVICUCEVAVFUDZVBVGVCVHVLVAVFHJVLUEZUFVLVAVFUPJVMUFUGUHUIUAUB $.
$}
