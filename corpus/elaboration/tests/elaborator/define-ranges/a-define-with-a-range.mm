$( tests/elaborator/define-ranges/a-define-with-a-range, elaborated from tests/elaborator/define-ranges.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d j k m $.
  $d A j k m $.
  $d B j k m $.
  tests.elaborator.define-ranges.a-define-with-a-range $p |- ( ( ( A e. RR /\ B e. RR ) /\ A. m e. RR ( 0 < m -> ( abs ` ( A - B ) ) < m ) ) -> A. k e. RR ( 0 < k -> ( abs ` ( A - B ) ) < k ) ) $=
    ( cr wcel wa cc0 cv clt wbr cmin co cabs cfv wi wral simpr wb biid a1i mpbid vj wceq id breq2d imbi12d cbvralvw bitr4i ) AEFZBEFZGZHDIZJKZABLMZNOZUMJKZPZDEQZGZUSHCIZJKZUPVAJKZPZCEQZUTUSUSULUSRUSUSSUTUSTUAUBUSVESUTUSHUCIZJKZUPVFJKZPZUCEQVEURVIDUCEUMVFUDZUNVGUQVHVJUMVFHJVJUEZUFVJUMVFUPJVKUFUGUHVDVICUCEVAVFUDZVBVGVCVHVLVAVFHJVLUEZUFVLVAVFUPJVMUFUGUHUIUAUB $.
$}
