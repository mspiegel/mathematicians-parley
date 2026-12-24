$( tests/elaborator/a-calculation-row-that-drops-a-zero/a-calculation-row-that-drops-a-zero, elaborated from tests/elaborator/a-calculation-row-that-drops-a-zero.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-calculation-row-that-drops-a-zero.a-calculation-row-that-drops-a-zero $p |- ( ( ( ( A e. RR /\ B e. RR ) /\ C e. NN0 ) /\ B = 3 ) -> ( B x. ( ( A - 0 ) ^ C ) ) = ( ( A ^ C ) x. 3 ) ) $=
    ( cr wcel wa cn0 c3 wceq cc0 cmin co cexp cmul simpr oveq1d c1 3cn mulridi a1i eqcomd cc simpl id syl recn expcld exp1 1nn0 mullid eqtrd oveq12d ax-1cn jca mul4 mullidi mulrid eqtr4d subid1 oveq2d eqeq1d mpbid ) ADEZBDEZFZCGEZFZBHIZFZBAJKLZCMLZNLHVKNLZACMLZHNLZVIBHVKNVGVHOPVIHVMNLZVNIVLVNIVIVOHVMQMLZNLZVNVIVOHQNLZQVPNLZNLZVQVIHVRVMVSNVIVRHVRHIZVIHRSZTZUAZVIVMVPVSVIVPVMVIVMUBEZVPVMIZVIACVIVCAUBEZVIVGVCVGVHUCZVGVEVCVEVFUCZVEVCVCVCVDUCZVCUDZUEZUEZUEZAUFZUEZVIVGVFWHVEVFOZUEZUGZVMUHZUEZUAZVIVSVPVIVPUBEZVSVPIZVIVMQWSQGEZVIUITZUGZVPUJZUEZUAZUKZULVIVTVTVQVIHUBEZQUBEZFZXMXCFZFVTVTIVIXNXOVIXLXMXLVIRTZXMVIUMTZUNZVIXMXCXQXGUNZUNHQQVPUOUEVIVRHVSVPNWCXIULUKUKVIVNVSVRNLZVQVIVMVSHVRNXKWDULVIXTQHNLZVPQNLZNLZVQVIXOXNFXTYCIVIXOXNXSXRUNQVPHQUOUEVIYAHYBVPNYAHIVIHRUPTVIXCYBVPIXGVPUQUEULUKUKURVIVOVLVNVIVMVKHNVIAVJCMVIVJAVIWGVJAIWPAUSUEUAPUTVAVBUK $.
$}
