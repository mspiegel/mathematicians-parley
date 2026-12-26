$( proofs/setmm/less-than-an-integer/less-than-an-integer, elaborated from proofs/setmm/less-than-an-integer.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  proofs.setmm.less-than-an-integer.less-than-an-integer $p |- ( ( A e. RR /\ B e. ZZ ) -> ( A < B <-> ( |_ ` A ) < B ) ) $=
    ( cr wcel cz wa clt wbr cfl cfv simpl id syl flcl zre simpr cle flle lelttrd c1 caddc co 1re a1i readdcld flltp1 wb jca zltp1le mpbid ltletrd impbida ) ACDZBEDZFZABGHZAIJZBGHZUOUPFZUQABUSUQEDZUQCDZUSUOUTUOUPKZUOUMUTUOUMUMUMUNKZUMLZMZANZMZMUQOZMUSUOUMVBVEMUSUNBCDZUSUOUNVBUMUNPZMBOZMUSUOUQAQHZVBUOUMVLVEARMMUOUPPSUOURFZAUQTUAUBZBVMUOUMUOURKZVEMVMUQTVMUTVAVMUOUTVOVGMZVHMTCDVMUCUDUEVMUNVIVMUOUNVOVJMZVKMVMUOAVNGHZVOUOUMVRVEAUFMMVMURVNBQHZUOURPVMUTUNFURVSUGVMUTUNVPVQUHUQBUIMUJUKUL $.
$}
