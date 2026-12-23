$( tests/elaborator/symbol-defines/a-marked-symbol-defined, elaborated from tests/elaborator/symbol-defines.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m x $.
  $d A k m x $.
  tests.elaborator.symbol-defines.a-marked-symbol-defined $p |- ( A : RR --> RR -> ( x e. RR |-> ( ( A ` ( x + 1 ) ) - ( A ` x ) ) ) = ( m e. RR |-> ( ( A ` ( m + 1 ) ) - ( A ` m ) ) ) ) $=
    ( cr wf cv c1 caddc co cfv cmin cmpt wceq eqid a1i vk id oveq1d fveq2d oveq12d cbvmptv eqtr4i eqtrd ) DDBEZADAFZGHIZBJZUEBJZKIZLZUJCDCFZGHIZBJZUKBJZKIZLZUJUJMUDUJNOUJUPMUDUJPDPFZGHIZBJZUQBJZKIZLUPAPDUIVAUEUQMZUGUSUHUTKVBUFURBVBUEUQGHVBQZRSVBUEUQBVCSTUACPDUOVAUKUQMZUMUSUNUTKVDULURBVDUKUQGHVDQZRSVDUKUQBVESTUAUBOUC $.
$}
