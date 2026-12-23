$( tests/elaborator/an-equal-function-has-the-domain/an-equal-function-has-the-type, elaborated from tests/elaborator/an-equal-function-has-the-domain.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.an-equal-function-has-the-domain.an-equal-function-has-the-type $p |- ( ( ( ( ( A e. ~P RR /\ B e. ~P RR ) /\ C : A --> RR ) /\ D : B --> RR ) /\ C = D ) -> D : A --> RR ) $=
    ( cr cpw wcel wa wf wceq simpl simpr syl feq1d mpbid ) AEFZGZBPGZHZAECIZHZBEDIZHZCDJZHZTAEDIUEUCTUCUDKUCUATUAUBKSTLMMUEAECDUCUDLNO $.
$}
