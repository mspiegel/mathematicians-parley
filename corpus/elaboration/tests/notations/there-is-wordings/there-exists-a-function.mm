$( tests/notations/there-is-wordings/there-exists-a-function, elaborated from tests/notations/there-is-wordings.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d f x $.
  $d A f x $.
  tests.notations.there-is-wordings.there-exists-a-function $p |- ( ( A e. ~P ZZ /\ E. f e. ( ZZ ^m A ) A. x e. A x < ( f ` x ) ) -> E. f e. ( ZZ ^m A ) A. x e. A x < ( f ` x ) ) $=
    ( cz cpw wcel cv cfv clt wbr wral cmap co wrex simpr ) BDEFAGZPCGHIJABKCDBLMNO $.
$}
