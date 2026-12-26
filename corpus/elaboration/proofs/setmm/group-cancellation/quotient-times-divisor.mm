$( proofs/setmm/group-cancellation/quotient-times-divisor, elaborated from proofs/setmm/group-cancellation.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/setmm/group-cancellation/the-left-inverse.mm $]

${
  proofs.setmm.group-cancellation.quotient-times-divisor $p |- ( ( ( A e. Grp /\ B e. ( Base ` A ) ) /\ C e. ( Base ` A ) ) -> ( ( B ( +g ` A ) ( ( invg ` A ) ` C ) ) ( +g ` A ) C ) = B ) $=
    ( cgrp wcel cbs cfv wa cminusg cplusg co c0g wceq w3a simpl id syl simpr jca eqid grpinvcl 3jca grpass proofs.setmm.group-cancellation.the-left-inverse oveq2d eqeq2d mpbid grprid eqtrd ) ADEZBAFGZEZHZCUKEZHZBCAIGZGZAJGZKZCURKZBALGZURKZBUOUTBUQCURKZURKZMZUTVBMUOUJULUQUKEZUNNZHVEUOUJVGUOUMUJUMUNOZUMUJUJUJULOZUJPZQZQZUOULVFUNUOUMULVHUJULRZQZUOUJUNHZVFUOUJUNVLUMUNRZSZUKAUPCUKTZUPTUAQVPUBSUKURABUQCVRURTZUCQUOVDVBUTUOVCVABURUOVOVCVAMVQACUDQUEUFUGUOUMVBBMUOUJULVLVNSUKURABVAVRVSVATUHQUI $.
$}
