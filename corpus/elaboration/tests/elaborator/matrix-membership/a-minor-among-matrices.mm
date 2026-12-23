$( tests/elaborator/matrix-membership/a-minor-among-matrices, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.matrix-membership.a-minor-among-matrices $p |- ( ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( 1 ... A ) ) /\ E e. ( 1 ... B ) ) /\ 2 <_ A ) /\ 2 <_ B ) -> ( ( ( ( 1 ... ( A - 1 ) ) X. ( 1 ... ( B - 1 ) ) ) X. { 2 } ) oF x. ( D ( subMat1 ` C ) E ) ) e. ( RR ^m ( ( 1 ... ( A - 1 ) ) X. ( 1 ... ( B - 1 ) ) ) ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap c2 cle wbr cmin csn csmat cfv cmul cof simpr simpl syl cfn fzfid xpfi syl2anc 2re a1i eqid id smatrcl gmofmulcl jca simprd ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDVBGZHZEVCGZHZOAPQZHZOBPQZHZVNJAJRLZKLZJBJRLZKLZMZOSZMZDECTUAZLZUBUCZLZIVTNLZGZVOVNWHVMVNUDVOVLWHVOVLWHVOVMVLVMVNUEZVKVLUDUFVOVTOWDVOVQUGGVSUGGVTUGGVOJVPUHVOJVRUHVQVSUIUJOIGVOUKULVOCIWDDEABWDUMVOVMUSWIVMVKUSVKVLUEZVKVIUSVIVJUEZVIVGUSVGVHUEZVGVAUSVAVFUEZVAUSUSUSUTUEUSUNUFUFUFUFUFUFVOVMUTWIVMVKUTWJVKVIUTWKVIVGUTWLVGVAUTWMUSUTUDUFUFUFUFUFVOVMVHWIVMVKVHWJVKVIVHWKVGVHUDUFUFUFVOVMVJWIVMVKVJWJVIVJUDUFUFVOVMVFWIVMVKVFWJVKVIVFWKVIVGVFWLVAVFUDUFUFUFUFUOUPUQURUQUR $.
$}
