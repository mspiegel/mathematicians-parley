$( tests/elaborator/matrix-membership/a-minor-among-matrices, elaborated from tests/elaborator/matrix-membership.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.elaborator.matrix-membership.a-minor-among-matrices $p |- ( ( ( ( ( ( ( A e. NN /\ B e. NN ) /\ C e. ( RR ^m ( ( 1 ... A ) X. ( 1 ... B ) ) ) ) /\ D e. ( 1 ... A ) ) /\ E e. ( 1 ... B ) ) /\ 2 <_ A ) /\ 2 <_ B ) -> ( ( ( ( 1 ... ( A - 1 ) ) X. ( 1 ... ( B - 1 ) ) ) X. { 2 } ) oF x. ( D ( subMat1 ` C ) E ) ) e. ( RR ^m ( ( 1 ... ( A - 1 ) ) X. ( 1 ... ( B - 1 ) ) ) ) ) $=
    ( cn wcel wa cr c1 cfz co cxp cmap c2 cle wbr cmin csn csmat cfv cmul cof simpr simpl syl cfn fzfid xpfi syl2anc 2re a1i eqid id smatrcl gmofmulcl jca simprd ) AFGZBFGZHZCIJAKLZJBKLZMZNLZGZHZDVBGZHZEVCGZHZOAPQZHZOBPQZHZVNJAJRLZKLZJBJRLZKLZMZOSZMZDECTUAZLZUBUCZLZIVTNLZGZVOVNWHVMVNUDVOVLWHVOVLWHVOVMVLVMVNUEZVKVLUDUFVOVTOWDVOVQUGGVSUGGVTUGGVOJVPUHVOJVRUHVQVSUIUJOIGVOUKULVOCIWDDEABWDUMVOVMUSWIVMVKUSVKVLUEZVKVIUSVIVJUEZVIVGUSVGVHUEZVGVAUSVAVFUEZVAUSUSUSUTUEUSUNUFUFUFUFUFUFVOVMUTWIVMVKUTWJVKVIUTWKVIVGUTWLVGVAUTWMUSUTUDUFUFUFUFUFVOVMVHWIVMVKVHWJVKVIVHWKVGVHUDUFUFUFVOVMVJWIVMVKVJWJVIVJUDUFUFVOVMVFWIVMVKVFWJVKVIVFWKVIVGVFWLVAVFUDUFUFUFUFUOUPUQURUQUR $.
$}
