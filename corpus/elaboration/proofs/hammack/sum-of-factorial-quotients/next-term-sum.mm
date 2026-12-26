$( proofs/hammack/sum-of-factorial-quotients/next-term-sum, elaborated from proofs/hammack/sum-of-factorial-quotients.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d b j m $.
  $d A b j m $.
  $d B b j m $.
  proofs.hammack.sum-of-factorial-quotients.next-term-sum $p |- ( ( A e. NN /\ B : NN --> RR ) -> sum_ j e. ( 1 ... ( A + 1 ) ) ( B ` j ) = ( sum_ j e. ( 1 ... A ) ( B ` j ) + ( B ` ( A + 1 ) ) ) ) $=
    ( cn wcel cr wf wa c1 caddc co cfz vb cv cfv csu wceq cuz cz cle wbr w3a 1z a1i simpl id syl nnz nnge1 3jca wb eluz2 mpbird cc simpr adantr elfznn ffvelcdmd recn fveq2d fsump1 vm cbvsumv eqeq1i oveq1i eqeq2i bitri bitr4i mpbid ) ADEZDFBGZHZIAIJKZLKZMNZBOZMPZIALKZVPMPZVMBOZJKZQZVNCNZBOZCPZVRWDCPZVTJKZQZVLVPVTMIAVLAIROZEZISEZASEZIATUAZUBZVLWKWLWMWKVLUCUDVLVJWLVLVJVJVJVKUEZVJUFZUGZAUHUGVLVJWMWQAUIUGUJWJWNUKVLIAULUDUMVLVOVNEZHZVPFEVPUNEWSDFVOBVLVKWRVJVKUOUPWSWRVODEVLWRUOVOVMUQUGURVPUSUGVOVMQZVOVMBWTUFUTVAWBWHUKVLWBVNVBNZBOZVBPZVRXBVBPZVTJKZQZWHWBXCWAQXFVQXCWAVNVPXBMVBVOXAQZVOXABXGUFZUTZVCVDWAXEXCVSXDVTJVRVPXBMVBXIVCVEVFVGWHXCWGQXFWEXCWGVNWDXBCVBWCXAQZWCXABXJUFZUTZVCVDWGXEXCWFXDVTJVRWDXBCVBXLVCVEVFVGVHUDVI $.
$}
