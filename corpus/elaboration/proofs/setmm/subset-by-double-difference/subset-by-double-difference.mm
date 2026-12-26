$( proofs/setmm/subset-by-double-difference/subset-by-double-difference, elaborated from proofs/setmm/subset-by-double-difference.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/proved.mm $]
$[ stdlib/sets/subset-antisymmetric.mm $]

${
  $d k m $.
  $d A k m $.
  $d B k m $.
  proofs.setmm.subset-by-double-difference.subset-by-double-difference $p |- ( ( A e. _V /\ B e. _V ) -> ( A C_ B <-> ( B \ ( B \ A ) ) = A ) ) $=
    ( cvv wcel wa wss cdif wceq simpl simpr syl difexg id jca vm cv wral wn wb eldif a1i mpbid mpbird simprd pm2.21dd ex pm2.18d ralrimiva dfss3 vk ssel2 pm2.01d stdlib.sets.subset-antisymmetric cpw difss gsspw eleq1d elpwi impbida ) ACDZBCDZEZABFZBBAGZGZAHZVBVCEZVECDZUTEZVEAFZEZAVEFZEVFVGVKVLVGVIVJVGVHUTVGVAVHVGVBVAVBVCIZUTVAJZKBVDCLKVGVBUTVMVBUTUTUTVAIUTMKKNVGVJOPZADZOVEQZVGVPOVEVGVOVEDZEZVPVSVPRZVPVSVTEZVOVDDZVPWAWBVOBDZVTEZWAWCVTWAWCWBRZEZWCWAVRWFWAVSVRVSVTIZVGVRJZKZVRWFSZWAVOBVDTZUAZUBZWCWEIKVSVTJNWBWDSWAVOBATUAUCWAWCWEWMUDUEUFUGUHVJVQSVGOVEAUIUAUCNVGVLUJPZVEDZUJAQZVGWOUJAVGWNADZEZWOWNBDZWNVDDZRZEZWRWSXAWRVCWQEWSWRVCWQWRVGVCVGWQIVBVCJKVGWQJZNABWNUKKWRWTWRWTXAWRWTEZWQXAXDWRWQWRWTIXCKXDWSWQRZXDWTWSXEEZWRWTJWTXFSXDWNBATUAUBUDUEUFULNWOXBSWRWNBVDTUAUCUHVLWPSVGUJAVEUIUAUCNVEAUMKVBVFEZABUNZDZVCXGVEXHDZXIXGVAVEBFZEXJXGVAXKXGVBVAVBVFIVNKXKXGBVDUOUANVEBCUPKXGVEAXHVBVFJUQUBABURKUS $.
$}
