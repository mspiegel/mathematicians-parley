$( tests/elaborator/a-sum-of-naturals-for-all/a-factorial-among-real-numbers, elaborated from tests/elaborator/a-sum-of-naturals-for-all.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.a-sum-of-naturals-for-all.a-factorial-among-real-numbers $p |- ( ( 0 ^ 0 ) x. ( exp ` -u 0 ) ) = ( ! ` 0 ) $=
    ( cc0 cexp co cneg ce cfv cmul cfa wceq wtru c1 eqidd oveq1d cc wcel 0cn a1i exp0 syl ax-1cn mulridi eqcomd eqtrd eqtr4d eqeltrd mulm1 oveq2d negcld mulrid mulcld mul01 fveq2d ef0 oveq12d wa jca mul4 eqid fveq2i fac0 eqtri mptru ) AABCZADZEFZGCZAHFZIJVFKVGJVFKKGCZKJVCKVEKGJVCVHKJVCVCVHJAAABJALZMJVCKVHJANOZVCKIVJJPQZARSJVHKVHKIZJKTUAZQZUBZUCUCVOUDJVEKKJVEAEFZKJVDAEJVDAAJVDKDZKGCZAGCZAJVDVQAGCZVSJVDVTVTJVTVDJVJVTVDIJAANVIVKUEAUFSUBJAAVQGVIUGUCJVQVRAGJVRVQJVQNOVRVQIJKKNOZJTQZUHZVQUISUBMUCJVRNOVSAIJVQKWCWBUJVRUKSUCVIUDULVPKIJUMQUCJKLUCUNJVHVHKJVHVHVHGCZVHJKVHKVHGVOVOUNJWDWDVHJWAWAUOZWEUOWDWDIJWEWEJWAWAWBWBUPZWFUPKKKKUQSJVHKVHKGVNJWAVLWBKUISUNUCUCVOUDUCVGKIJVGVGKAAHAURUSUTVAQUDVB $.
$}
