$( stdlib/trigonometry/cos-of-abs, elaborated from corpus/stdlib/trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  stdlib.trigonometry.cos-of-abs $p |- ( A e. RR -> ( cos ` ( abs ` A ) ) = ( cos ` A ) ) $=
    ( cr wcel cc0 cle wbr cabs cfv ccos wceq clt wa simpl id syl simpr jca absid fveq2d cneg 0re a1i wi ltle imp mpd absnid cc recn cosneg eqtrd wo lelttric mpjaodan ) ABCZDAEFZAGHZIHZAIHZJADKFZUOUPLZUQAIVAVAUQAJVAUOUPVAUOUOUOUPMUONZOUOUPPQAROSUOUTLZURATZIHZUSVCUQVDIVCUOADEFZLUQVDJVCUOVFVCUOUOUOUTMZVBOZVCUODBCZLZUTLZVFVCVJUTVCUOVIVHVIVCUAUBQUOUTPQVKVFUCVCVJUTVFADUDUEUBUFQAUGOSVCAUHCZVEUSJVCUOVLVHAUIOAUJOUKUOVIUOLUPUTULUOVIUOVIUOUAUBVBQDAUMOUN $.
$}
