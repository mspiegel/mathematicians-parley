$( tests/elaborator/case-conditions-as-their-lines-say-them/a-condition-held-turned, elaborated from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  tests.elaborator.case-conditions-as-their-lines-say-them.a-condition-held-turned $p |- ( ( A e. RR /\ 0 = A ) -> if ( A = 0 , 1 , A ) = 1 ) $=
    ( cr wcel cc0 wceq wa vk cv vm c1 cif cmpt wex cvv reex a1i mptexg syl elisset cfv simpr fveq1d eqid id eqeq1d eqidd ifbieq12d simpl 1ex elex jca ifexg fvmptd3 eqtrd eqcomd iftrue bitrd mpbid ex exlimdv mpd ) ABCZDAEZFZGHZIBIHZDEZJVFKZLZEZGMZADEZJAKZJEZVDVINCZVKVDBNCZVOVPVDOPIBVHNQRGVINSRVDVJVNGVDVJVNVDVJFZAVETZJEZVNVQVRVMJVQVRAVITZVMVQAVEVIVDVJUAZUBZVQIAVHVMBVINVIUCZVFAEZVGVLJVFJAWDVFADWDUDZUEZWDJUFZWEUGZVQVDVBVDVJUHZVDVBVBVBVCUHZVBUDZRZRZVQJNCZANCZFVMNCZVQWNWOWNVQUIPZVQVDWOWIVDVBWOWLABUJRRUKVLJANNULRUMUNVQVLVNVQDAVQVDVCWIVBVCUARUOVLJAUPRUNVQVSVTJEVNVQVRVTJWBUEVQVTVMJVQIAVHVMBVINWCWHWMVQWNVBFWPVQWNVBWQWMUKVLJANBULRUMUEUQURUSUTVA $.
$}
