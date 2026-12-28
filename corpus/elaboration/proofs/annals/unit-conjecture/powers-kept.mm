$( proofs/annals/unit-conjecture/powers-kept, elaborated from proofs/annals/unit-conjecture.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ proofs/annals/unit-conjecture/square.mm $]
$[ proofs/annals/unit-conjecture/minus-two.mm $]
$[ proofs/annals/unit-conjecture/inverse-kept.mm $]

${
  $d g h $.
  $d A g h $.
  $d B g h $.
  $d C g h $.
  $d D g h $.
  proofs.annals.unit-conjecture.powers-kept $p |- ( ( ( ( ( A e. Grp /\ B e. Grp ) /\ C : ( Base ` A ) --> ( Base ` B ) ) /\ A. g e. ( Base ` A ) A. h e. ( Base ` A ) ( C ` ( g ( +g ` A ) h ) ) = ( ( C ` g ) ( +g ` B ) ( C ` h ) ) ) /\ D e. ( Base ` A ) ) -> ( ( C ` ( 2 ( .g ` A ) D ) ) = ( 2 ( .g ` B ) ( C ` D ) ) /\ ( C ` ( -u 2 ( .g ` A ) D ) ) = ( -u 2 ( .g ` B ) ( C ` D ) ) ) ) $=
    ( cgrp wcel wa cbs cfv wf cv cplusg co wceq wral c2 cmg cneg simpl id syl simpr jca proofs.annals.unit-conjecture.square fveq2d wi oveq1d eqeq12d ralbidva rspcv mpd oveq2d eqtrd ffvelcdm syl2anc eqcomd cminusg proofs.annals.unit-conjecture.minus-two cz w3a 2z a1i 3jca eqid mulgcl proofs.annals.unit-conjecture.inverse-kept ) AGHZBGHZIZAJKZBJKZCLZIZEMZFMZANKZOZCKZVPCKZVQCKZBNKZOZPZFVLQZEVLQZIZDVLHZIZRDASKZOZCKZRDCKZBSKZOZPRTZDWKOZCKZWQWNWOOZPWJWMWNWNWCOZWPWJWMDDVROZCKZXAWJWLXBCWJVIWIIZWLXBPZWJVIWIWJWHVIWHWIUAZWHVOVIVOWGUAZVOVKVIVKVNUAZVKVIVIVIVJUAZVIUBZUCZUCZUCZUCZWHWIUDZUEZADUFZUCZUGZWJDVQVROZCKZWNWBWCOZPZFVLQZXCXAPZWJWGYDWJWHWGXFVOWGUDZUCZWJWIWGYDUHZXOWFYDEDVLVPDPZWEYCFVLYIVQVLHZIZVTYAWDYBYKVSXTCYKVPDVQVRYKYIYIYIYJUAZYIUBZUCZUIZUGZYKWAWNWBWCYKVPDCYNUGZUIZUJZUKZULZUCZUMZWJWIYDYEUHZXOYCYEFDVLVQDPZYAXCYBXAUUEXTXBCUUEVQDDVRUUEUBZUNZUGZUUEWBWNWNWCUUEVQDCUUFUGZUNZUJZULZUCZUMZUOZWJWPXAWJVJWNVMHZIZWPXAPZWJVJUUPWJWHVJXFWHVOVJXGVOVKVJXHVIVJUDZUCZUCZUCZWJVNWIUUPWJWHVNXFWHVOVNXGVKVNUDZUCZUCZXOVLVMDCUPZUQZUEZBWNUFZUCZURZUOZWJWSWPBUSKZKZWTWJWSWMUVMKZUVNWJWSWLAUSKZKZCKZUVOWJWRUVQCWJXDWRUVQPXPADUTUCUGWJWHWLVLHZIUVRUVOPWJWHUVSWJVOWGWJVKVNWJVIVJXNUVBUEUVEUEYGUEWJVIRVAHZWIVBUVSWJVIUVTWIXNUVTWJVCVDXOVEVLWKARDVLVFWKVFVGUCUEABCWLEFVHUCUOWJWMWPUVMUVLUGUOWJWTUVNWJUUQWTUVNPUVHBWNUTUCURUOUE $.
$}
