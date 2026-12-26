$( stdlib/derivatives/function-on-its-domain, elaborated from corpus/stdlib/derivatives.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  stdlib.derivatives.function-on-its-domain $p |- ( ( A e. ~P RR /\ B : A --> RR ) -> ( dom B C_ RR /\ B : dom B --> RR ) ) $=
    ( cr cpw wcel wf wa cdm wss simpl id syl wceq simpr fdm eqcomd eleq1d mpbid elpwi eqidd feq123d jca ) ACDZEZACBFZGZBHZCIZUGCBFZUFUGUCEZUHUFUDUJUFUDUDUDUEJUDKLUFAUGUCUFUGAUFUEUGAMZUDUENZACBOZLZPZQRUGCSLUFUEUIULUFAUGCCBBUFBTUOUFCTUARUB $.
$}
