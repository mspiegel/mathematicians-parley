$( tests/stdlib/logarithms/ln-power, elaborated from tests/stdlib/logarithms.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.stdlib.logarithms.ln-power $p |- ( ( ( A e. RR /\ B e. ZZ ) /\ 0 < A ) -> ( log ` ( A ^ B ) ) = ( B x. ( log ` A ) ) ) $=
    ( cr wcel cz wa cc0 clt wbr cexp co clog cfv cmul wceq w3a simpl id syl simpr 3jca expgt0 crp jca wb elrp a1i mpbird relogexp simprd ) ACDZBEDZFZGAHIZFZGABJKZHIZUPLMZBALMZNKZOZUOUQVAUOUKULUNPUQUOUKULUNUOUMUKUMUNQZUMUKUKUKULQZUKRZSZSZUOUMULVBUKULTZSZUMUNTZUAABUBSUOAUCDZULFVAUOVJULUOVJUKUNFZUOUKUNVFVIUDVJVKUEUOAUFUGUHVHUDABUISUDUJ $.
$}
