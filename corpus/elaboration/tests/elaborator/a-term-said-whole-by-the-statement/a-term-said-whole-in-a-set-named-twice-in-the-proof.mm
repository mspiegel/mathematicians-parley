$( tests/elaborator/a-term-said-whole-by-the-statement/a-term-said-whole-in-a-set-named-twice-in-the-proof, elaborated from tests/elaborator/a-term-said-whole-by-the-statement.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  $d k m $.
  $d A k m $.
  tests.elaborator.a-term-said-whole-by-the-statement.a-term-said-whole-in-a-set-named-twice-in-the-proof $p |- ( ( ( A e. RR /\ ( abs ` A ) e. ZZ ) /\ 0 <_ A ) -> A e. ZZ ) $=
    ( cr wcel cabs cfv cz wa cc0 cle wbr vm cv wceq wex cvv zex a1i elisset syl vk vex simpl simpr id jca absid eleq1d mpbid ex exlimdv mpd ) ABCZADEZFCZGZHAIJZGZKLZFMZKNZAFCZUQFOCZUTVBUQPQKFORSUQUSVAKUQUSVAUQUSGZTLZURMZTNZVAVCUROCZVFVGVCKUAQTURORSVCVEVATVCVEVAVCVEGZUNVAVHVCUNVCVEUBZVCUQUNUQUSUBZUQUOUNUOUPUBZULUNUCSSSVHUMAFVHULUPGUMAMVHULUPVHVCULVIVCUQULVJUQUOULVKUOULULULUNUBULUDSSSSVHVCUPVIVCUQUPVJUOUPUCSSUEAUFSUGUHUIUJUKUIUJUK $.
$}
