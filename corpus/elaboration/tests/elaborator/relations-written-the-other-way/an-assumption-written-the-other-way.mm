$( tests/elaborator/relations-written-the-other-way/an-assumption-written-the-other-way, elaborated from tests/elaborator/relations-written-the-other-way.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.relations-written-the-other-way.an-assumption-written-the-other-way $p |- ( ( A e. RR /\ B e. RR ) -> ( ( A = 0 -> B = 0 ) -> ( -. B = 0 -> -. A = 0 ) ) ) $=
    ( cr wcel wa cc0 wceq wi wn simpr neqcomd eqcomd simpl syl wb eqcom a1i bicomd imbi2d mpbid mpd pm2.21dd ex notbid mpbird pm2.01d syldan ) ACDZBCDZEZAFGZBFGZHZULIZUKIZHUJUMEZUNUOUPUNFBGZIZUOUPUNEBFUPUNJKUPUREZFAGZIZUOUSUTUSUTVAHUTUOHUSUTUOUSUTEZUQUOVBUKUQVBFAUSUTJLVBUMUKUQHVBUSUMUSUTMZUSUPUMUPURMUJUMJNNVBULUQUKVBUQULUQULOVBFBPQRSTUAVBUSURVCUPURJNUBUCUSVAUOUTUSUTUKUTUKOZUSFAPZQZUDZSUEUFVGTUGUCUC $.
$}
