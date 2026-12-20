$( tests/stdlib/geometry/off-line-through, elaborated from tests/stdlib/geometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 51,256 assertions, sha256
   0d7fb3e59afff60f4cec2287cbb616bf651bbfbf2356a611a43a5c98b5e0462d. $)

$[ stdlib/proved.mm $]

${
  tests.stdlib.geometry.off-line-through $p |- ( ( ( ( ( ( ( ( ( A e. CC /\ B e. CC ) /\ C e. CC ) /\ D e. CC ) /\ -. A = B ) /\ -. A = C ) /\ -. ( A = B \/ ( ( C - A ) / ( B - A ) ) e. RR ) ) /\ ( A = C \/ ( ( D - A ) / ( C - A ) ) e. RR ) ) /\ -. D = A ) -> -. ( A = B \/ ( ( D - A ) / ( B - A ) ) e. RR ) ) $=
    ( cc wcel wa wceq wn cmin co cdiv cr wo wne simpl id syl simpr jca wb df-ne a1i mpbird gofflinethru ) AEFZBEFZGZCEFZGZDEFZGZABHZIZGZACHZIZGZUMCAJKZBAJKZLKZMFZNZIZGZUPDAJKZUSLKZMFZNZGZDAHZIZGZULVDGZVIGZDAOZGUMVFUTLKMFNIVMVOVPVMVNVIVMULVDVMUJUKVMUHUIVMUFUGVMVJUFVJVLPZVJVEUFVEVIPZVEURUFURVDPZURUOUFUOUQPZUOULUFULUNPZULUJUFUJUKPZUJUHUFUHUIPZUHUFUFUFUGPUFQRRRRRRRRVMVJUGVQVJVEUGVRVEURUGVSURUOUGVTUOULUGWAULUJUGWBUJUHUGWCUFUGSRRRRRRRTVMVJUIVQVJVEUIVRVEURUIVSURUOUIVTUOULUIWAULUJUIWBUHUISRRRRRRTVMVJUKVQVJVEUKVRVEURUKVSURUOUKVTUOULUKWAUJUKSRRRRRTVMVJVDVQVJVEVDVRURVDSRRTVMVJVIVQVEVISRTVMVPVLVJVLSVPVLUAVMDAUBUCUDTBACDUER $.
$}
