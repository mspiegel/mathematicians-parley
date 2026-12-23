$( tests/elaborator/real-arithmetic-trigonometry/a-sine-said-once, elaborated from tests/elaborator/real-arithmetic-trigonometry.proof by parley build.
   Nothing here is assumed.
   Checked against a set.mm of 52,144 assertions, sha256
   72774acaf9f7fcbb79696a50f36c2f695f747e0ccc4d5dd4785e8d3f20bd6b21. $)

$[ stdlib/definitions.mm $]

${
  tests.elaborator.real-arithmetic-trigonometry.a-sine-said-once $p |- ( A e. RR -> ( A x. ( sin ` ( _pi / 6 ) ) ) = ( ( sin ` ( _pi / 6 ) ) x. A ) ) $=
    ( cr wcel cpi c6 cdiv co csin cfv cmul c1 cexp cc wceq id recn syl exp1 eqcomd cn0 1nn0 a1i expcld mullid eqtrd pire 6re cc0 wne 6ne0 redivcld resincld recnd oveq12d wa ax-1cn jca mul4 mulridi eqidd mulcom syl2anc eqtr4d ) ABCZADEFGZHIZJGZKAKLGZVFKLGZJGZJGZVFAJGZVDVGKVHJGZKVIJGZJGZVKVDAVMVFVNJVDAVHVMVDVHAVDAMCZVHANZVDVDVPVDOZAPZQZARZQZSZVDVMVHVDVHMCZVMVHNZVDAKVTKTCZVDUAUBZUCZVHUDZQZSZUEZVDVFVIVNVDVIVFVDVFMCZVIVFNZVDVFVDVEVDDEDBCZVDUFUBZEBCZVDUGUBZEUHUIZVDUJUBZUKZULZUMZVFRZQZSZVDVNVIVDVIMCZVNVINZVDVFKXCWGUCZVIUDZQZSZUEZUNVDVOKKJGZVJJGZVKVDKMCZWDUOZXPXGUOZUOVOXONVDXQXRVDXPWDXPVDUPUBZWHUQZVDXPXGXSXIUQZUQKVHKVIURQVDXNKVJVJJXNKNZVDKUPUSZUBZVDVJUTUNUEUEVDVLVNVMJGZVKVDVFVNAVMJXMWLUNVDYEXNVIVHJGZJGZVKVDXRXQUOYEYGNVDXRXQYAXTUQKVIKVHURQVDXNKYFVJJYDVDXGWDYFVJNXIWHVIVHVAVBUNUEUEVC $.
$}
