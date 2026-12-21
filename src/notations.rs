//! The notations the code names, each with its fixed id, and the literals
//! it names, each at its fixed place among its notation's
//! (`formula::notation_id`). A check that asks whether a node is an
//! equation asks `node.notation() == EQUALITY`, an integer compare.
//!
//! The first four are built by the reader and the build themselves, and no
//! record declares them: a letter, a numeral, a term already in kernel
//! form, and a property a binding fills. Every other name is a notation
//! record's (`corpus/db/notation.records`), which `tests/notation_ids.rs`
//! holds, with the literals at the places this table gives them. A pattern
//! a record declares the negation of another, `_ ≠ _`, builds the negation
//! of that one's node, so its literal is no node's and is not named here.

use crate::formula::notation_id::{Known, LiteralId, NotationId, Spelling};

macro_rules! notations {
    ($($id:ident = $n:literal, $name:literal $(, [$($lit:ident = $p:literal, $text:literal),*])?;)*) => {
        $(pub const $id: NotationId = NotationId($n);)*
        $($($(pub const $lit: Spelling = Spelling::new($id, LiteralId($p));)*)?)*
        /// Every notation the code names, at its id.
        pub const KNOWN: &[Known] = &[
            $(Known {
                id: $id,
                name: $name,
                literals: &[$($((LiteralId($p), $text)),*)?],
            }),*
        ];
    };
}

notations! {
    NAME = 0, "name";
    NUMERAL = 1, "numeral";
    LITERAL = 2, "literal";
    PROPERTY_OF = 3, "property-of";
    EQUALITY = 4, "equality", [EQUALS = 1, "="];
    ORDER = 5, "order", [LESS = 1, "<", GREATER = 2, ">", AT_MOST = 3, "≤", AT_LEAST = 4, "≥"];
    MEMBERSHIP = 6, "membership", [IN = 1, "∈"];
    NUMBER_SYSTEMS = 7, "number-systems", [NATURALS = 1, "ℕ", NATURALS0 = 2, "ℕ₀", INTEGERS = 3, "ℤ", RATIONALS = 4, "ℚ", REALS = 5, "ℝ", COMPLEXES = 6, "ℂ"];
    ADDITIVE = 8, "additive", [PLUS = 1, "+", MINUS = 2, "−"];
    MULTIPLICATIVE = 9, "multiplicative", [TIMES = 1, "·", DIVIDED = 2, "/"];
    FOR_ALL = 10, "for-all";
    THERE_IS = 11, "there-is";
    FUNCTION_TYPE = 12, "function-type";
    INTEGER_RANGE = 13, "integer-range";
    CONJUNCTION = 14, "conjunction", [AND = 1, "and"];
    COMMA_CONJUNCTION = 15, "comma-conjunction";
    BICONDITIONAL = 16, "biconditional";
    IMPLICATION = 17, "implication";
    CONDITIONAL = 18, "conditional";
    LOGICAL_NOT = 19, "logical-not";
    APPLICATION = 20, "application";
    APPLICATION_TO_SEVERAL = 21, "application-to-several";
    FUNCTIONS_FROM = 22, "functions-from";
    SUM = 23, "sum";
    SUBGROUP = 24, "subgroup";
    POLYNOMIALS = 25, "polynomials";
    IS_A_POLYNOMIAL = 26, "is-a-polynomial";
    BY_CASES = 27, "by-cases";
    POWER = 28, "power";
    SUPERSCRIPT = 29, "superscript";
    UNARY_MINUS = 30, "unary-minus";
    JUXTAPOSITION = 31, "juxtaposition";
    FOR_ALL_PART = 32, "for-all-part";
    FOR_ALL_SETS = 33, "for-all-sets";
    SUBSET = 34, "subset", [SUBSET_OF = 1, "⊆"];
    ONE_TO_ONE = 35, "one-to-one";
    ONTO = 36, "onto";
    ONE_TO_ONE_ONTO = 37, "one-to-one-onto";
    EXISTS = 38, "exists";
    IS_A_POINT = 39, "is-a-point";
    MOD = 40, "mod";
    FACTORIAL = 41, "factorial";
    POWERSET = 42, "powerset";
    THERE_IS_SOME = 43, "there-is-some";
    FUNCTION_ON = 44, "function-on";
    PRODUCT_OVER = 45, "product-over";
    DISJUNCTION = 46, "disjunction", [OR = 1, "or"];
    SQUARE_ROOT = 47, "square-root";
    PI = 48, "pi";
    EULER = 49, "euler";
    DEGREES = 50, "degrees";
    PLANE = 51, "plane";
    DISTANCE = 52, "distance";
    EQUAL_CHAIN = 53, "equal-chain";
    SET_OPERATIONS = 54, "set-operations", [UNION = 1, "∪", WITHOUT = 2, "∖", INTERSECTION = 3, "∩"];
    PRODUCT = 55, "product";
    REAL_POWER = 56, "real-power";
    ROOT = 57, "root";
    IMAGINARY_UNIT = 58, "imaginary-unit";
    ABSOLUTE_VALUE = 59, "absolute-value";
    CLOSED_INTERVAL = 60, "closed-interval";
    OPEN_INTERVAL = 61, "open-interval";
    SET_BUILDER = 62, "set-builder";
    MAP = 63, "map";
    MAP_OF_SEVERAL = 64, "map-of-several";
    EMPTY_SET = 65, "empty-set";
    SINGLETON = 66, "singleton";
    FINITE = 67, "finite";
    CONGRUENT_MOD = 68, "congruent-mod";
    CARDINALITY = 69, "cardinality";
    COSET = 70, "coset";
    SET_IMAGE = 71, "set-image";
    INDEXED_UNION = 72, "indexed-union";
    INDEXED_INTERSECTION = 73, "indexed-intersection";
    IMAGE = 74, "image";
    GROUP_OPERATION = 75, "group-operation";
    GROUP_INVERSE = 76, "group-inverse";
    LISTED_TWO = 77, "listed-two";
    LISTED_THREE = 78, "listed-three";
    LISTED_FOUR = 79, "listed-four";
    INVERSE = 80, "inverse";
    COMPOSITION = 81, "composition";
    IS_AN_INTEGER_POLYNOMIAL = 82, "is-an-integer-polynomial";
    FLOOR = 83, "floor";
    THERE_ARE = 84, "there-are";
    THERE_ARE_TWO = 85, "there-are-two";
    INTEGRAL = 86, "integral";
    SUM_OVER = 87, "sum-over";
    SERIES = 88, "series";
    POLYNOMIAL_DEGREE = 89, "polynomial-degree";
    SUPREMUM = 90, "supremum";
    TENDS_TO = 91, "tends-to";
    HOLDS_OF = 92, "holds-of";
    BIJECTION = 93, "bijection";
    PAIR = 94, "pair";
    PRODUCT_SET = 95, "product-set";
    APPLICATION_TO_PAIR = 96, "application-to-pair";
    SUM_OVER_CONDITION = 97, "sum-over-condition";
    JOINS = 98, "joins";
    INCIDENT = 99, "incident";
    REAL_MATRICES = 100, "real-matrices";
    COMPLEX_MATRICES = 101, "complex-matrices";
    REAL_VECTORS = 102, "real-vectors";
    COMPLEX_VECTORS = 103, "complex-vectors";
    MATRIX_ENTRY = 104, "matrix-entry";
    VECTOR_ENTRY = 105, "vector-entry";
    MATRIX_PRODUCT = 106, "matrix-product";
    ONE_BY_ONE_PRODUCT = 107, "one-by-one-product";
    IDENTITY_MATRIX = 108, "identity-matrix";
    COLUMN_REPLACED = 109, "column-replaced";
    DETERMINANT = 110, "determinant";
    MATRIX_SUM = 111, "matrix-sum";
    MATRIX_DIFFERENCE = 112, "matrix-difference";
    SCALAR_TIMES_MATRIX = 113, "scalar-times-matrix";
    MATRIX_POWER = 114, "matrix-power";
    ZERO_MATRIX = 115, "zero-matrix";
    MATRIX_SIGMA = 116, "matrix-sigma";
    ADJUGATE = 117, "adjugate";
    PERMUTATIONS = 118, "permutations";
    SIGN = 119, "sign";
    MINOR = 120, "minor";
    TRANSPOSE = 121, "transpose";
    MATRIX_INVERSE = 122, "matrix-inverse";
    TRACE = 123, "trace";
    DOT_PRODUCT = 124, "dot-product";
    MATRIX_NEGATION = 125, "matrix-negation";
    MATRIX_OVER_NUMBER = 126, "matrix-over-number";
    ZERO_VECTOR = 127, "zero-vector";
    DOMAIN = 128, "domain";
    THE_ONE_SUCH_THAT = 129, "the-one-such-that";
    FUNCTION_SUM = 130, "function-sum";
    FUNCTION_DIFFERENCE = 131, "function-difference";
    FUNCTION_PRODUCT = 132, "function-product";
    NUMBER_TIMES_FUNCTION = 133, "number-times-function";
    FUNCTION_PLUS_NUMBER = 134, "function-plus-number";
    NUMBER_PLUS_FUNCTION = 135, "number-plus-function";
    FUNCTION_MINUS_NUMBER = 136, "function-minus-number";
    NUMBER_MINUS_FUNCTION = 137, "number-minus-function";
}
