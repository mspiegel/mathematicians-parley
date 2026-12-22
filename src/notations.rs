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
    BY_CASES = 25, "by-cases";
    POWER = 26, "power";
    SUPERSCRIPT = 27, "superscript";
    UNARY_MINUS = 28, "unary-minus";
    JUXTAPOSITION = 29, "juxtaposition";
    FOR_ALL_PART = 30, "for-all-part";
    FOR_ALL_SETS = 31, "for-all-sets";
    SUBSET = 32, "subset", [SUBSET_OF = 1, "⊆"];
    ONE_TO_ONE = 33, "one-to-one";
    ONTO = 34, "onto";
    ONE_TO_ONE_ONTO = 35, "one-to-one-onto";
    EXISTS = 36, "exists";
    IS_A_POINT = 37, "is-a-point";
    MOD = 38, "mod";
    FACTORIAL = 39, "factorial";
    POWERSET = 40, "powerset";
    THERE_IS_SOME = 41, "there-is-some";
    FUNCTION_ON = 42, "function-on";
    PRODUCT_OVER = 43, "product-over";
    DISJUNCTION = 44, "disjunction", [OR = 1, "or"];
    SQUARE_ROOT = 45, "square-root";
    PI = 46, "pi";
    EULER = 47, "euler";
    DEGREES = 48, "degrees";
    PLANE = 49, "plane";
    DISTANCE = 50, "distance";
    EQUAL_CHAIN = 51, "equal-chain";
    SET_OPERATIONS = 52, "set-operations", [UNION = 1, "∪", WITHOUT = 2, "∖", INTERSECTION = 3, "∩"];
    PRODUCT = 53, "product";
    REAL_POWER = 54, "real-power";
    ROOT = 55, "root";
    IMAGINARY_UNIT = 56, "imaginary-unit";
    ABSOLUTE_VALUE = 57, "absolute-value";
    CLOSED_INTERVAL = 58, "closed-interval";
    OPEN_INTERVAL = 59, "open-interval";
    SET_BUILDER = 60, "set-builder";
    MAP = 61, "map";
    MAP_OF_SEVERAL = 62, "map-of-several";
    EMPTY_SET = 63, "empty-set";
    SINGLETON = 64, "singleton";
    FINITE = 65, "finite";
    CONGRUENT_MOD = 66, "congruent-mod";
    CARDINALITY = 67, "cardinality";
    COSET = 68, "coset";
    SET_IMAGE = 69, "set-image";
    INDEXED_UNION = 70, "indexed-union";
    INDEXED_INTERSECTION = 71, "indexed-intersection";
    IMAGE = 72, "image";
    GROUP_OPERATION = 73, "group-operation";
    GROUP_INVERSE = 74, "group-inverse";
    LISTED_TWO = 75, "listed-two";
    LISTED_THREE = 76, "listed-three";
    LISTED_FOUR = 77, "listed-four";
    INVERSE = 78, "inverse";
    COMPOSITION = 79, "composition";
    FLOOR = 80, "floor";
    THERE_ARE = 81, "there-are";
    THERE_ARE_TWO = 82, "there-are-two";
    INTEGRAL = 83, "integral";
    SUM_OVER = 84, "sum-over";
    SERIES = 85, "series";
    POLYNOMIAL_DEGREE = 86, "polynomial-degree";
    SUPREMUM = 87, "supremum";
    TENDS_TO = 88, "tends-to";
    HOLDS_OF = 89, "holds-of";
    BIJECTION = 90, "bijection";
    PAIR = 91, "pair";
    PRODUCT_SET = 92, "product-set";
    APPLICATION_TO_PAIR = 93, "application-to-pair";
    SUM_OVER_CONDITION = 94, "sum-over-condition";
    JOINS = 95, "joins";
    INCIDENT = 96, "incident";
    REAL_MATRICES = 97, "real-matrices";
    COMPLEX_MATRICES = 98, "complex-matrices";
    REAL_VECTORS = 99, "real-vectors";
    COMPLEX_VECTORS = 100, "complex-vectors";
    MATRIX_ENTRY = 101, "matrix-entry";
    VECTOR_ENTRY = 102, "vector-entry";
    MATRIX_PRODUCT = 103, "matrix-product";
    ONE_BY_ONE_PRODUCT = 104, "one-by-one-product";
    IDENTITY_MATRIX = 105, "identity-matrix";
    COLUMN_REPLACED = 106, "column-replaced";
    DETERMINANT = 107, "determinant";
    MATRIX_SUM = 108, "matrix-sum";
    MATRIX_DIFFERENCE = 109, "matrix-difference";
    SCALAR_TIMES_MATRIX = 110, "scalar-times-matrix";
    MATRIX_POWER = 111, "matrix-power";
    ZERO_MATRIX = 112, "zero-matrix";
    MATRIX_SIGMA = 113, "matrix-sigma";
    ADJUGATE = 114, "adjugate";
    PERMUTATIONS = 115, "permutations";
    SIGN = 116, "sign";
    MINOR = 117, "minor";
    TRANSPOSE = 118, "transpose";
    MATRIX_INVERSE = 119, "matrix-inverse";
    TRACE = 120, "trace";
    DOT_PRODUCT = 121, "dot-product";
    MATRIX_NEGATION = 122, "matrix-negation";
    MATRIX_OVER_NUMBER = 123, "matrix-over-number";
    ZERO_VECTOR = 124, "zero-vector";
    DOMAIN = 125, "domain";
    THE_ONE_SUCH_THAT = 126, "the-one-such-that";
    FUNCTION_SUM = 127, "function-sum";
    FUNCTION_DIFFERENCE = 128, "function-difference";
    FUNCTION_PRODUCT = 129, "function-product";
    NUMBER_TIMES_FUNCTION = 130, "number-times-function";
    FUNCTION_PLUS_NUMBER = 131, "function-plus-number";
    NUMBER_PLUS_FUNCTION = 132, "number-plus-function";
    FUNCTION_MINUS_NUMBER = 133, "function-minus-number";
    NUMBER_MINUS_FUNCTION = 134, "number-minus-function";
}
