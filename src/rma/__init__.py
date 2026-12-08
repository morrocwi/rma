# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT
"""Exact retained matrix algebra."""

from .certificates import (
    BasisCertificate,
    Rect,
    basis_certificate,
    form_certificate,
    lift,
    quadratic_decode,
    residual,
    section,
    witness_seeds,
)
from .core import (
    Operator,
    add,
    aggregate,
    change_basis,
    compose,
    equivalence,
    identity,
    matmul,
    matrix,
    matvec,
    pullback,
    quadratic,
    rational,
    scale,
    transpose,
    vector,
)
from .field import fold_word, run_field
from .quotient import FiniteSystem, Refusal, admit
from .readout import decode, linear_sufficient, query_basis
from .scalar import metric, rotation_factor, scalar_step

__version__ = "1.0.0rc1"

__all__ = [
    "BasisCertificate", "FiniteSystem", "Rect", "Refusal", "admit",
    "basis_certificate", "form_certificate", "lift", "quadratic_decode",
    "residual", "section", "witness_seeds",
    "Operator", "add", "aggregate", "change_basis", "compose",
    "decode", "equivalence", "fold_word", "identity", "linear_sufficient",
    "matmul", "matrix", "matvec", "metric", "pullback", "quadratic",
    "query_basis", "rational", "rotation_factor", "run_field", "scalar_step",
    "scale", "transpose", "vector",
]
