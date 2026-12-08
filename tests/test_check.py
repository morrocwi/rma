# SPDX-FileCopyrightText: 2026 Yaoharee Lahtee
# SPDX-License-Identifier: MIT

import importlib
import json
import runpy
import sys

import pytest

import rma

EXPECTED = {
    "associativity": 64,
    "composition": 1296,
    "controls": 32,
    "covariance": 108,
    "ledger": 4,
    "rotation": 3,
    "scalar": 300,
}


def test_cli(capsys: pytest.CaptureFixture[str]) -> None:
    sys.modules.pop("rma.check", None)
    runpy.run_module("rma.check", run_name="__main__")
    assert json.loads(capsys.readouterr().out) == EXPECTED


def test_diagnostic_failure() -> None:
    check = importlib.import_module("rma.check")
    with pytest.raises(ArithmeticError, match="negative control"):
        check._require(False, "negative control")


def test_public_api_inventory() -> None:
    assert rma.__version__ == "1.0.0rc1"
    expected = {
        "BasisCertificate", "FiniteSystem", "Rect", "Refusal", "admit",
        "basis_certificate", "form_certificate", "lift", "quadratic_decode",
        "residual", "section", "witness_seeds",
        "Operator", "add", "aggregate", "change_basis", "compose",
        "decode", "equivalence", "fold_word", "identity", "linear_sufficient",
        "matmul", "matrix", "matvec", "metric", "pullback", "quadratic",
        "query_basis", "rational", "rotation_factor", "run_field", "scalar_step",
        "scale", "transpose", "vector",
    }
    assert set(rma.__all__) == expected
    assert all(callable(getattr(rma, name)) for name in expected)
