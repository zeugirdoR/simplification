"""
Python / Jupyter / SageMath bindings for `sim-core` (Rissanen MDL Simplifier in Rust).

Usage in Python or SageMath:
    from sim_rs import Sim, SimSession

    res = Sim("sqrt((a^3 - b^3)/(a - b) + a*b)", positive=["a", "b"])
    print(res.plain, res.latex)
"""

from __future__ import annotations
import ctypes
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple


def _find_lib() -> Path:
    root = Path(__file__).resolve().parents[2]
    for profile in ("release", "debug"):
        cand = root / "target" / profile / "libsim_ffi.so"
        if cand.exists():
            return cand
    raise FileNotFoundError(
        f"Could not find libsim_ffi.so under {root / 'target'}. Run `cargo build --release -p sim-ffi`."
    )


_LIB: Optional[ctypes.CDLL] = None


def _get_lib() -> ctypes.CDLL:
    global _LIB
    if _LIB is None:
        lib = ctypes.CDLL(str(_find_lib()))
        lib.sim_session_new.argtypes = [ctypes.c_bool]
        lib.sim_session_new.restype = ctypes.c_void_p

        lib.sim_session_free.argtypes = [ctypes.c_void_p]
        lib.sim_session_free.restype = None

        lib.sim_string_free.argtypes = [ctypes.c_void_p]
        lib.sim_string_free.restype = None

        lib.sim_assume_symbol.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_double,
            ctypes.c_bool,
            ctypes.c_double,
            ctypes.c_bool,
            ctypes.c_bool,
            ctypes.c_bool,
        ]
        lib.sim_assume_symbol.restype = None

        lib.sim_add_equiv_rule.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_double,
        ]
        lib.sim_add_equiv_rule.restype = ctypes.c_bool

        lib.sim_add_directed_rule.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_double,
        ]
        lib.sim_add_directed_rule.restype = ctypes.c_bool

        lib.sim_simplify_expr.argtypes = [
            ctypes.c_void_p,
            ctypes.c_char_p,
            ctypes.c_size_t,
            ctypes.c_size_t,
            ctypes.c_double,
            ctypes.c_bool,
            ctypes.c_bool,
            ctypes.c_uint64,
        ]
        lib.sim_simplify_expr.restype = ctypes.c_void_p
        _LIB = lib
    return _LIB


@dataclass
class SimOutput:
    plain: str
    latex: str
    initial_energy: float
    final_energy: float
    dictionary: Dict[str, str]

    def __repr__(self) -> str:
        if self.dictionary:
            defs = ", ".join(f"{k} := {v}" for k, v in self.dictionary.items())
            return f"{self.plain}  [where {defs}]"
        return self.plain

    def _repr_latex_(self) -> str:
        """Automatic rich LaTeX rendering inside Jupyter & SageMath notebooks!"""
        if self.dictionary:
            defs = r",\;\; ".join(f"{k} = {v}" for k, v in self.dictionary.items())
            return rf"$\displaystyle {self.latex} \quad \left({defs}\right)$"
        return rf"$\displaystyle {self.latex}$"


class SimSession:
    """Persistent Rust `Sim` session allowing custom rules and symbol domain assumptions."""

    def __init__(self, include_ant: bool = True) -> None:
        self._lib = _get_lib()
        self._ptr = self._lib.sim_session_new(include_ant)

    def __del__(self) -> None:
        if getattr(self, "_ptr", None):
            self._lib.sim_session_free(self._ptr)
            self._ptr = None

    def assume(
        self,
        symbol: str,
        *,
        gt: Optional[float] = None,
        lt: Optional[float] = None,
        positive: bool = False,
        integer: bool = False,
    ) -> "SimSession":
        has_lb = gt is not None
        lb = float(gt) if has_lb else 0.0
        has_ub = lt is not None
        ub = float(lt) if has_ub else 0.0
        pos = positive or (has_lb and lb > 0.0)
        self._lib.sim_assume_symbol(
            self._ptr,
            symbol.encode("utf-8"),
            lb,
            has_lb,
            ub,
            has_ub,
            pos,
            integer,
        )
        return self

    def add_equiv(self, name: str, lhs: str, rhs: str, weight: float = 1.5) -> "SimSession":
        ok = self._lib.sim_add_equiv_rule(
            self._ptr,
            name.encode("utf-8"),
            lhs.encode("utf-8"),
            rhs.encode("utf-8"),
            weight,
        )
        if not ok:
            raise ValueError(f"Failed to parse equivalence rule {name}: {lhs} <=> {rhs}")
        return self

    def add_rule(self, name: str, lhs: str, rhs: str, weight: float = 2.0) -> "SimSession":
        ok = self._lib.sim_add_directed_rule(
            self._ptr,
            name.encode("utf-8"),
            lhs.encode("utf-8"),
            rhs.encode("utf-8"),
            weight,
        )
        if not ok:
            raise ValueError(f"Failed to parse directed rule {name}: {lhs} => {rhs}")
        return self

    def simplify(
        self,
        expr: object,
        *,
        steps: int = 2000,
        replicas: int = 6,
        multiplier: float = 2.0,
        two_part_mdl: bool = False,
        universal_mdl: bool = False,
        seed: int = 42,
    ) -> SimOutput:
        raw_ptr = self._lib.sim_simplify_expr(
            self._ptr,
            str(expr).encode("utf-8"),
            steps,
            replicas,
            float(multiplier),
            two_part_mdl,
            universal_mdl,
            seed,
        )
        try:
            text = ctypes.cast(raw_ptr, ctypes.c_char_p).value.decode("utf-8")
        finally:
            self._lib.sim_string_free(raw_ptr)

        parts = text.split("\t")
        if parts[0] != "OK":
            raise ValueError(f"Sim error: {parts[1] if len(parts) > 1 else text}")
        _, plain, latex, init_e, final_e, dict_raw = parts
        d: Dict[str, str] = {}
        if dict_raw:
            for item in dict_raw.split("; "):
                if ":=" in item:
                    k, v = item.split(":=", 1)
                    d[k] = v
        return SimOutput(
            plain=plain,
            latex=latex,
            initial_energy=float(init_e),
            final_energy=float(final_e),
            dictionary=d,
        )


def Sim(
    expr: object,
    *,
    steps: int = 2000,
    replicas: int = 6,
    multiplier: float = 2.0,
    two_part_mdl: bool = False,
    universal_mdl: bool = False,
    positive: Optional[List[str]] = None,
    bounds: Optional[Dict[str, Tuple[Optional[float], Optional[float]]]] = None,
    seed: int = 42,
) -> SimOutput:
    """Drop-in fast Rust counterpart to `Sim(ex, ...)` for Python, SymPy, and SageMath."""
    sess = SimSession(include_ant=True)
    for sym in positive or []:
        sess.assume(sym, positive=True)
    for sym, (lb, ub) in (bounds or {}).items():
        sess.assume(sym, gt=lb, lt=ub)
    return sess.simplify(
        expr,
        steps=steps,
        replicas=replicas,
        multiplier=multiplier,
        two_part_mdl=two_part_mdl,
        universal_mdl=universal_mdl,
        seed=seed,
    )
