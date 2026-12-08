import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped BigOperators

abbrev C10Word (n : ℕ) := Fin n → Fin 2

abbrev C10Matrices := Fin 2 → Matrix (Fin 2) (Fin 2) ℂ

/-- Periodic trace amplitudes, using the same two matrices at every site. -/
def c10Amplitude {n : ℕ} (A : C10Matrices) (w : C10Word n) : ℂ :=
  ((List.ofFn fun i => A (w i)).prod).trace

def c10PeriodicStates (n : ℕ) : Set (C10Word n → ℂ) :=
  Set.range (c10Amplitude (n := n))

/-- The raw reduced density matrix on the first `k` sites. -/
noncomputable def c10ReducedDensity {n : ℕ} (k q : ℕ) (h : k + q = n)
    (ψ : C10Word n → ℂ) (u v : C10Word k) : ℂ :=
  ∑ b : C10Word q,
    ψ (Fin.append u b ∘ Fin.cast h.symm) *
      star (ψ (Fin.append v b ∘ Fin.cast h.symm))

def c10SamePhase {n : ℕ} (φ ψ : C10Word n → ℂ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ φ = z • ψ

def c10Recovers {n : ℕ} (k q : ℕ) (h : k + q = n)
    (ψ : c10PeriodicStates n) : Prop :=
  ∀ φ : c10PeriodicStates n,
    c10ReducedDensity k q h φ.val = c10ReducedDensity k q h ψ.val →
      c10SamePhase φ.val ψ.val

/-- The conjectured least length is four. For the lower bound, ambiguity
    at three sites implies ambiguity for every shorter adjacent block by partial trace. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, ∃ G : Set (c10PeriodicStates (r + 4)),
    G.Nonempty ∧ IsOpen G ∧ Dense G ∧
      ∀ ψ ∈ G,
        c10Recovers 4 r (Nat.add_comm 4 r) ψ ∧
        ¬ c10Recovers 3 (r + 1) (by omega) ψ
