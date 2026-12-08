-- trureturing-ref: e1232e1d7d19b06c360ba2a2ced25cdf56be908e
import Target
import D5.S3.Quantum.TensorNetworks.PeriodicMPSAmbiguityDensity

open scoped BigOperators
open D5.S3.Quantum.TensorNetworks
open PeriodicMPSParentIntersection (rawThree threeColumns gamma wordMatrix wordMatrix_append)
open UniformMPSExpectedDimensionRefutation (traceWord)

private theorem reducedDensity_three (r : ℕ) (A : C10Matrices) :
    c10ReducedDensity 3 (r + 1) (by omega : 3 + (r + 1) = r + 4) (c10Amplitude A) =
      rawThree A r := by
  have columns (u : C10Word 3) (b : C10Word (r + 1)) :
      c10Amplitude A (Fin.append u b ∘ Fin.cast (by omega : r + 4 = 3 + (r + 1))) =
        threeColumns A r u b := by
    have h : r + 4 = 3 + (r + 1) := by omega
    have transport {n m : ℕ} (e : n = m) (w : C10Word m) :
        c10Amplitude A (w ∘ Fin.cast e) = c10Amplitude A w := by
      subst m
      rfl
    rw [transport h]
    change (wordMatrix A (Fin.append u b)).trace = (wordMatrix A b * wordMatrix A u).trace
    rw [wordMatrix_append, Matrix.trace_mul_comm]
  funext u v
  simp only [c10ReducedDensity, rawThree, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [columns, columns]

private theorem threeSiteRecovery (r : ℕ) :
    ∃ U : Set (c10PeriodicStates (r + 4)), U.Nonempty ∧ IsOpen U ∧
      ∀ ψ ∈ U, c10Recovers 3 (r + 1) (by omega) ψ := by
  obtain ⟨P, ⟨A, hA⟩, recover⟩ :=
    PeriodicMPSAmbiguityDensity.three_site_recovery_principal_open r
  let U : Set (c10PeriodicStates (r + 4)) := {ψ | P.eval ψ.val ≠ 0}
  have hOpen : IsOpen U :=
    isOpen_ne.preimage (P.continuous_eval.comp continuous_subtype_val)
  refine ⟨U, ⟨⟨c10Amplitude A, ⟨A, rfl⟩⟩, hA⟩, hOpen, ?_⟩
  rintro ⟨ψ, ⟨T, rfl⟩⟩ (hT : P.eval (c10Amplitude T) ≠ 0) ⟨φ, ⟨S, rfl⟩⟩ hEq
  change c10ReducedDensity 3 (r + 1) (by omega : 3 + (r + 1) = r + 4) (c10Amplitude S) =
    c10ReducedDensity 3 (r + 1) (by omega : 3 + (r + 1) = r + 4) (c10Amplitude T) at hEq
  rw [reducedDensity_three, reducedDensity_three] at hEq
  obtain ⟨z, hz, hPhase⟩ := (recover T S hT).mp hEq
  refine ⟨z, hz, ?_⟩
  have hGamma (M : C10Matrices) : gamma M (r + 4) 1 = c10Amplitude M := by
    funext w
    simp [gamma, wordMatrix, c10Amplitude]
  rwa [hGamma, hGamma] at hPhase

private theorem traceFourthSite {r : ℕ} (ψ : C10Word (r + 4) → ℂ) (u v : C10Word 3) :
    c10ReducedDensity 3 (r + 1) (by omega) ψ u v =
      ∑ i : Fin 2, c10ReducedDensity 4 r (Nat.add_comm 4 r) ψ (Fin.snoc u i) (Fin.snoc v i) := by
  classical
  simp only [c10ReducedDensity]
  rw [← Fintype.sum_prod_type']
  let e : (Fin 2 × C10Word r) ≃ C10Word (r + 1) :=
    Fin.consEquiv (fun _ : Fin (r + 1) => Fin 2)
  symm
  apply Fintype.sum_equiv e
  rintro ⟨i, b⟩
  change ψ _ * star (ψ _) =
    ψ (Fin.append u (Fin.cons i b) ∘ _) * star (ψ (Fin.append v (Fin.cons i b) ∘ _))
  simp only [Fin.append_right_cons, Function.comp_assoc]
  rfl

private theorem recovery_and_disproof :
    (∀ r : ℕ, ∃ U : Set (c10PeriodicStates (r + 4)), U.Nonempty ∧ IsOpen U ∧
      ∀ ψ ∈ U, c10Recovers 4 r (Nat.add_comm 4 r) ψ) ∧ ¬ wishpool_target_prop := by
  constructor
  · intro r
    obtain ⟨U, hU, hOpen, recovers⟩ := threeSiteRecovery r
    refine ⟨U, hU, hOpen, ?_⟩
    intro ψ hψ φ hEq
    apply recovers ψ hψ φ
    funext u v
    rw [traceFourthSite, traceFourthSite, hEq]
  · intro assumed
    obtain ⟨G, _, _, hDense, fails⟩ := assumed 0
    obtain ⟨U, hU, hOpen, recovers⟩ := threeSiteRecovery 0
    obtain ⟨ψ, hψU, hψG⟩ := hDense.inter_open_nonempty U hOpen hU
    exact (fails ψ hψG).2 (recovers ψ hψU)

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  recovery_and_disproof.2
