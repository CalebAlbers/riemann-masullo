module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-! # The polynomial of a single primary orbital packet

All finite places above a rational prime have integral residue degrees. Their inverse Euler
factors, viewed as operators on the corresponding orbital quotient, therefore involve powers
of one translation. This file records the polynomial decomposition used to treat colliding
Euler samples with jets in (11.3.1.3), p. 494.
-/

public section

namespace RiemannMasullo.Isolated

open Polynomial Module

private theorem packetPolynomial_ker_prod {K E ι : Type*} [Field K] [AddCommGroup E]
    [Module K E] (A : End K E) (S : Finset ι) (P : ι → K[X])
    (hP : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (P i) (P j)) :
    LinearMap.ker (aeval A (∏ i ∈ S, P i)) = ⨆ i ∈ S, LinearMap.ker (aeval A (P i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [show (1 : End K E) = LinearMap.id from rfl]
  | @insert i S hi ih =>
    have hcop : IsCoprime (P i) (∏ j ∈ S, P j) :=
      IsCoprime.prod_right fun j hj ↦
        hP i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    rw [Finset.prod_insert hi, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hcop,
      ih (fun j hj k hk hne ↦ hP j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hne)]
    rw [Finset.iSup_insert]

/-- A polynomial relation for the period shift splits the whole packet into the
bounded-order generalized eigenspaces of its finitely many distinct phases.
Reconstruction: the polynomial here is the product of the shifted Euler factors
in a single packet above one rational prime. No finite-dimensionality assumption is
needed on the ambient quotient. -/
theorem packetPeriod_iSup_genEigenspace_eq_top {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : End ℂ E) (phases : Finset ℂ) (orders : ℂ → ℕ)
    (hA : aeval A (∏ z ∈ phases, (X - C z) ^ orders z) = 0) :
    (⨆ z ∈ phases, A.genEigenspace z (orders z : ℕ∞)) = ⊤ := by
  have hcop (z : ℂ) (_hz : z ∈ phases) (w : ℂ) (_hw : w ∈ phases) (hne : z ≠ w) :
      IsCoprime ((X - C z) ^ orders z) ((X - C w) ^ orders w) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  have hk := packetPolynomial_ker_prod A phases (fun z ↦ (X - C z) ^ orders z) hcop
  rw [hA, LinearMap.ker_zero] at hk
  rw [hk]
  congr 1
  funext z
  simp only [End.genEigenspace_nat, map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one]

open Classical in
/-- The primary packet polynomial has only unit-circle phases. If it annihilates
the period shift, the generalized phase spaces span the entire quotient and form
an independent family. The exponent of each phase is its polynomial multiplicity.
Reconstruction: `d v` is the residue degree at a place over the one rational
prime indexing this packet, and `c v` is the phase of the local uniformizer. -/
theorem packetPeriod_decomposition {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (A : End ℂ E) (places : Finset ι) (d : ι → ℕ) (c : ι → ℂ)
    (hd : ∀ v ∈ places, d v ≠ 0) (hc : ∀ v ∈ places, ‖c v‖ = 1)
    (hA : aeval A (∏ v ∈ places, (X ^ d v - C (c v))) = 0) :
    let P : ℂ[X] := ∏ v ∈ places, (X ^ d v - C (c v))
    (∀ z ∈ P.roots.toFinset, ‖z‖ = 1) ∧
      (⨆ z ∈ P.roots.toFinset, A.genEigenspace z (P.roots.count z : ℕ∞)) = ⊤ ∧
      iSupIndep (fun z : P.roots.toFinset ↦ A.genEigenspace z (P.roots.count (z : ℂ) : ℕ∞)) := by
  intro P
  have hm : Monic P := monic_prod_of_monic places _ fun v hv ↦ monic_X_pow_sub_C _ (hd v hv)
  have hgroup (r : Multiset ℂ) :
      (r.map (fun z ↦ X - C z)).prod = ∏ z ∈ r.toFinset, (X - C z) ^ r.count z := by
    refine Quotient.inductionOn r ?_
    intro l
    simpa using Finset.prod_list_map_count l (fun z ↦ X - C z)
  have hprod : P = ∏ z ∈ P.roots.toFinset, (X - C z) ^ P.roots.count z :=
    ((IsAlgClosed.splits P).eq_prod_roots_of_monic hm).trans (hgroup P.roots)
  refine ⟨?_, packetPeriod_iSup_genEigenspace_eq_top A _ _ ?_, ?_⟩
  · intro z hz
    have hz₀ : P.eval z = 0 := (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hz)
    change (∏ v ∈ places, (X ^ d v - C (c v) : ℂ[X])).eval z = 0 at hz₀
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_C] at hz₀
    obtain ⟨v, hv, he⟩ := Finset.prod_eq_zero_iff.mp hz₀
    have hpow : ‖z‖ ^ d v = (1 : ℝ) ^ d v := by
      simpa [norm_pow, hc v hv] using congrArg norm (sub_eq_zero.mp he)
    exact le_antisymm (le_of_pow_le_pow_left₀ (hd v hv) zero_le_one hpow.le)
      (le_of_pow_le_pow_left₀ (hd v hv) (norm_nonneg z) hpow.ge)
  · rw [← hprod]
    exact hA
  · refine ((A.independent_maxGenEigenspace).comp Subtype.val_injective).mono ?_
    intro z
    exact (A.genEigenspace z).monotone le_top

end RiemannMasullo.Isolated
