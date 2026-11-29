module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Exact readout of a fixed-box orbital mode

A compact-time modal projection preserves the smooth box. If the packet jets
separate that smooth mode, the cardinal lifts reconstruct its projection.
The equality extends by continuity to the completed quotient.
-/

public section

namespace RiemannMasullo.Isolated

/-- Paper: (11.3.1.3), p. 494. Smooth joint separation and a finite family of
cardinals identify a completed frequency projection with its jet synthesis. -/
theorem packetMode_eq_sum_cardinals
    {𝕜 Q J : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [Fintype J] [DecidableEq J]
    (W : Submodule 𝕜 Q) (hDense : Dense (W : Set Q))
    (P : Q →L[𝕜] Q) (hP : P.comp P = P)
    (hPreserves : ∀ x ∈ W, P x ∈ W)
    (L : J → Q →L[𝕜] 𝕜) (b : J → Q)
    (hb : ∀ j, b j ∈ W) (hbP : ∀ j, P (b j) = b j)
    (hCardinal : ∀ i j, L i (b j) = if i = j then 1 else 0)
    (hSeparate : ∀ x ∈ W, P x = x → (∀ i, L i x = 0) → x = 0) :
    P = ∑ j, ((L j).comp P).smulRight (b j) := by
  let S : Q →L[𝕜] Q := ∑ j, ((L j).comp P).smulRight (b j)
  have hS (x : Q) : S x = ∑ j, L j (P x) • b j := by
    simp [S]
  apply DFunLike.ext'
  apply Continuous.ext_on hDense P.continuous S.continuous
  intro x hx
  have hfix : P (P x) = P x :=
    congrArg (fun T : Q →L[𝕜] Q ↦ T x) hP
  have hfixS : P (S x) = S x := by
    simp [hS, map_sum, hbP]
  have hSW : S x ∈ W := by
    rw [hS]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ (hb j)
  have hjet (i : J) : L i (S x) = L i (P x) := by
    simp [hS, map_sum, hCardinal, mul_ite]
  exact sub_eq_zero.mp (hSeparate _ (W.sub_mem (hPreserves _ hx) hSW)
    (by rw [map_sub, hfix, hfixS]) (fun i ↦ by rw [map_sub, hjet, sub_self]))

/-- The reconstructed range has exactly one dimension for each of its jet
coordinates, including all derivatives at a multiple Euler root. -/
noncomputable def packetMode_jetEquiv
    {𝕜 Q J : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [Fintype J] [DecidableEq J]
    (P : Q →L[𝕜] Q) (L : J → Q →L[𝕜] 𝕜) (b : J → Q)
    (hbP : ∀ j, P (b j) = b j)
    (hCardinal : ∀ i j, L i (b j) = if i = j then 1 else 0)
    (hRead : P = ∑ j, ((L j).comp P).smulRight (b j)) :
    P.toLinearMap.range ≃ₗ[𝕜] (J → 𝕜) := by
  let R := P.toLinearMap.range
  let row : R →ₗ[𝕜] (J → 𝕜) := LinearMap.pi fun i ↦ (L i).toLinearMap.comp R.subtype
  have hS (x : Q) : P x = ∑ j, L j (P x) • b j := by
    conv_lhs => rw [hRead]
    simp
  refine LinearEquiv.ofBijective row ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    obtain ⟨u, hu⟩ := x.property
    obtain ⟨v, hv⟩ := y.property
    change P u = (x : Q) at hu
    change P v = (y : Q) at hv
    calc
      (x : Q) = ∑ j, row x j • b j := by simpa [row, hu] using hu.symm.trans (hS u)
      _ = ∑ j, row y j • b j := by rw [hxy]
      _ = y := by simpa [row, hv] using (hv.symm.trans (hS v)).symm
  · intro a
    let v : Q := ∑ j, a j • b j
    have hv : P v = v := by simp [v, hbP]
    refine ⟨⟨v, ⟨v, hv⟩⟩, ?_⟩
    ext i
    change L i v = a i
    simp [v, map_sum, hCardinal, mul_ite]

/-- A projection onto one orbital mode only needs lifts for that mode's finite jet
family before projection. Applying the projection gives the cardinal lifts in
its range, provided it preserves these jet coordinates and the smooth box. -/
theorem packetMode_exists_cardinals
    {𝕜 Q J : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] [DecidableEq J]
    (W : Submodule 𝕜 Q)
    (P : Q →L[𝕜] Q) (hP : P.comp P = P)
    (hPreserves : ∀ x ∈ W, P x ∈ W)
    (L : J → Q →L[𝕜] 𝕜)
    (hRead : ∀ x ∈ W, ∀ i, L i (P x) = L i x)
    (hLift : ∀ a : J → 𝕜, ∃ x ∈ W, ∀ i, L i x = a i) :
    ∃ b : J → Q, (∀ j, b j ∈ W) ∧ (∀ j, P (b j) = b j) ∧
      ∀ i j, L i (b j) = if i = j then 1 else 0 := by
  classical
  choose x hx hjet using fun j : J ↦ hLift (fun i ↦ if i = j then 1 else 0)
  refine ⟨fun j ↦ P (x j), fun j ↦ hPreserves _ (hx j), ?_, ?_⟩
  · intro j
    exact congrArg (fun T : Q →L[𝕜] Q ↦ T (x j)) hP
  · intro i j
    exact (hRead _ (hx j) i).trans (hjet j i)

/-- Transport finite jet interpolation into a smaller smooth box. A common
dilation can change the jet coordinates by a linear equivalence, so lifting its
inverse on the desired coordinate vector recovers the prescribed jet. -/
theorem packetJet_lift_of_dilation
    {𝕜 Q J : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    (large small : Submodule 𝕜 Q) (D : Q →ₗ[𝕜] Q)
    (hBox : ∀ x ∈ large, D x ∈ small)
    (L : J → Q →L[𝕜] 𝕜) (U : (J → 𝕜) ≃ₗ[𝕜] (J → 𝕜))
    (hJet : ∀ x ∈ large, (fun i ↦ L i (D x)) = U (fun i ↦ L i x))
    (hLift : ∀ a : J → 𝕜, ∃ x ∈ large, ∀ i, L i x = a i) :
    ∀ a : J → 𝕜, ∃ x ∈ small, ∀ i, L i x = a i := by
  intro a
  obtain ⟨x, hx, hcoords⟩ := hLift (U.symm a)
  have heq : (fun i ↦ L i (D x)) = a := by
    rw [hJet x hx, funext hcoords, U.apply_symm_apply]
  exact ⟨D x, hBox x hx, congrFun heq⟩

end RiemannMasullo.Isolated
