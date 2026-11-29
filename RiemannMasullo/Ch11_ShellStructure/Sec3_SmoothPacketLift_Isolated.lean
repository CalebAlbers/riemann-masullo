module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Smooth representatives of a completed Paley–Wiener packet

One can choose an almost minimal-norm smooth lift in the same box whenever
the vector has a smooth representative in the quotient. Nothing imports this file.
-/

public section

namespace RiemannMasullo.Isolated

/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494, and (11.3.2.4)–(11.3.2.5), p. 496.
If a vector already has a smooth representative in a fixed box, then it has
smooth representatives arbitrarily close in norm to its minimal Hilbert lift.
Reconstruction: keep the fixed box and use the density of the smooth
denominator in the kernel of the completed quotient map. -/
theorem packetSmooth_lift_near_minimal {𝕜 E Q : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Q] [NormedSpace 𝕜 Q]
    (W D : Submodule 𝕜 E) (hDW : D ≤ W) (q : E →L[𝕜] Q) (j : Q →L[𝕜] E)
    (hqj : q.comp j = ContinuousLinearMap.id 𝕜 Q) (hj : ‖j‖ ≤ 1)
    (hD : D.topologicalClosure = q.toLinearMap.ker)
    (x : E) (hx : x ∈ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ W, q y = q x ∧ ‖y‖ < ‖q x‖ + ε := by
  have hqj' : q (j (q x)) = q x := congrArg (fun f : Q →L[𝕜] Q ↦ f (q x)) hqj
  have hmem : x - j (q x) ∈ D.topologicalClosure := by
    rw [hD, LinearMap.mem_ker]
    change q (x - j (q x)) = 0
    rw [map_sub, hqj', sub_self]
  obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  have hdk : d ∈ q.toLinearMap.ker := by
    rw [← hD]
    exact Submodule.le_topologicalClosure D hd
  have hqd : q d = 0 := LinearMap.mem_ker.mp hdk
  have hdiff : ‖(x - d) - j (q x)‖ < ε := by
    rw [dist_eq_norm] at hdist
    exact (show (x - d) - j (q x) = (x - j (q x)) - d by abel) ▸ hdist
  have hmin : ‖j (q x)‖ ≤ ‖q x‖ :=
    (j.le_opNorm (q x)).trans (mul_le_of_le_one_left (norm_nonneg _) hj)
  refine ⟨x - d, W.sub_mem hx (hDW hd), by rw [map_sub, hqd, sub_zero], ?_⟩
  calc
    ‖x - d‖ = ‖((x - d) - j (q x)) + j (q x)‖ := by rw [sub_add_cancel]
    _ ≤ ‖(x - d) - j (q x)‖ + ‖j (q x)‖ := norm_add_le _ _
    _ < ε + ‖q x‖ := add_lt_add_of_lt_of_le hdiff hmin
    _ = ‖q x‖ + ε := add_comm _ _

end RiemannMasullo.Isolated
