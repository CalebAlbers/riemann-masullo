module

public import RiemannMasullo.AppC_LCTVS.Sec3a_part2

/-! # Orthogonal compression of a Paley–Wiener packet

The orthogonal section of a fixed-box packet realizes its nuclear action as an
ambient compression. Two-sided physical cutoffs can be removed from this
compression in trace norm. Nothing imports this file.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology TensorProduct

namespace RiemannMasullo.Isolated

variable {H Q : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. A contractive section and retraction
lift a nuclear packet action, preserving its trace and trace norm.
Reconstruction: use the orthogonal section of the completed relative quotient
for the ambient operator. -/
theorem packetCompression_trace (q : H →L[ℂ] Q) (j : Q →L[ℂ] H)
    (hqj : q.comp j = ContinuousLinearMap.id ℂ Q) (hq : ‖q‖ ≤ 1) (hj : ‖j‖ ≤ 1)
    (A : nuclearEndomorphisms Q) :
    ∃ h : IsNuclearOperator (j.comp (A.val.comp q)),
      traceNorm ⟨_, h⟩ = traceNorm A ∧ hilbertTrace ⟨_, h⟩ = hilbertTrace A := by
  have hjinj : Function.Injective j := by
    intro x y h
    have he := congrArg q h
    change (q.comp j) x = (q.comp j) y at he
    simpa only [hqj, ContinuousLinearMap.id_apply] using he
  have hAq : IsNuclearOperator (A.val.comp q) := by
    obtain ⟨c, φ, y, hc, hφ, hy, hA⟩ :=
      (isNuclearOperator_iff_isBanachNuclear A.val).mp A.property
    apply (isNuclearOperator_iff_isBanachNuclear (A.val.comp q)).mpr
    refine ⟨c, fun n ↦ (φ n).comp q, y, hc, ?_, hy, fun x ↦ hA (q x)⟩
    have hbound (n : ℕ) : ‖(φ n).comp q‖ ≤ ‖φ n‖ * ‖q‖ := (φ n).opNorm_comp_le q
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using hφ.norm.mul_const ‖q‖)
  obtain ⟨hN, hup⟩ := traceNorm_sandwich_le A.val A.property q j
  let N : nuclearEndomorphisms H := ⟨j.comp (A.val.comp q), hN⟩
  obtain ⟨hback, hlow⟩ := traceNorm_sandwich_le N.val N.property j q
  have he : q.comp (N.val.comp j) = A.val := by
    ext x
    have hqj' (u : Q) : q (j u) = u := congrArg (fun f : Q →L[ℂ] Q ↦ f u) hqj
    simp only [N, ContinuousLinearMap.comp_apply, hqj']
  have hnonnegQ : 0 ≤ traceNorm A := by
    let : Norm (nuclearEndomorphisms Q) := ⟨traceNorm⟩
    exact (traceNorm_normedSpaceCore (H := Q)).toCore.norm_nonneg A
  have hnonnegH : 0 ≤ traceNorm N := by
    let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
    exact (traceNorm_normedSpaceCore (H := H)).toCore.norm_nonneg N
  have hlow' : traceNorm A ≤ ‖q‖ * ‖j‖ * traceNorm N := by
    rw [show (⟨_, hback⟩ : nuclearEndomorphisms Q) = A from Subtype.ext he] at hlow
    exact hlow
  refine ⟨hN, le_antisymm (hup.trans ?_) (hlow'.trans ?_), ?_⟩
  · exact mul_le_of_le_one_left hnonnegQ ((mul_le_of_le_one_left (norm_nonneg q) hj).trans hq)
  · exact mul_le_of_le_one_left hnonnegH ((mul_le_of_le_one_left (norm_nonneg j) hq).trans hj)
  have htrace := nuclearTrace_factor_comps (hilbert_approximationProperty (H := Q))
    (hilbert_approximationProperty (H := H)) j hjinj (A.val.comp q) hAq
  have hret : (A.val.comp q).comp j = A.val := by
    rw [ContinuousLinearMap.comp_assoc, hqj, ContinuousLinearMap.comp_id]
  let A' : nuclearEndomorphisms Q :=
    ⟨(A.val.comp q).comp j, (isNuclearOperator_factor_comps j hjinj _ hAq).1⟩
  have hAt : A' = A := Subtype.ext hret
  rw [show (⟨_, hN⟩ : nuclearEndomorphisms H) = N from rfl, ← hAt,
    hilbertTrace_eq_nuclearTrace, hilbertTrace_eq_nuclearTrace]
  exact htrace.symm

omit [CompleteSpace H] in
private theorem packetCompression_tensor_finiteDimensional
    (z : StrongDual ℂ H ⊗[ℂ] H) :
    FiniteDimensional ℂ (tensorToFiniteRank z).toLinearMap.range := by
  induction z using TensorProduct.inductionOn with
  | tmul φ y =>
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton y)
    apply Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ y)
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨φ x, (tensorToFiniteRank_tmul φ y x).symm⟩
  | add z w hz hw =>
    rw [map_add, ContinuousLinearMap.toLinearMap_add]
    exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le _ _)

private theorem packetCompression_stronglyNull_mul {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (M : ι → H →L[ℂ] H)
    (hM : ∀ x, Tendsto (fun i ↦ M i x) atTop (𝓝 0))
    (hbound : ∀ i, ‖M i‖ ≤ 2) (T : nuclearEndomorphisms H) :
    Tendsto (fun i ↦ traceNorm ⟨M i * T.val, mul_mem_nuclearEndomorphisms_left (M i) T⟩)
      atTop (𝓝 0) := by
  let product (i : ι) (A : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨M i * A.val, mul_mem_nuclearEndomorphisms_left (M i) A⟩
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  have hc := (traceNorm_normedSpaceCore (H := H)).toCore
  have hnonneg (A : nuclearEndomorphisms H) : 0 ≤ traceNorm A := hc.norm_nonneg A
  change Tendsto (fun i ↦ traceNorm (product i T)) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨z, hz⟩ := exists_tensorToFiniteRank_traceNorm_sub_lt T (show 0 < ε / 4 by positivity)
  let F : nuclearEndomorphisms H :=
    ⟨tensorToFiniteRank z, tensorToFiniteRank_mem_nuclearEndomorphisms z⟩
  obtain ⟨_, hF⟩ := tendsto_traceNorm_mul_finiteRank M hM F.val
    (packetCompression_tensor_finiteDimensional z)
  have hF' : Tendsto (fun i ↦ traceNorm (product i F)) atTop (𝓝 0) := hF
  filter_upwards [(Metric.tendsto_nhds.mp hF' (ε / 2) (half_pos hε))] with i hi
  have hsplit : product i T = product i (T - F) + product i F := by
    apply Subtype.ext
    simp [product, mul_sub]
  have hb : traceNorm (product i (T - F)) ≤ 2 * traceNorm (T - F) :=
    (traceNorm_mul_left_le (M i) (T - F)).trans
      (mul_le_mul_of_nonneg_right (hbound i) (hc.norm_nonneg _))
  have htri : traceNorm (product i T) ≤
      traceNorm (product i (T - F)) + traceNorm (product i F) := by
    rw [hsplit]
    exact hc.norm_triangle _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (product i F))] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (product i T))]
  change traceNorm (T - F) < ε / 4 at hz
  linarith

private theorem packetCompression_stronglyNull_mul_right {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (M : ι → H →L[ℂ] H)
    (hM : ∀ x, Tendsto (fun i ↦ M i x) atTop (𝓝 0))
    (hbound : ∀ i, ‖M i‖ ≤ 2) (hadj : ∀ i, (M i).adjoint = M i)
    (T : nuclearEndomorphisms H) :
    Tendsto (fun i ↦ traceNorm ⟨T.val * M i, mul_mem_nuclearEndomorphisms_right (M i) T⟩)
      atTop (𝓝 0) := by
  obtain ⟨hn, _⟩ := traceNorm_adjoint_eq T.val T.property
  apply (packetCompression_stronglyNull_mul M hM hbound ⟨T.val.adjoint, hn⟩).congr
  intro i
  obtain ⟨hA, heq⟩ := traceNorm_adjoint_eq _ (mul_mem_nuclearEndomorphisms_right (M i) T)
  rw [← heq]
  apply congrArg traceNorm
  apply Subtype.ext
  change (M i).comp T.val.adjoint = (T.val.comp (M i)).adjoint
  rw [ContinuousLinearMap.adjoint_comp, hadj]

/-- Paper: (11.3.2.4)–(11.3.2.5), p. 496. Each nuclear packet compression is
recovered in trace norm by putting strongly convergent self-adjoint contractive
cutoffs on both sides. Reconstruction: the cutoffs multiply the orthogonal
packet compression in the strip space. -/
theorem packetCompression_cutoff_traceNorm {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] (M : ι → H →L[ℂ] H)
    (hM : ∀ x, Tendsto (fun i ↦ M i x) atTop (𝓝 x))
    (hcontract : ∀ i, ‖M i‖ ≤ 1) (hadj : ∀ i, (M i).adjoint = M i)
    (T : nuclearEndomorphisms H) :
    let cut (i : ι) : nuclearEndomorphisms H :=
      ⟨M i * (T.val * M i), mul_mem_nuclearEndomorphisms_left (M i)
        ⟨_, mul_mem_nuclearEndomorphisms_right (M i) T⟩⟩
    Tendsto (fun i ↦ traceNorm (cut i - T)) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ hilbertTrace (cut i)) atTop (𝓝 (hilbertTrace T)) := by
  intro cut
  let D (i : ι) : H →L[ℂ] H := M i - 1
  have hD (x : H) : Tendsto (fun i ↦ D i x) atTop (𝓝 0) := by
    simpa [D] using (hM x).sub (tendsto_const_nhds : Tendsto (fun _ : ι ↦ x) atTop (𝓝 x))
  have hb (i : ι) : ‖D i‖ ≤ 2 := (norm_sub_le _ _).trans (by
    have hI : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hcontract i])
  have hd (i : ι) : (D i).adjoint = D i := by
    simp [D, hadj i, ContinuousLinearMap.adjoint_one]
  let left (i : ι) : nuclearEndomorphisms H :=
    ⟨D i * T.val, mul_mem_nuclearEndomorphisms_left (D i) T⟩
  let right (i : ι) : nuclearEndomorphisms H :=
    ⟨T.val * D i, mul_mem_nuclearEndomorphisms_right (D i) T⟩
  let rest (i : ι) : nuclearEndomorphisms H :=
    ⟨M i * (right i).val, mul_mem_nuclearEndomorphisms_left (M i) (right i)⟩
  have hsplit (i : ι) : cut i - T = rest i + left i := by
    apply Subtype.ext
    change M i * (T.val * M i) - T.val = M i * (T.val * D i) + D i * T.val
    simp only [D, mul_sub, sub_mul, mul_one, one_mul]
    abel
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  have hc := (traceNorm_normedSpaceCore (H := H)).toCore
  have htail (i : ι) : traceNorm (cut i - T) ≤ traceNorm (right i) + traceNorm (left i) := by
    rw [hsplit]
    have hrest : traceNorm (rest i) ≤ traceNorm (right i) :=
      (traceNorm_mul_left_le (M i) (right i)).trans
        (mul_le_of_le_one_left (hc.norm_nonneg _) (hcontract i))
    have htriangle : traceNorm (rest i + left i) ≤ traceNorm (rest i) + traceNorm (left i) :=
      hc.norm_triangle _ _
    exact htriangle.trans (add_le_add hrest le_rfl)
  have htraceNorm : Tendsto (fun i ↦ traceNorm (cut i - T)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ hc.norm_nonneg _) htail (by
      simpa only [add_zero] using
        (packetCompression_stronglyNull_mul_right D hD hb hd T).add
          (packetCompression_stronglyNull_mul D hD hb T))
  refine ⟨htraceNorm, ?_⟩
  obtain ⟨trace, htrace⟩ := hilbertTrace_linear (H := H)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [← htrace, ← map_sub]
  simp only [htrace]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_hilbertTrace_le _) htraceNorm

/-- The orbital truncation error is uniform under contractive physical
cutoffs. Thus any finite-rank approximation in the quotient trace norm can
be used alongside cutoff removal in the ambient compression. -/
theorem packetCompression_cutoff_truncation_le (M : H →L[ℂ] H) (hM : ‖M‖ ≤ 1)
    (A T : nuclearEndomorphisms H) :
    let cut (B : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
      ⟨M * (B.val * M), mul_mem_nuclearEndomorphisms_left M
        ⟨_, mul_mem_nuclearEndomorphisms_right M B⟩⟩
    traceNorm (cut A - T) ≤ traceNorm (A - T) + traceNorm (cut T - T) := by
  intro cut
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  let C := (traceNorm_normedSpaceCore (H := H)).toCore
  obtain ⟨hN, hbound⟩ := traceNorm_sandwich_le (A - T).val (A - T).property M M
  have he : (⟨_, hN⟩ : nuclearEndomorphisms H) = cut (A - T) := Subtype.ext rfl
  have hcut : traceNorm (cut (A - T)) ≤ traceNorm (A - T) := by
    rw [he] at hbound
    exact hbound.trans (mul_le_of_le_one_left (C.norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg M) hM).trans hM))
  have hsplit : cut A - T = cut (A - T) + (cut T - T) := by
    apply Subtype.ext
    change M * (A.val * M) - T.val =
      M * ((A.val - T.val) * M) + (M * (T.val * M) - T.val)
    simp only [sub_mul, mul_sub]
    abel
  rw [hsplit]
  exact (C.norm_triangle _ _).trans (add_le_add hcut le_rfl)

/-- An orbital block of rank at most `m` costs at most `m` times its operator norm
in the original Hilbert norm. The mode projections need no orthogonality here. -/
theorem packetBlock_traceNorm_le (A : H →L[ℂ] H)
    [FiniteDimensional ℂ A.toLinearMap.range]
    {m : ℕ} (hm : Module.finrank ℂ A.toLinearMap.range ≤ m) :
    ∃ h : IsNuclearOperator A, traceNorm ⟨A, h⟩ ≤ (m : ℝ) * ‖A‖ := by
  let errors (n : ℕ) : Set ℝ := {r | ∃ S : H →L[ℂ] H,
    Module.rank ℂ S.toLinearMap.range ≤ (n : Cardinal) ∧ r = ‖S - A‖}
  have hlow (n : ℕ) : ∀ r ∈ errors n, 0 ≤ r := by
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _
  have hbd (n : ℕ) : BddBelow (errors n) := ⟨0, hlow n⟩
  have hmem (n : ℕ) : ‖(0 : H →L[ℂ] H) - A‖ ∈ errors n := ⟨0, by simp, rfl⟩
  have hnonneg (n : ℕ) : 0 ≤ approximationNumber A n := le_csInf ⟨_, hmem n⟩ (hlow n)
  have hbound (n : ℕ) : approximationNumber A n ≤ ‖A‖ :=
    (csInf_le (hbd n) (hmem n)).trans_eq (by simp)
  have hzero (n : ℕ) (hn : n ∉ Finset.range m) : approximationNumber A n = 0 := by
    have hrank : Module.rank ℂ A.toLinearMap.range ≤ (n : Cardinal) := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hm.trans (Nat.le_of_not_gt (by simpa using hn))
    have he : ‖A - A‖ ∈ errors n := ⟨A, hrank, rfl⟩
    exact le_antisymm ((csInf_le (hbd n) he).trans_eq (by simp)) (hnonneg n)
  let A' := A.codRestrict A.toLinearMap.range
    (fun x ↦ LinearMap.mem_range_self A.toLinearMap x)
  have : ProperSpace A.toLinearMap.range := FiniteDimensional.proper_rclike ℂ _
  have hA : IsCompactOperator A :=
    (isCompactOperator_of_locallyCompactSpace_dom A').continuous_comp continuous_subtype_val
  have hs : Summable (approximationNumber A) := summable_of_ne_finset_zero hzero
  have hN : IsNuclearOperator A :=
    (mem_traceClassOperators_iff_isNuclearOperator A).mp
      ⟨hA, by simpa only [Real.rpow_one] using hs⟩
  refine ⟨hN, ?_⟩
  rw [← schattenNorm_one_eq_traceNorm]
  simp only [schattenNorm, Real.rpow_one, div_one]
  rw [tsum_eq_sum hzero]
  exact (Finset.sum_le_sum fun n _ ↦ hbound n).trans_eq (by simp)

/-- A strongly total modal expansion with summably bounded finite-rank blocks
gives trace-norm truncation in the original Hilbert norm. The scalar error
bound applies unchanged to every box for which the same block bounds hold. -/
theorem packetMode_traceNorm_tail {ι κ : Type*}
    (P : ι → H →L[ℂ] H) (hP : ∀ x, HasSum (fun i ↦ P i x) x)
    (A : H →L[ℂ] H)
    (hfin : ∀ i, FiniteDimensional ℂ (A.comp (P i)).toLinearMap.range)
    (m : ι → ℕ) (hm : ∀ i, Module.finrank ℂ (A.comp (P i)).toLinearMap.range ≤ m i)
    (b : ι → ℝ) (hb : ∀ i, ‖A.comp (P i)‖ ≤ b i)
    (hs : Summable b) (hc : Summable (fun i ↦ (m i : ℝ) * b i))
    (W : κ → Set ι) (l : Filter κ) (hW : ∀ i, ∀ᶠ k in l, i ∈ W k) :
    ∃ hA : IsNuclearOperator A,
      ∃ hK : ∀ k, IsNuclearOperator (∑' i : W k, A.comp (P i.val)),
        (∀ k, traceNorm ((⟨A, hA⟩ : nuclearEndomorphisms H) - ⟨_, hK k⟩) ≤
          ∑' i : ↥((W k)ᶜ : Set ι), (m i.val : ℝ) * b i.val) ∧
        Tendsto (fun k ↦ traceNorm
          ((⟨A, hA⟩ : nuclearEndomorphisms H) - ⟨_, hK k⟩)) l (𝓝 0) := by
  have hsum : HasSum (fun i ↦ A.comp (P i)) A := by
    obtain ⟨B, hB⟩ := hs.of_norm_bounded hb
    have he : B = A := by
      ext x
      exact ((ContinuousLinearMap.apply ℂ H x).hasSum hB).unique (A.hasSum (hP x))
    exact he ▸ hB
  have hblock (i : ι) : ∃ h : IsNuclearOperator (A.comp (P i)),
      traceNorm ⟨_, h⟩ ≤ (m i : ℝ) * b i := by
    letI := hfin i
    obtain ⟨h, hle⟩ := packetBlock_traceNorm_le (A.comp (P i)) (hm i)
    exact ⟨h, hle.trans (mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _))⟩
  choose hN hNbound using hblock
  exact traceNorm_tendsto_of_hasSum_subseries
    (fun i ↦ ⟨A.comp (P i), hN i⟩) A hsum _ hc hNbound W l hW

end RiemannMasullo.Isolated
