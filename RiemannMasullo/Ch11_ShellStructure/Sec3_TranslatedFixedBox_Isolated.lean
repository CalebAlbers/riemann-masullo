module

public import RiemannMasullo.Ch11_ShellStructure.Sec3
import RiemannMasullo.Ch05_ThetaZSpaces.Sec2
import RiemannMasullo.Ch05_ThetaZSpaces.Sec5
import RiemannMasullo.Ch07_SchauderBasesZeta.Sec3b

/-! # Dilation of global polar tests in a fixed Fourier box -/

@[expose] public noncomputable section

open IsDedekindDomain NumberField Set
open scoped NumberField.AdeleRing

namespace RiemannMasullo.Isolated

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)

set_option quotPrecheck false

open MeasureTheory
open scoped NNReal

variable {S : Finset V}

local notation "B(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "inBand(" K ", " f ")" =>
  (HasCompactSupport (sAdeleSchwartzFourier f).val ∧
    tsupport (sAdeleSchwartzFourier f).val ⊆ Multiplicative.toAdd ⁻¹' K)

/-- A dilate of a compactly supported function by a self-homeomorphism is compactly supported,
and its support stays in a set whose preimage under the homeomorphism it contains. -/
private theorem sLocalAbsolutePW_translate_support {G : Type*} [TopologicalSpace G]
    (e : G ≃ₜ G) (b : ℂ) (φ ψ : G → ℂ) (hψ : ∀ x, ψ x = b * φ (e x))
    {s t : Set G} (hs : e ⁻¹' s ⊆ t) (hc : HasCompactSupport φ) (hφ : tsupport φ ⊆ s) :
    HasCompactSupport ψ ∧ tsupport ψ ⊆ t := by
  have hsub : tsupport ψ ⊆ e ⁻¹' tsupport φ := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport φ).preimage e.continuous)
    refine subset_tsupport φ ?_
    intro h0
    exact hx ((hψ x).trans (by rw [h0, mul_zero]))
  have hcomp : IsCompact (e ⁻¹' tsupport φ) := e.isCompact_preimage.mpr hc
  exact ⟨hcomp.of_isClosed_subset (isClosed_tsupport ψ) hsub,
    hsub.trans ((Set.preimage_mono hφ).trans hs)⟩

/-- The S-adelic Fourier transform of a unit translate is a nonnegative multiple of the
dilate of the Fourier transform by the same unit. -/
private theorem sLocalAbsolutePW_translate_fourier {F : Type*} [Field F] [NumberField F]
    {T : Finset (HeightOneSpectrum (𝓞 F))} (u : (SAdeleRing F T)ˣ) :
    ∃ b : ℝ≥0, ∀ (f : SchwartzBruhat (Multiplicative (SAdeleRing F T))) (y : SAdeleRing F T),
      sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u f) (Multiplicative.ofAdd y) =
        ((b : ℝ) : ℂ) * sAdeleSchwartzFourier f (Multiplicative.ofAdd ((u : SAdeleRing F T) * y)) := by
  let A := SAdeleRing F T
  let G := Multiplicative A
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
  let : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
  let : MeasurableSpace A :=
    inferInstanceAs (MeasurableSpace (InfiniteAdeleRing F × ((v : T) → v.val.adicCompletion F)))
  let μ : MeasureTheory.Measure G := sAdditiveTamagawaMeasure F T
  obtain ⟨hT₂, hLC, hBor, hHaar, hReg⟩ := sAdele_fourierMeasure (F := F) (S := T)
  let : T2Space G := hT₂
  let : LocallyCompactSpace G := hLC
  let : BorelSpace G := hBor
  let : μ.IsHaarMeasure := hHaar
  let : μ.Regular := hReg
  let d : G ≃ₜ* G :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : A) * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd ((u : A) * x.toAdd)
      left_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      right_inv := fun x ↦ Multiplicative.ext (by simp [← mul_assoc])
      map_mul' := fun x y ↦ Multiplicative.ext (mul_add _ _ _)
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  let ν := μ.map d
  let : ν.IsHaarMeasure := d.isHaarMeasure_map μ
  let : ν.Regular := MeasureTheory.Measure.Regular.map d.toHomeomorph
  refine ⟨ν.haarScalarFactor μ, fun f y ↦ ?_⟩
  let k : G → ℂ := fun x ↦
    f x * star ((sAdeleStandardCharacter F T (x.toAdd * ((u : A) * y)) : Circle) : ℂ)
  have h1 : (∫ x : G, k (d.toHomeomorph.toMeasurableEquiv x) ∂μ) =
      ((ν.haarScalarFactor μ : ℝ) : ℂ) * ∫ x : G, k x ∂μ := by
    rw [← MeasureTheory.integral_map_equiv d.toHomeomorph.toMeasurableEquiv k]
    change (∫ x : G, k x ∂ν) = _
    calc
      _ = ∫ x : G, k x ∂(ν.haarScalarFactor μ • μ) :=
        congrArg (fun m : MeasureTheory.Measure G ↦ ∫ x : G, k x ∂m)
          (MeasureTheory.Measure.isMulLeftInvariant_eq_smul_of_regular ν μ)
      _ = _ := by
        rw [MeasureTheory.integral_smul_nnreal_measure]
        rfl
  refine Eq.trans ?_ h1
  change (∫ x : A, f (Multiplicative.ofAdd ((↑u⁻¹ : A) * x)) *
    star ((sAdeleStandardCharacter F T (x * y) : Circle) : ℂ) ∂(sAdditiveTamagawaMeasure F T)) =
    ∫ x : A, f (Multiplicative.ofAdd ((↑u⁻¹ : A) * x)) *
      star ((sAdeleStandardCharacter F T (((↑u⁻¹ : A) * x) * ((u : A) * y)) : Circle) : ℂ)
      ∂(sAdditiveTamagawaMeasure F T)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change _ * star ((sAdeleStandardCharacter F T (x * y) : Circle) : ℂ) =
    _ * star ((sAdeleStandardCharacter F T (((↑u⁻¹ : A) * x) * ((u : A) * y)) : Circle) : ℂ)
  rw [mul_mul_mul_comm, Units.inv_mul, one_mul]

/-- A multiplicative translate moves a test to a smaller Fourier region if
the inverse image of the old region is contained in the new one. The condition
can be imposed at each selected place independently. -/
private theorem sLocalPW_translate_mem_band (u : (SAdeleRing F S)ˣ)
    {K K' : Set (SAdeleRing F S)}
    (hK : ∀ y : SAdeleRing F S, u.val * y ∈ K → y ∈ K')
    (f : B(S)) (hf : inBand(K, f)) :
    inBand(K', schwartzBruhatUnitTranslate u f) := by
  obtain ⟨b, hb⟩ := sLocalAbsolutePW_translate_fourier u
  let e : Multiplicative (SAdeleRing F S) ≃ₜ Multiplicative (SAdeleRing F S) :=
    { toFun := fun y ↦ Multiplicative.ofAdd ((u : SAdeleRing F S) * y.toAdd)
      invFun := fun y ↦ Multiplicative.ofAdd ((↑u⁻¹ : SAdeleRing F S) * y.toAdd)
      left_inv := fun y ↦ Multiplicative.ext (by simp [← mul_assoc])
      right_inv := fun y ↦ Multiplicative.ext (by simp [← mul_assoc])
      continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd) }
  exact sLocalAbsolutePW_translate_support e ((b : ℝ) : ℂ) (sAdeleSchwartzFourier f).val
    (sAdeleSchwartzFourier (schwartzBruhatUnitTranslate u f)).val (fun y ↦ hb f y.toAdd)
    (fun y hy ↦ hK y.toAdd hy) hf.1 hf.2

/-- A single translate shrinks a Fourier box from radius `Y` to radius `X`
when its absolute value expands each coordinate by at least the ratio of
the radii. At a complex place the normalized absolute value is squared. -/
private theorem sLocalPW_translate_mem_box (u : (SAdeleRing F S)ˣ) {X Y : ℝ}
    (hArch : ∀ w : InfinitePlace F, Y ≤ X * ‖u.val.1 w‖ ^ w.mult)
    (hf : ∀ v : S, Y ≤ X * ‖u.val.2 v‖)
    (f : B(S)) (hband : inBand(sLocalPWBox S Y, f)) :
    inBand(sLocalPWBox S X, schwartzBruhatUnitTranslate u f) := by
  apply sLocalPW_translate_mem_band u _ f hband
  intro y hy
  constructor
  · intro w
    have h := (hy.1 w).trans (hArch w)
    change ‖u.val.1 w * y.1 w‖ ^ w.mult ≤ X * ‖u.val.1 w‖ ^ w.mult at h
    have hu : u.val.1 w ≠ 0 := by
      have he := congrArg (fun z : SAdeleRing F S ↦ z.1 w) u.val_inv
      change u.val.1 w * u.inv.1 w = 1 at he
      exact left_ne_zero_of_mul_eq_one he
    rw [norm_mul, mul_pow, mul_comm (‖u.val.1 w‖ ^ w.mult)] at h
    exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.mpr hu) _)
  · intro v
    have h := (hy.2 v).trans (hf v)
    change ‖u.val.2 v * y.2 v‖ ≤ X * ‖u.val.2 v‖ at h
    have hu : u.val.2 v ≠ 0 := by
      have he := congrArg (fun z : SAdeleRing F S ↦ z.2 v) u.val_inv
      change u.val.2 v * u.inv.2 v = 1 at he
      exact left_ne_zero_of_mul_eq_one he
    rw [norm_mul, mul_comm ‖u.val.2 v‖] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hu)

/-- Paper: (11.3.1.3), p. 494. Translating a global polar test by an
local idèle moves it to the smaller box when the local dilation has the
required size at every selected place. -/
theorem primaryDivisorialAbsolutePW_translate_mem_box (S : Finset V)
    (u : (SAdeleRing F S)ˣ) {X Y : ℝ}
    (hArch : ∀ w : InfinitePlace F, Y ≤ X * ‖u.val.1 w‖ ^ w.mult)
    (hfin : ∀ v : S, Y ≤ X * ‖u.val.2 v‖)
    (f : adelePolarSubspace F)
    (hf : f ∈ primaryDivisorialAbsolutePWTests (F := F) S Y) :
    ∃ f' ∈ primaryDivisorialAbsolutePWTests (F := F) S X,
      f'.val = schwartzBruhatUnitTranslate (sIdeleInsertion F S u) f.val := by
  classical
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hf)
  change sAdeleSchwartzToGlobal F S g = f.val at hgf
  let j := sIdeleInsertion F S
  have hu : j u ∈ Set.range (integralIdeleInsertion F S) :=
    (mem_range_integralIdeleInsertion F S (j u)).mpr fun v hv ↦ by
      refine ⟨(sIdeleInsertion_apply F S u).2.2 v hv ▸ (v.adicCompletionIntegers F).one_mem, ?_⟩
      have he : (j u).inv.2 v = 1 :=
        (congrArg (fun x : IdeleGroup (𝓞 F) F ↦ x.val.2 v) (map_inv j u).symm).trans
          ((sIdeleInsertion_apply F S u⁻¹).2.2 v hv)
      exact he ▸ (v.adicCompletionIntegers F).one_mem
  have hp : Units.map (adeleProjection F S).toMonoidHom (j u) = u :=
    Units.ext (Prod.ext (sIdeleInsertion_apply F S u).1
      (funext (sIdeleInsertion_apply F S u).2.1))
  have hcomm : sAdeleSchwartzToGlobal F S (schwartzBruhatUnitTranslate u g) =
      schwartzBruhatUnitTranslate (j u) f.val := by
    calc
      _ = sAdeleSchwartzToGlobal F S (schwartzBruhatUnitTranslate
          (Units.map (adeleProjection F S).toMonoidHom (j u)) g) :=
        congrArg (fun v ↦ sAdeleSchwartzToGlobal F S (schwartzBruhatUnitTranslate v g)) hp.symm
      _ = _ := (sAdeleSchwartzToGlobal_unitTranslate hu g).trans
        (congrArg (schwartzBruhatUnitTranslate (j u)) hgf)
  let f' := schwartzBruhatUnitTranslate (j u) f.val
  have hpolar : f' ∈ adelePolarSubspace F := by
    obtain ⟨hzero, hFourier⟩ := (mem_adelePolarSubspace f.val).mp f.property
    apply (mem_adelePolarSubspace f').mpr
    constructor
    · rw [show f' = schwartzBruhatUnitTranslate (j u) f.val from rfl]
      rw [schwartzBruhatUnitTranslate_apply, mul_zero]
      exact hzero
    · rw [show f' = schwartzBruhatUnitTranslate (j u) f.val from rfl,
        adeleSchwartzFourier_zero_unitTranslate, hFourier, mul_zero]
  have hself (a : SchwartzBruhat (Multiplicative (SAdeleRing F S))) :
      sAdeleSchwartzTransition F (le_rfl (a := S)) a = a := by
    apply Subtype.ext
    funext x
    have hIntegral : ∀ w : S, w.val ∉ S →
        x.toAdd.2 w ∈ w.val.adicCompletionIntegers F :=
      fun w hw ↦ (hw w.property).elim
    rw [← show Multiplicative.ofAdd x.toAdd = x from rfl,
      sAdeleSchwartzTransition_apply, if_pos hIntegral] <;> rfl
  obtain ⟨a, ha, hband⟩ := (mem_sLocalPWTests (le_rfl (a := S)) (sLocalPWBox S Y) g).mp hg
  rw [hself] at ha
  subst g
  refine ⟨⟨f', hpolar⟩, Submodule.mem_comap.mpr (Submodule.mem_map.mpr
    ⟨schwartzBruhatUnitTranslate u a, ?_, hcomm⟩), rfl⟩
  exact (mem_sLocalPWTests (le_rfl (a := S)) (sLocalPWBox S X) _).mpr
    ⟨_, hself _, sLocalPW_translate_mem_box u hArch hfin a hband⟩

end RiemannMasullo.Isolated
