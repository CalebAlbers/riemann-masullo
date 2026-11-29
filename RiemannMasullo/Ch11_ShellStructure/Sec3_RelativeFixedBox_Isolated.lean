module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_FixedBox
public import RiemannMasullo.Ch10_TraceSpectral.Sec1

/-! # Smooth lifts in the relative fixed-box quotient -/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal
open scoped NumberField.AdeleRing

namespace RiemannMasullo.Isolated
set_option maxSynthPendingDepth 8

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C₁" => (ideleClassNorm F).ker

/-- Paper: (11.3.1.3), p. 494. An element of the smooth successive-stage quotient
has lifts in the same Fourier box with strip norm arbitrarily close to its
quotient cost. The denominator consists of the tests in the box whose depleted
theta class belongs to the unrestricted next stage. -/
theorem primaryDivisorialAbsolutePW_smoothLift_near_cost
    (S : Finset V) (ω : PontryaginDual C₁) (k : ℕ) (X α s : ℝ)
    (f : primaryDivisorialAbsolutePWTests (F := F) S X) {ε : ℝ} (hε : 0 < ε) :
    let W := primaryDivisorialAbsolutePWTests (F := F) S X
    let T := primaryDivisorialPlaces F S k
    let B := divisorialThetaStage ω (primaryDivisorialPlaces F S (k + 1))
    let R := (divisorialThetaRepresentative ω T).domRestrict W
    let D := B.comap R
    let cost := fun y : W ↦ primaryDivisorialStripNorm (1/2 - α) (1/2 + α) s ω
      (adelePolarPrincipalValue T y.val)
    ∃ y : W, B.mkQ (R y) = B.mkQ (R f) ∧
      cost y < (⨅ d : D, cost (f - d.val)) + ε := by
  intro W T B R D cost
  obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ d : D, cost (f - d.val)) hε)
  have hD : B.mkQ (R d.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero B).mpr d.property
  exact ⟨f - d.val, by rw [map_sub, map_sub, hD, sub_zero], hd⟩

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

local notation "CF" => IdeleClassGroup (𝓞 F) F
local notation "μ" => ideleClassTamagawaMeasure F
local notation "normR" => (fun x : CF ↦ ((ideleClassNorm F x).val : ℝ))

/-- Paper: (11.3.1.3), p. 494. The relative fixed-box strip realization
has the same quotient cost as taking the infimum over smooth denominator tests.
The image of the smooth quotient in the ambient strip quotient is completed by
taking its closure. -/
theorem primaryDivisorialAbsolutePW_relativeQuotient_norm
    (S : Finset V) (ω : PontryaginDual C₁) (k : ℕ) (X : ℝ)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) :
    let W := primaryDivisorialAbsolutePWTests (F := F) S X
    let T := primaryDivisorialPlaces F S k
    let B := divisorialThetaStage ω (primaryDivisorialPlaces F S (k + 1))
    let R := (divisorialThetaRepresentative ω T).domRestrict W
    let D := B.comap R
    let l := (1 : ℝ) / 2 - α
    let r := (1 : ℝ) / 2 + α
    let H := CompactIntervalSobolev μ (fun g ↦ Real.log (normR g)) l r s
    ∃ j : W →ₗ[ℂ] H,
      (∀ f : W, (j f : CF → ℂ) =ᵐ[μ]
        homogeneousAdelicTheta ω (adelePolarPrincipalValue T f.val).val) ∧
      let N := (D.map j).topologicalClosure
      ∀ f : W, ‖N.mkQ (j f)‖ = ⨅ d : D, primaryDivisorialStripNorm l r s ω
        (adelePolarPrincipalValue T (f - d.val).val) := by
  intro W T B R D l r H
  have hI : l ≤ r := by dsimp only [l, r]; linarith
  obtain ⟨u, -, -, hu⟩ :=
    exists_globalHomogeneousThetaSobolevInclusion (F := F) (a := 0) hI hs ω
  let P := adelePolarSubspace F
  let q := (homogeneousAdelicThetaLinearMap F ω).ker.mkQ
  let Q := (q.comp P.subtype).codRestrict (globalPolarFreeThetaSubmodule (F := F) ω)
    fun f ↦ ⟨f.val, f.property, rfl⟩
  let intoAmbient (U : Submodule ℂ H) (A : Submodule ℂ U) := U.subtype.comp A.subtype
  let j := (intoAmbient _ _).comp (u.toLinearMap.comp
    (Q.comp ((adelePolarPrincipalValue (F := F) T).domRestrict W)))
  have hj (f : W) : (j f : CF → ℂ) =ᵐ[μ]
      homogeneousAdelicTheta ω (adelePolarPrincipalValue T f.val).val := by
    simpa only [modulationWeight, Real.rpow_zero, Complex.ofReal_one, one_mul] using
      (hu (adelePolarPrincipalValue T f.val) (Q (adelePolarPrincipalValue T f.val)) rfl).2
  have hnorm (f : W) : ‖j f‖ = primaryDivisorialStripNorm l r s ω
      (adelePolarPrincipalValue T f.val) := by
    have hm : Measurable (normR : CF → ℝ) :=
      (NNReal.continuous_coe.comp
        (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).measurable
    have he : (j f : CF → ℂ) =ᵐ[μ] fun g ↦ ((normR g ^ (0 : ℝ) : ℝ) : ℂ) *
        homogeneousAdelicTheta ω (adelePolarPrincipalValue T f.val).val g := by
      simpa only [Real.rpow_zero, Complex.ofReal_one, one_mul] using hj f
    simpa only [primaryDivisorialStripNorm, logIdeleClassNorm, zero_add] using
      (globalThetaSobolev_norm_aux μ normR (fun g ↦ NNReal.coe_pos.mpr (Units.zero_lt _))
        hm 0 l r s _ (j f) he).2
  refine ⟨j, hj, ?_⟩
  intro N f
  change ‖(Submodule.Quotient.mk (j f) : H ⧸ N)‖ = _
  rw [show ‖(Submodule.Quotient.mk (j f) : H ⧸ N)‖ = Metric.infDist (j f) (N : Set H) from
    QuotientAddGroup.norm_mk _]
  dsimp only [N]
  rw [Submodule.topologicalClosure_coe, Metric.infDist_closure, Metric.infDist_eq_iInf]
  change sInf (range fun y : D.map j ↦ dist (j f) y.val) = _
  apply congrArg sInf
  ext a
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨d, hd, he⟩ := y.property
    exact ⟨⟨d, hd⟩, by
      change primaryDivisorialStripNorm l r s ω (adelePolarPrincipalValue T (f - d).val) =
        dist (j f) y.val
      rw [← hnorm (f - d), map_sub, dist_eq_norm, he]⟩
  · rintro ⟨d, rfl⟩
    exact ⟨⟨j d.val, Submodule.mem_map_of_mem d.property⟩, by
      change dist (j f) (j d.val) =
        primaryDivisorialStripNorm l r s ω (adelePolarPrincipalValue T (f - d.val).val)
      rw [← hnorm (f - d.val), map_sub, dist_eq_norm]⟩

end RiemannMasullo.Isolated
