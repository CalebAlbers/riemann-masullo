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
    rw [← show Multiplicative.ofAdd x.toAdd = x from rfl,
      sAdeleSchwartzTransition_apply, if_pos (fun w hw ↦ (hw w.property).elim)] <;> rfl
  obtain ⟨a, ha, hband⟩ := (mem_sLocalPWTests (le_rfl (a := S)) (sLocalPWBox S Y) g).mp hg
  rw [hself] at ha
  subst g
  refine ⟨⟨f', hpolar⟩, Submodule.mem_comap.mpr (Submodule.mem_map.mpr
    ⟨schwartzBruhatUnitTranslate u a, ?_, hcomm⟩), rfl⟩
  exact (mem_sLocalPWTests (le_rfl (a := S)) (sLocalPWBox S X) _).mpr
    ⟨_, hself _, sLocalPW_translate_mem_box u hArch hfin a hband⟩

end RiemannMasullo.Isolated
