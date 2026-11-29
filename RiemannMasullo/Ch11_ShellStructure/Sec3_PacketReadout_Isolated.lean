module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic

/-! # An obstruction to finite physical readout on a primary orbital packet

A lower support bound makes a bounded physical prefix insensitive to a sufficiently
large forward shift. The polynomial of a primary packet has nonzero constant term,
so this insensitivity and exact descent through the packet relation force the readout
to vanish.
-/

public section

namespace RiemannMasullo.Isolated

open Polynomial Module

/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494.
Reconstruction: an exact readout of the orbital quotient annihilates the packet
polynomial in the forward shift. A readout of a bounded physical prefix also
annihilates some power of that shift. These two conditions imply zero readout
when the packet polynomial has nonzero constant term. -/
theorem packetReadout_eq_zero {K E Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Y] [Module K Y] (R : End K E) (P : K[X]) (hP : P.eval 0 ≠ 0)
    (L : E →ₗ[K] Y) (hPacket : L.comp (aeval R P) = 0)
    (n : ℕ) (hPrefix : L.comp (R ^ n) = 0) : L = 0 := by
  have hCoprime : IsCoprime P (X ^ n) :=
    irreducible_X.coprime_pow_of_not_dvd n (fun h ↦ hP (by
      rw [← coeff_zero_eq_eval_zero]
      exact X_dvd_iff.mp h))
  have hSpan := sup_aeval_range_eq_top_of_isCoprime R hCoprime
  rw [aeval_X_pow] at hSpan
  have hPacketRange : LinearMap.range (aeval R P) ≤ L.ker := by
    rintro _ ⟨u, rfl⟩
    exact LinearMap.congr_fun hPacket u
  have hPrefixRange : LinearMap.range (R ^ n) ≤ L.ker := by
    rintro _ ⟨u, rfl⟩
    exact LinearMap.congr_fun hPrefix u
  exact LinearMap.ker_eq_top.mp ((eq_top_iff).mpr (hSpan ▸ sup_le hPacketRange hPrefixRange))

end RiemannMasullo.Isolated
