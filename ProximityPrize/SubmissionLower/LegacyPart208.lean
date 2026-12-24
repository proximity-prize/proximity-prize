-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart207

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable {w' A a p e : ℕ} {S t : Finset F} {U : F[X]} {g : F → F[X]}
variable {D : F[X]} {α β : Polynomial (Polynomial F)} {v : Source F M E d H}
def Fast (D : F[X]) (α β : Bi) (w : ℕ) : Prop :=
  ∀ r : ℕ, Nontrivial (SliceRing (D^r)) →
    ∃ U P : (SliceRing (D^r))[X], trimBy (D^r) β = U*P ∧ IsUnit U ∧
      P.Monic ∧ P.natDegree = w ∧ IsCoprime P (trimBy (D^r) α)
theorem fast_wire {V A B : F[X]} {a : F} (hw : 0 < w)
    (hv : IsCoprime D V) (ha : IsCoprime D (A + C a*B)) :
    Fast D (wire w A B) (wire w (C a*V) (-V)) w := by
  intro r hn
  let φ := Ideal.Quotient.mk (Ideal.span {D^r})
  let P := Polynomial.X^w - C (φ (C a))
  refine ⟨C (φ (-V)),P,?_,?_,monic_X_pow_sub_C _ hw.ne',natDegree_X_pow_sub_C _,?_⟩
  · rw [trimBy_wire]
    change C (φ (C a*V)) + Polynomial.X^w*C (φ (-V)) = _
    rw [map_mul,map_mul,map_neg,map_neg]
    dsimp [P]
    ring
  · rw [map_neg]
    exact ((trimBy_unit hv r).neg).map C
  have hc : IsCoprime (C (φ (A + C a*B))) P :=
    by
      obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp ((trimBy_unit ha r).map C)
      refine ⟨u,0,?_⟩
      rw [zero_mul,add_zero,mul_comm u]
      exact hu
  have hu := hc.add_mul_left_left (C (φ B))
  rw [trimBy_wire]
  apply IsCoprime.symm
  convert hu using 1
  change C (φ A) + Polynomial.X^w*C (φ B) = _
  rw [map_add,map_mul,map_add,map_mul]
  dsimp [P]
  ring
theorem fast_drop (hf : Fast D α β w)
    (hc : ∀ j, k*w ≤ j → D^(s-k) ∣ (Bivariate.swap (rim v α β k)).coeff j)
    (hi : ∀ j < k, (D^(s-j)).map C ∣ mark v α β j) :
    (D^(s-k)).map C ∣ mark v α β k := by
  rw [← trimBy_iff]
  rcases subsingleton_or_nontrivial (SliceRing (D^(s-k))) with h|h
  · exact Subsingleton.elim _ _
  obtain ⟨U,P,hb,hu,hp,hd,ha⟩ := hf (s-k) h
  apply gate_zero _ hb hu hp hd ha
  · exact fun j hj => trimBy_at.mpr (hc j hj)
  intro j hj
  rw [trimBy_iff]
  exact (_root_.map_dvd (mapRingHom C) (pow_dvd_pow D (show s-k ≤ s-j by omega))).trans
    (hi j hj)
end Koala73.Polar
end
end
