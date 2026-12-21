import ProximityPrize.SubmissionLower.Test7049
import ProximityPrize.SubmissionLower.Conclude7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

open Lift (roof Slab Regular)
open MvPolynomial
variable {d r i a k b₀ s lo hi : ℕ} {x : Class4} {p : Poly4}

open K1_14 (L)
open K1_14_1 (PoleData MarkResidues)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)
open Koala7000.MiddleBanks (MiddleBanksData windowCheck)
open Koala7000.Bezout3Cap (sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open Koala7000.StaticDiff (IsZFree zCoeff)
open Koala7000.StaticSurface (exactCap4 hasCap4_exactCap4 chamber4_exactCap4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 sourceToPoly5 sourceToPoly5_ne_zero
  sourceToPoly5_caps specFrob stripStaticContent5 cap4OfPoly5 chamber4_cap4OfPoly5
  hasseZ5_C_mul_of_isZFree sourceToPoly5_hasseZ sourceToPoly5_hasseV aeval_jetPoint_specFrob)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.Plucker (triWeightedAmbient_le_rect)

def Admissible (W : WindowCert) : Prop :=
  anchorSize W ∧ W.h0.D < p7000 ∧ W.h0.A ≤ 25000 ∧
  W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) < p7000 ∧
  Chamber4 (rowClass4 W.skI).1 ∧
  (∀ i, let z := W.ones i
       z.D < p7000 ∧ z.A < p7000 ∧ z.S * T7000 + W.hi * (z.D + z.w) < p7000) ∧
  (∀ i : Fin 3, leClass4 (rowClass4 (W.ones ⟨i.1, by omega⟩)) finalBank)

instance (W : WindowCert) : Decidable (Admissible W) := by
  unfold Admissible Chamber4 leClass4 leCap4
  infer_instance

def bankG (banks : MiddleBanksData M F W) (j : Fin 10) := sourceToPoly4 (banks.P1 j)

theorem ordinary_rows (banks : MiddleBanksData M F W) (ok : Admissible W)
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516) (hA : A ⊆ Γ) :
    (∀ i, Covers A (kernels M F) (lotOf (W.ones i)) (bankG banks i)) ∧
    (∀ i, Origin A (kernels M F) (b7000 + W.hi)
      (smallCost (b7000 + W.hi) (rowClass4 (W.ones i))) (bankG banks i)) := by
  let P1 := banks.P1
  have hP1_ne : ∀ j, P1 j ≠ 0 := banks.P1_ne
  have hP1_amb := banks.P1_amb
  have hP1_zero := banks.P1_zero
  let F_one (j : Fin 10) : Poly4 := sourceToPoly4 (P1 j)
  have h1p_one : ∀ j : Fin 10, Koala7000.Anchor25Q.IsOnePole (P1 j) := fun j =>
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (hP1_amb j))
  have hcap_one : ∀ j : Fin 10, HasCap4 (F_one j) (rowClass4 (W.ones j)) := fun j => by
    have h0 := hasCap4_of_sourceToPoly4_tight
      (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (hP1_amb j))
    refine hasCap4_mono ?_ h0
    unfold rowClass4 cap4OfRow leClass4 leCap4
    exact ⟨⟨le_rfl, min_le_left _ _, le_rfl, le_rfl⟩, le_rfl⟩
  have hne_one : ∀ j : Fin 10, F_one j ≠ 0 := fun j h0 => hP1_ne j <| by
    have h4 : Koala7000.Anchor25Q.toPoly4 (P1 j) = 0 :=
      MvPolynomial.map_injective (algebraMap (Polynomial L) BaseField)
        (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [F_one, sourceToPoly4] using h0)
    rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 (h1p_one j), h4, map_zero]
  have hvan_one : ∀ (j : Fin 10) (r : ℕ), r ≤ (W.ones j).g → ∀ γ ∈ Γ,
      MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (F_one j)) = 0 := fun j r hr γ hγ => by
    rw [← sourceToPoly4_sourceHasse2_zero (h1p_one j) r]
    change MvPolynomial.aeval (jetPoint M F γ) _ = 0
    rw [aeval_jetPoint_sourceToPoly4 M F γ (Koala7000.Anchor25Q.isOnePole_sourceHasse2_zero r (h1p_one j))]
    rw [hP1_zero j γ hγ r hr, map_zero]
  constructor
  · intro i
    exact ⟨hne_one i,hcap_one i,fun γ hγ j hj => RingHom.mem_ker.mpr (hvan_one i j hj γ (hA hγ))⟩
  · intro i
    obtain ⟨hd,ha,hw⟩ := ok.2.2.2.2.2.1 i
    have wt : (W.ones i).S * T7000 + M.overhead.toNat * ((W.ones i).D + (W.ones i).w) < p7000 :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ banks.hhi) _) hw
    have ho := price_origin M F hlo (by omega) banks.hhi banks.Dpole banks.hres
      (hP1_amb i) wt (j:=0) (sourceToPoly5_coeff_zero (P1 i)).symm (hne_one i)
      (x:=rowClass4 (W.ones i)) (hcap_one i) hd ha
    exact ho.reduce hA (dvd_refl _)

end
end Koala7049
