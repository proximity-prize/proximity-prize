import ProximityPrize.SubmissionLower.Census7049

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


variable {A B : Finset K} {J : Marks} {P p q : Poly4} {S T : Finset Poly4}
  {x y z : Class4} {σ : Share} {R : Pricing} {a : Lot} {xs : List Lot}
  {prop : Poly4 → Prop} {b : Boundary}


lemma auxiliary_bound {d a : ℕ}
    (h : ∀ q ∈ T, q ≠ 0 ∧ HasCap4 q ((d,0,0,0),a)) :
    HasCap4 (product T) ((T.card*d,0,0,0),T.card*a) := by
  have ne : ∀ q ∈ T, q ≠ 0 := fun q hq => (h q hq).1
  apply hasCap4_mono _ (hasCap4_exactClass4 _)
  rw [← vol_id]
  refine of_coord_le fun i => ?_
  rw [coord_vol T ne]
  refine le_trans (Finset.sum_le_sum fun q hq => coord_le
    (leClass4_exactClass4_of_hasCap4 (h q hq).2) i) ?_
  rw [Finset.sum_const,smul_eq_mul]
  fin_cases i <;> simp [coord5]

lemma absorb_extra (hp : Irreducible p) (hu : 1 ≤ (exactClass4 p).1.2.2.1)
    (hle : leClass4 (exactClass4 p) secondBank)
    (ht : T.card ≤ if (exactClass4 p).1.2.2.2 = 2 ∧ (exactClass4 p).1.2.2.1 = 1 ∧
      (exactClass4 p).1.1 ≤ 5 then 2 else 0)
    (h : ∀ q ∈ T, q ≠ 0 ∧ HasCap4 q (((exactClass4 p).1.1,0,0,0),(exactClass4 p).2))
    (hn : ¬p ∣ P * q) (hb : HasCap4 P x) (hc : HasCap4 q (exactClass4 p))
    (hv : ∀ γ ∈ A, p ∈ J γ → (∃ q ∈ T, q ∈ J γ) ∨ P*q ∈ J γ) :
    Split A J x otherBank p := by
  have ne : product T ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (h q hq).1)
  have hvv := auxiliary_bound h
  have hnd : ¬p ∣ product T := by
    intro hd
    have hcap := leClass4_trans (exactClass4_le_of_dvd ne hd) (leClass4_exactClass4_of_hasCap4 hvv)
    exact Nat.not_lt_zero _ (hu.trans hcap.1.2.2.1)
  refine ⟨P,q*product T,?_,hb,?_,?_⟩
  · rw [← mul_assoc]
    exact fun hh => hn ((hp.prime.dvd_or_dvd hh).resolve_right hnd)
  · apply hasCap4_mono _ (hasCap4_mul hc hvv)
    obtain ⟨⟨hd,ht',hu',hw⟩,ha⟩ := hle
    change (exactClass4 p).1.1 ≤ 60 at hd
    change (exactClass4 p).2 ≤ 800 at ha
    refine ⟨⟨?_,by simpa [addClass4,addCap4,otherBank,secondBank] using ht',
      by simpa [addClass4,addCap4,otherBank,secondBank] using hu',
      by simpa [addClass4,addCap4,otherBank,secondBank] using hw⟩,?_⟩
    · change (exactClass4 p).1.1 + T.card * (exactClass4 p).1.1 ≤ 60
      split at ht
      · rename_i hem
        have hh := Nat.mul_le_mul ht hem.2.2
        omega
      · rw [Nat.eq_zero_of_le_zero ht,zero_mul,add_zero]
        exact hd
    · have ht2 : T.card ≤ 2 := by split at ht <;> omega
      change (exactClass4 p).2 + T.card * (exactClass4 p).2 ≤ 2400
      have hh := Nat.mul_le_mul ht2 ha
      omega
  · intro γ hγ hm
    rw [← mul_assoc]
    rcases hv γ hγ hm with ⟨v,hv,hh⟩ | hh
    · exact (J γ).mul_mem_left _ ((J γ).mem_of_dvd (Finset.dvd_prod_of_mem id hv) hh)
    · exact (J γ).mul_mem_right _ hh


end
end Koala7049
