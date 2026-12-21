import ProximityPrize.SubmissionLower.Books7049
import ProximityPrize.SubmissionLower.Scarcity7049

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

open Koala6971.Order2 (Source2)
open Koala7000.Bezout3Cap (sourceToPoly4)

theorem obtain_census (cov : Books) (M : P1.ModelAt 35309 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516)
    (W : WindowCert) (hW_hi : M.overhead.toNat ≤ W.hi) (ha : anchorSize W)
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    {A : Finset K} (hA : A ⊆ Γ)
    (hn : ∀ i, sourceToPoly4 (P1 i) ≠ 0)
    (hc : ∀ i, HasCap4 (sourceToPoly4 (P1 i)) (rowClass4 (W.ones i))) :
    Census A (kernels M F) (Powers W (fun i => sourceToPoly4 (P1 i))) := by
  let G (i) := sourceToPoly4 (P1 i)
  have hb {S : Finset Poly4} := powers_bound (S := S) (G := G) ha hn hc
  have hh (S) (hs : Roster (Powers W G) S) (hne : S.Nonempty) (hreg : ¬tough (volume S)) :
      Split A (kernels M F) (if limited (volume S) then finalBank else firstBank) otherBank
        (product S) := by
    have hle := hb hs
    have qi := cov.get (m := M.overhead.toNat) (by omega) (by omega) hs hne hle hreg
    have hpow := Powers.group hs
    have hW :
        ((W.ones 8).S * T7000 + M.overhead.toNat * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) ≤
        ((W.ones 8).S * T7000 + W.hi * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) :=
      Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) _)
    obtain ⟨hd,hw,hu,hz,hm⟩ := ha
    have ht := hs.seeds hne
    have hl : (volume S).2 < p7000 := lt_of_le_of_lt hle.2 (by decide)
    have hcan := hs.cancel hl
    rw [vol_id] at qi ht hle hreg ⊢
    obtain ⟨Vs,H,hcard,_,hnd,⟨U,V,he,hU,hV⟩,hv⟩ :=
      terminal_partner_hi M F hlo hhi (hP1_ne 8) (hP1_amb 8)
        (hP1_ne 9) (hP1_amb 9) hd hw hu hz (hW.trans hm) hs.product_ne hcan
        ht.1 ht.2 (hpow 8 (by decide)) (hpow 9 (by decide)) qi
    subst H
    have hnb : ¬((exactClass4 (product S)).1.2.2.2 = 2 ∧ (exactClass4 (product S)).1.2.2.1 = 1 ∧
        (exactClass4 (product S)).1.1 ≤ 5) := by
      unfold tough difficult at hreg
      omega
    rw [if_neg hnb] at hcard
    have hempty : Vs = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨U,V,hnd,?_,hasCap4_mono (leClass4_trans hle second_le_other) hV,?_⟩
    · unfold ceilingFor at hU
      unfold limited
      by_cases h : tiny (exactClass4 (product S)).1.1 (exactClass4 (product S)).1.2.2.2
          (exactClass4 (product S)).1.2.2.1
      · rw [if_pos h] at hU
        unfold tiny at h
        rw [if_pos h]
        exact hU
      · rw [if_neg h] at hU
        unfold tiny at h
        rw [if_neg h]
        exact hU
    · intro γ hγ hmem
      rcases hv γ (hA hγ) (RingHom.mem_ker.mp hmem) with ⟨q,hq,hv⟩ | hv
      · rw [hempty] at hq
        exact False.elim (Finset.notMem_empty q hq)
      · exact RingHom.mem_ker.mpr hv
  refine ⟨fun S => hb,?_,?_⟩
  · intro S hs hne hlarge
    have hreg : ¬tough (volume S) := by
      unfold tough difficult
      unfold limited at hlarge
      omega
    simpa only [if_neg hlarge] using hh S hs hne hreg
  · intro S hs hne hreg
    have hx := hh S hs hne hreg
    split at hx
    · exact Or.inr hx
    · exact Or.inl hx


end
end Koala7049
