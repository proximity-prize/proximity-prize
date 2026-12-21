import ProximityPrize.SubmissionLower.Absorb7049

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


open Koala7000.Anchor25QCert (Quote Ceiling)

def Answers (A : Finset K) (J : Marks) (prop : Poly4 → Prop) (m : ℕ) : Prop :=
  ∀ p, Irreducible p → prop p → 1 ≤ (exactClass4 p).1.2.2.1 → 1 ≤ p.degreeOf 3 →
    ∀ cap : Ceiling, Quote true m (exactClass4 p).1.1 (exactClass4 p).1.2.2.2
      (exactClass4 p).1.2.2.1 cap → Split A J (bankCap cap) otherBank p

lemma lone {p : Poly4} (hp : Irreducible p) (hh : prop p)
    (hd : 1 ≤ (exactClass4 p).1.2.2.1) (hz : 1 ≤ p.degreeOf 3) : Roster prop {p} := by
  constructor <;> simp [hp,hh,hd,hz]

lemma single_vol (p : Poly4) : volume {p} = exactClass4 p := by
  simp [vol_id,product]

theorem obtain_answers (M : P1.ModelAt 35309 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516)
    (W : WindowCert) (hW_hi : M.overhead.toNat ≤ W.hi) (ha : anchorSize W)
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    {A : Finset K} (hA : A ⊆ Γ)
    (hn : ∀ i, sourceToPoly4 (P1 i) ≠ 0)
    (hc : ∀ i, HasCap4 (sourceToPoly4 (P1 i)) (rowClass4 (W.ones i))) :
    Answers A (kernels M F) (Powers W (fun i => sourceToPoly4 (P1 i))) M.overhead.toNat := by
  intro p hp hpow hu' hz' cap qi
  have hs := lone hp hpow hu' hz'
  have hle := powers_bound ha hn hc hs
  rw [single_vol] at hle
  have hW :
      ((W.ones 8).S * T7000 + M.overhead.toNat * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) ≤
      ((W.ones 8).S * T7000 + W.hi * ((W.ones 8).D + (W.ones 8).w) - 1) / ((W.ones 8).g + 1) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) _)
  obtain ⟨hd,hw,hu,hz,hm⟩ := ha
  have hl : (volume {p}).2 < p7000 := by rw [single_vol]; exact lt_of_le_of_lt hle.2 (by decide)
  have hcan := hs.cancel hl
  rw [product,Finset.prod_singleton] at hcan
  obtain ⟨Vs,H,hcard,hvs,hnd,⟨U,V,he,hU,hV⟩,hv⟩ :=
    terminal_partner_hi M F hlo hhi (hP1_ne 8) (hP1_amb 8)
      (hP1_ne 9) (hP1_amb 9) hd hw hu hz (hW.trans hm) hp.ne_zero hcan
      hu' hz' (hpow 8 (by decide)) (hpow 9 (by decide)) qi
  subst H
  apply absorb_extra hp hu' hle hcard hvs hnd hU hV
  intro γ hγ hmem
  rcases hv γ (hA hγ) (RingHom.mem_ker.mp hmem) with ⟨q,hq,hv⟩ | hv
  · exact Or.inl ⟨q,hq,RingHom.mem_ker.mpr hv⟩
  · exact Or.inr (RingHom.mem_ker.mpr hv)

end
end Koala7049
