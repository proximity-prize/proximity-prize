import ProximityPrize.SubmissionLower.W23JointClasses7045
import ProximityPrize.SubmissionLower.Eliminate7039

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Finset MvPolynomial
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.MiddleBanks (WindowCert)
open Koala7000.StaticDiff (T7000)
open Koala7014.Bezout4Cap Koala7014.ReverseCheck
open Koala7000.Cascade26A Koala7024 Koala7024.Contact Projection
open scoped Classical

noncomputable section

theorem w23_patch_classes {W : WindowCert} {A : Finset K} {J : Marks}
    {D : Donors W A J} {p : Poly4} (hp : Terminal D p)
    (sh : patch (exactClass4 p).1.1 (exactClass4 p).1.2.2.2 (exactClass4 p).1.2.2.1)
    (hd : 11 ≤ (exactClass4 p).1.1) :
    leClass4 w23JointLow (exactClass4 p) ∧ leClass4 (exactClass4 p) w23JointX := by
  have hmax := hp.maxA
  have ha := hp.a
  have hc := chamber4_exactClass4 p
  unfold Chamber4 at hc
  unfold patch at sh
  unfold w23JointLow w23JointX leClass4 leCap4
  dsimp only
  rcases sh with ⟨hr,⟨hl,_,hD⟩ | ⟨hl,_,hD⟩⟩ <;> omega

theorem w23_pair_shapes {W : WindowCert} {A : Finset K} {J : Marks}
    {D : Donors W A J} {p q : Poly4} (hp : Terminal D p) (hq : Terminal D q)
    (irrp : Irreducible p) (irrq : Irreducible q)
    (dp : closingDeferred (exactClass4 p)) (dq : closingDeferred (exactClass4 q))
    (dpq : closingDeferred (exactClass4 (p * q)))
    (smallp : (exactClass4 p).1.2.2.2 = 2 → (exactClass4 p).1.1 ≤ 8)
    (smallq : (exactClass4 q).1.2.2.2 = 2 → (exactClass4 q).1.1 ≤ 8) :
    Pencil p 8 (exactClass4 p).2 ∧ Pencil q 8 (exactClass4 q).2 ∧
      leClass4 (.custom 11 2 4 : Reserve).loss (exactClass4 (p * q)) := by
  have hP := hp.u
  have hQ := hq.u
  have hpa := hp.a
  have hpCh := chamber4_exactClass4 p
  have hqCh := chamber4_exactClass4 q
  rw [exactClass4_mul hp.ne hq.ne] at dpq ⊢
  unfold Chamber4 at hpCh hqCh
  unfold closingDeferred exceptional bonus wideCase patch at dp dq dpq
  unfold addClass4 addCap4 at dpq ⊢
  dsimp only at dpq ⊢
  have hpR : (exactClass4 p).1.2.2.2 = 2 := by omega
  have hqR : (exactClass4 q).1.2.2.2 = 2 := by omega
  have hpH : (exactClass4 p).1.2.2.1 = 1 := by omega
  have hqH : (exactClass4 q).1.2.2.1 = 1 := by omega
  have hpD := smallp hpR
  have hqD := smallq hqR
  refine ⟨⟨irrp,by rwa [degreeOf_eq_sup],?_,by omega⟩,
    ⟨irrq,by rwa [degreeOf_eq_sup],?_,by omega⟩,?_⟩
  · apply hasCap4_mono _ (hasCap4_exactClass4 p)
    unfold leClass4 leCap4
    dsimp only
    omega
  · apply hasCap4_mono _ (hasCap4_exactClass4 q)
    unfold leClass4 leCap4
    dsimp only
    omega
  · unfold Reserve.loss leClass4 leCap4
    dsimp only
    omega

theorem w23_pair_locus_bound {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {A : Finset K} {p q : Poly4}
    (hp : (locus A (kernels M F) p).card ≤ 13880000000000000)
    (hq : (locus A (kernels M F) q).card ≤ 13880000000000000) :
    (locus A (kernels M F) (p*q)).card ≤ 27760000000000000 := by
  have cover : locus A (kernels M F) (p*q) ⊆
      locus A (kernels M F) p ∪ locus A (kernels M F) q := by
    intro γ hγ
    obtain ⟨ha,hpq⟩ := Finset.mem_filter.mp hγ
    rcases (RingHom.ker_isPrime _).mem_or_mem hpq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,h⟩)
  exact ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hp hq)

end

#print axioms w23_pair_shapes
#print axioms w23_pair_locus_bound

end Koala7039
