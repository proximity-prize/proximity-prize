import ProximityPrize.SubmissionLower.Answers7049
import ProximityPrize.SubmissionLower.ExtraLimits7049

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

  {m : ℕ}

open Appendix

lemma edge_upper (d r h : ℕ) : edge d r h ≤ 3516 := by
  unfold edge
  split <;> decide

lemma chamber_index (x : Class4) (hc : Chamber4 x.1) :
    2*x.1.2.2.1 ≤ x.1.2.2.2 ∧ x.1.2.2.2 - x.1.2.2.1 ≤ x.1.1 := by
  obtain ⟨⟨d,t,u,w⟩,z⟩ := x
  simp only [Chamber4] at hc
  dsimp only
  omega

def emptyRoom : Class4 := ((0,0,0,0),0)
def shortBank : Boundary := ⟨firstBank,firstBank,otherBank,emptyRoom⟩

lemma through_hi (d r h : ℕ) : through d r h ≤ 3516 := by
  unfold Appendix.through
  split_ifs <;> decide

lemma through_lo (d r h : ℕ) : 1480 ≤ through d r h := by
  unfold Appendix.through
  split_ifs <;> decide

theorem short_closure (cover : Early) (c : Census A J prop) (s : Answers A J prop m)
    (hlo : 391 ≤ m) (hhi : m ≤ 1480) : Closure A J prop shortBank := by
  have free (p) (hp : Irreducible p) (he : prop p)
      (hu : 1 ≤ (exactClass4 p).1.2.2.1) (hz : 1 ≤ p.degreeOf 3) :
      Split A J firstBank otherBank p := by
    by_cases ht : limited (exactClass4 p)
    · obtain ⟨hw,hd⟩ := chamber_index _ (chamber4_exactClass4 p)
      exact s p hp he hu hz firstCeil ((cover _ _ _ ht hu hw hd).quote (through_hi _ _ _) hlo (hhi.trans (through_lo _ _ _)))
    · have hn : ¬limited (volume {p}) := by rwa [single_vol]
      have h := c.wide _ (lone hp he hu hz) (Finset.singleton_nonempty _) hn
      simpa only [product,Finset.prod_singleton] using h
  refine ⟨fun p hp he hu hz => Or.inl (free _ hp he hu hz),?_⟩
  intro T hi _ h
  have hempty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp =>
    (h p hp).2.2.2 (free p (hi p hp) (h p hp).1 (h p hp).2.1 (h p hp).2.2.1))
  subst T
  refine of_coord_le fun i => ?_
  rw [coord_vol _ (by simp),Finset.sum_empty]
  exact Nat.zero_le _

def missed (n : ℕ) (x : Class4) : Prop :=
  tough x ∧ edge x.1.1 x.1.2.2.2 x.1.2.2.1 < n

lemma uncaught {n : ℕ} (books : Later) (c : Census A J prop) (s : Answers A J prop m)
    (hlo : 391 ≤ m) (hhi : m ≤ n) (hp : Irreducible p) (he : prop p)
    (hu : 1 ≤ (exactClass4 p).1.2.2.1) (hz : 1 ≤ p.degreeOf 3)
    (hr : Rare A J p) : missed n (exactClass4 p) := by
  have hs := lone hp he hu hz
  have hb := c.tough hs (by simpa using hr) (Finset.singleton_nonempty _)
  rw [single_vol] at hb
  refine ⟨hb,?_⟩
  by_contra! hn
  have hd := (chamber_index _ (chamber4_exactClass4 p)).2
  exact hr.2 (s p hp he hu hz finalCeil
    ((books _ _ _ hb hu hd).quote (edge_upper _ _ _) hlo (hhi.trans hn)))


end
end Koala7049
