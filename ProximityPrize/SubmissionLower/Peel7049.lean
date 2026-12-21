import ProximityPrize.SubmissionLower.Content7049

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

def reserveCap (d w : ℕ) : Class4 := ((d,0,0,w),0)

def Lot.peel (a : Lot) (d w : ℕ) : Lot :=
  ⟨trim (maxClass4 (subClass a.cap (reserveCap d w)) ((5,2,1,2),0)),a.m⟩

lemma Covers.peel (h : Covers A J a P) (hj : ∀ γ, (J γ).IsPrime)
    (hd : p ∣ P) {d w : ℕ} (hl : d ≤ (exactClass4 p).1.1)
    (hw : w ≤ (exactClass4 p).1.2.2.2) (hb : B ⊆ A)
    (hout : ∀ γ ∈ B, p ∉ J γ) : ∃ q, q ∣ P ∧ Covers B J (a.peel d w) q := by
  obtain ⟨q,he⟩ := hd
  have hn : p * q ≠ 0 := he ▸ h.ne
  refine ⟨q,dvd_of_mul_left_eq _ he.symm, right_ne_zero_of_mul hn,?_,?_⟩
  · have hle := leClass4_exactClass4_of_hasCap4 h.cap
    rw [he,exactClass4_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hle
    apply hasCap4_mono _ (hasCap4_exactClass4 q)
    refine trim_upper (chamber4_exactClass4 _) (leClass4_trans ?_ (leClass4_max_left _ _))
    have hv : leClass4 (reserveCap d w) (exactClass4 p) := ⟨⟨hl,Nat.zero_le _,Nat.zero_le _,hw⟩,Nat.zero_le _⟩
    refine of_coord_le fun i => ?_
    have h1 := coord_le hle i
    rw [coord_add] at h1
    have h2 := coord_le hv i
    rw [coord_sub]
    omega
  · intro γ hγ
    apply strip_vanishing (facZ:=p) (hj γ) (hout _ hγ)
    rw [← he];exact h.van γ (hb hγ)

def reserveCap3 (d u w : ℕ) : Class4 := ((d,0,u,w),0)

def Lot.peel3 (a : Lot) (d u w : ℕ) : Lot :=
  ⟨trim (maxClass4 (subClass a.cap (reserveCap3 d u w)) ((5,2,1,2),0)),a.m⟩

lemma Covers.peel3 (h : Covers A J a P) (hj : ∀ γ, (J γ).IsPrime)
    (hd : p ∣ P) {d u w : ℕ} (hl : d ≤ (exactClass4 p).1.1)
    (hu : u ≤ (exactClass4 p).1.2.2.1)
    (hw : w ≤ (exactClass4 p).1.2.2.2) (hb : B ⊆ A)
    (hout : ∀ γ ∈ B, p ∉ J γ) : ∃ q, q ∣ P ∧ Covers B J (a.peel3 d u w) q := by
  obtain ⟨q,he⟩ := hd
  have hn : p * q ≠ 0 := he ▸ h.ne
  refine ⟨q,dvd_of_mul_left_eq _ he.symm, right_ne_zero_of_mul hn,?_,?_⟩
  · have hle := leClass4_exactClass4_of_hasCap4 h.cap
    rw [he,exactClass4_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hle
    apply hasCap4_mono _ (hasCap4_exactClass4 q)
    refine trim_upper (chamber4_exactClass4 _) (leClass4_trans ?_ (leClass4_max_left _ _))
    have hv : leClass4 (reserveCap3 d u w) (exactClass4 p) := ⟨⟨hl,Nat.zero_le _,hu,hw⟩,Nat.zero_le _⟩
    refine of_coord_le fun i => ?_
    have h1 := coord_le hle i
    rw [coord_add] at h1
    have h2 := coord_le hv i
    rw [coord_sub]
    omega
  · intro γ hγ
    apply strip_vanishing (facZ:=p) (hj γ) (hout _ hγ)
    rw [← he];exact h.van γ (hb hγ)

def NoMore (r s : Rate) : Prop :=
  fee r (ray1,0) ≤ fee s (ray1,0) ∧ fee r (ray2,0) ≤ fee s (ray2,0) ∧
  fee r (ray3,0) ≤ fee s (ray3,0) ∧ fee r (ray4,0) ≤ fee s (ray4,0)

instance (r s : Rate) : Decidable (NoMore r s) := by unfold NoMore; infer_instance

lemma weighted_rays (r : Rate) (d t u w : ℕ) (h : Chamber4 (d,t,u,w)) :
    fee r ((d,t,u,w),0) =
    (d-t) * fee r (ray1,0) + (w-2*u) * fee r (ray2,0) +
    (w-t) * fee r (ray3,0) + (t+u-w) * fee r (ray4,0) := by
  unfold Chamber4 at h
  dsimp only at h
  have hd : d = (d-t) + (w-2*u) + (w-t) + (t+u-w)*2 := by omega
  have ht : t = (w-2*u) + (w-t) + (t+u-w)*2 := by omega
  have hu : u = (w-t) + (t+u-w) := by omega
  have hw : w = (w-2*u) + (w-t)*2 + (t+u-w)*2 := by omega
  unfold fee ray1 ray2 ray3 ray4
  dsimp only
  conv_lhs =>
    rw [hd]
  have h1 := congrArg (fun x => r 1 * x) ht
  have h2 := congrArg (fun x => r 2 * x) hu
  have h3 := congrArg (fun x => r 3 * x) hw
  rw [h1,h2,h3]
  ring

lemma NoMore.le {r s : Rate} (h : NoMore r s) (hx : Chamber4 x.1) (hz : x.2 = 0) :
    fee r x ≤ fee s x := by
  obtain ⟨⟨d,t,u,w⟩,z⟩ := x
  change z = 0 at hz
  subst z
  rw [weighted_rays r _ _ _ _ hx,weighted_rays s _ _ _ _ hx]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h.1)
    (Nat.mul_le_mul_left _ h.2.1)) (Nat.mul_le_mul_left _ h.2.2.1)) (Nat.mul_le_mul_left _ h.2.2.2)


end
end Koala7049
