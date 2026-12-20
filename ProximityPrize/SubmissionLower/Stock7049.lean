import ProximityPrize.SubmissionLower.CleanCount7024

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


/-- A vanishing equation of the prescribed size and seed order. -/
structure Lot where
  cap : Class4
  m : ℕ

def Lot.num (a : Lot) := a.m+1
def Lot.shrink (a : Lot) (v : Class4) : Lot :=
  ⟨trim (subClass a.cap (scaleClass4 a.num v)),a.m⟩

def setup (m : ℕ) : WindowCert :=
  let r : BankRow := ⟨0,0,0,0,0,m,0⟩
  ⟨0,0,fun _ => r,r,r,m,m,m,r,r,r,false⟩

def smallCost (k : ℕ) (x : Class4) : ℕ :=
  cpConst k * (x.1.1 * x.1.1) + 2*x.2 + p7000*x.1.1

structure Origin (A : Finset K) (J : Marks) (k c : ℕ) (P : Poly4) : Prop where
  bounds : ∀ B ⊆ A, ∀ q : Poly4, q ≠ 0 → q ∣ P → ∀ f : Factors q,
    (cheap f B J).card ≤ c ∧
    ∀ p ∈ fixedPrimes f, ∀ Q : Class4, Chamber4 Q.1 → leClass4 (exactClass4 p) Q →
      (locus B J p).card ≤ fee (Koala7044.Graph.tariff k Q) (exactClass4 p)

structure Covers (A : Finset K) (J : Marks) (a : Lot) (P : Poly4) : Prop where
  ne : P ≠ 0
  cap : HasCap4 P a.cap
  van : ∀ γ ∈ A, ∀ i ≤ a.m, hasseZ4 i P ∈ J γ

variable {A B : Finset K} {P q z : Poly4} {J : Marks} {k c : ℕ} {a : Lot}
variable {v : Class4}

lemma Origin.reduce (h : Origin A J k c P) (hb : B ⊆ A) (hd : q ∣ P) :
    Origin B J k c q := by
  exact ⟨fun T ht f hn hf => h.bounds T (ht.trans hb) f hn (hf.trans hd)⟩

lemma Covers.restrict (h : Covers A J a P) (hb : B ⊆ A) : Covers B J a P :=
  ⟨h.ne,h.cap,fun γ hγ => h.van γ (hb hγ)⟩

lemma Covers.shrink (h : Covers A J a P) (hj : ∀ γ, (J γ).IsPrime)
    (hd : z ^ a.num ∣ P) (hv : leClass4 v (exactClass4 z))
    (hout : ∀ γ ∈ A, z ∉ J γ) : ∃ q, q ∣ P ∧ Covers A J (a.shrink v) q := by
  obtain ⟨q,he⟩ := hd
  have hn : z ^ a.num * q ≠ 0 := he ▸ h.ne
  have hz : z ≠ 0 := fun hz => by
    apply hn
    rw [hz,Lot.num,zero_pow (Nat.succ_ne_zero a.m),zero_mul]
  refine ⟨q,dvd_of_mul_left_eq _ he.symm, right_ne_zero_of_mul hn,?_,?_⟩
  · have hle := leClass4_exactClass4_of_hasCap4 h.cap
    rw [he,exactClass4_mul (pow_ne_zero _ hz) (right_ne_zero_of_mul hn),exactClass4_pow hz] at hle
    apply hasCap4_mono _ (hasCap4_exactClass4 q)
    apply trim_upper (chamber4_exactClass4 q)
    refine of_coord_le fun i => ?_
    have h1 := coord_le hle i
    rw [coord_add,coord_scale] at h1
    have h2 := Nat.mul_le_mul_left a.num (coord_le hv i)
    rw [coord_sub,coord_scale]
    omega
  · intro γ hγ
    apply strip_vanishing (facZ:=z ^ a.num) (hj γ)
    · exact fun hh => hout γ hγ ((hj γ).mem_of_pow_mem _ hh)
    · rw [← he]; exact h.van γ hγ


end
end Koala7049
