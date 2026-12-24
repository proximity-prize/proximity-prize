import ProximityPrize.SubmissionLower.BookShellRate7066
import ProximityPrize.SubmissionLower.BookShellVariable7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset Module
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.StaticDiff (b7000)
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {A W r : ℕ} {U : Submodule L Source2}
  {T G B : ℚ} {b c : Parcel} {I J : ℕ → ℚ} {f : Frame} {ss : List Frame}

/-- Resetting the cut reuses exactly the same stops and contact certificates. -/
def Parcel.full (b : Parcel) : Parcel := { b with l := 0 }

lemma Funded.full (h : Funded M F A b) : Funded M F A b.full := by
  obtain ⟨T,G,B,z,h⟩ := h
  exact ⟨T,G,B,z,h.tar,h.low,h.pad,by simp [Parcel.full,norm]; positivity,
    h.order,h.first,h.positive,h.force,h.fees⟩

def Frame.forward (f : Frame) (x : ℕ) (p : List ℕ) : Frame :=
  { f with fee := f.fee+x, pay := p }

def nextFrames : List Frame → List Frame
  | [] => []
  | f::fs => match f.pay with
    | [] => nextFrames fs
    | x::p => f.forward x p :: nextFrames fs

def outerSlots : List Frame → List Window
  | [] => []
  | f::fs => match f.pay with
    | [] => outerSlots fs
    | x::_ => ⟨f.t,f.d,x,1000+f.R⟩ :: outerSlots fs

def coreSlots : List Frame → List Window
  | [] => []
  | f::fs => match f.pay with
    | [] => ⟨f.t,f.d,f.fee,0⟩ :: coreSlots fs
    | _::_ => coreSlots fs

def within (b : Parcel) (ss : List Frame) :=
  ss.all fun f => decide (f.l ≤ b.D) && decide (2*f.z ≤ b.w)

def balance (α β : ℕ → ℚ) (rest : Frame → ℚ) (f : Frame) : ℚ :=
  match f.pay with
  | [] => due 0 f.fee (β f.t)
  | x::p => due (1000+f.R) (-(x:ℤ)) (α f.t) + rest (f.forward x p)

def integrateFrames (cost : Frame → ℚ) : List Frame → ℚ
  | [] => 0
  | f::fs => (f.d:ℚ) * cost f + integrateFrames cost fs

lemma integrate_balance (α β : ℕ → ℚ) (rest : Frame → ℚ) (ss : List Frame) :
    integrateFrames (balance α β rest) ss =
      Variable.ledger Window.y beginAt α (outerSlots ss) +
      Variable.ledger Window.y coreAt β (coreSlots ss) + integrateFrames rest (nextFrames ss) := by
  induction ss with
  | nil => simp [integrateFrames,Variable.ledger,outerSlots,coreSlots,nextFrames]
  | cons f fs ih =>
    cases he : f.pay <;>
      simp only [integrateFrames,balance,he,outerSlots,coreSlots,nextFrames,Variable.ledger,
        coreAt,beginAt,Nat.cast_zero,add_zero,Frame.forward,ih] <;> ring

lemma in_next (h : f ∈ ss) {x : ℕ} {p : List ℕ} (hp : f.pay = x::p) :
    f.forward x p ∈ nextFrames ss := by
  induction ss with
  | nil => simp at h
  | cons g gs ih =>
    rcases List.mem_cons.mp h with rfl|hc
    · simp [nextFrames,hp]
    cases hpay : g.pay <;> simp [nextFrames,hpay,ih hc]

/-- The bill can stop at the full parcel or at an inner parcel missing the
    weighted row. In the latter case it pays the projection and every transfer. -/
def Alternative (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A r : ℕ) (b : Parcel) (s : Frame) (amount : ℚ) : Prop :=
  1000 * dim M F A r b ≤ ((A:ℚ)+1) * amount ∨
    ∃ c : Parcel, c.D ≤ b.D ∧ c.w ≤ b.w ∧ s.l ≤ c.D ∧ 2*s.z ≤ c.w ∧
      ¬witness M F c.D c.w A r ∧
      (1000+(s.R:ℚ))*(dim M F A r b - dim M F A r c) + ((A:ℚ)+1)*s.money ≤
        ((A:ℚ)+1)*amount

structure Account (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A W : ℕ) (b : Parcel) (ss : List Frame) (cost : Frame → ℚ) : Prop where
  funded : ∀ f ∈ ss, f.money ≤ cost f
  quote : ∀ f ∈ ss, ∀ r, f.t ≤ r → r < W → Alternative M F A r b f (cost f)

structure Follows (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (A W : ℕ) (b : Parcel) (ss : List Frame) (rest : Frame → ℚ) : Prop where
  funded : ∀ f ∈ nextFrames ss, f.money ≤ rest f
  quote : ∀ f ∈ nextFrames ss, ∀ r, f.t ≤ r → r < W → witness M F b.D b.w A r →
    ∃ c : Parcel, Encloses b c ∧ (∃ J, Priced M F A W c J) ∧
      Alternative M F A r c f (rest f)

lemma forward_money (f : Frame) (x : ℕ) (p : List ℕ) :
    (f.forward x p).money = f.money + (x:ℚ)/1000000^3 := by
  simp [Frame.money,Frame.forward,add_div]

lemma forward_due (f : Frame) (x : ℕ) (p : List ℕ) (a : ℚ) :
    (1000+(f.R:ℚ))*a + f.money ≤ due (1000+f.R) (-(x:ℤ)) a + (f.forward x p).money := by
  rw [forward_money]
  have hd := le_max_right (1000*a) (((1000+f.R:ℕ):ℚ)*a + ((-(x:ℤ)):ℚ)/1000000^3)
  unfold due
  push_cast at hd ⊢
  linarith only [hd]

lemma account_of {rest : Frame → ℚ} (hi : Priced M F A W b I) (hj : Priced M F A W b.full J)
    (hb : within b ss = true) (h : Follows M F A W b ss rest) :
    Account M F A W b ss (balance (b.cost I) (b.full.cost J) rest) := by
  have cash (s : Frame) (hs : s ∈ ss) :
      s.money ≤ balance (b.cost I) (b.full.cost J) rest s := by
    unfold balance
    cases hp : s.pay with
    | nil =>
      apply le_trans _ (le_max_right _ _)
      simp [Frame.money]
    | cons x p =>
      have hd := forward_due s x p (b.cost I s.t)
      have he := h.funded _ (in_next hs hp)
      have hv := mul_nonneg (by positivity : (0:ℚ) ≤ 1000+s.R) (hi.cost_nn s.t)
      linarith only [hd,he,hv]
  refine ⟨cash,?_⟩
  intro s hs r hsr hW
  have ha : (0:ℚ) ≤ A+1 := by positivity
  have hR : (0:ℚ) ≤ 1000+s.R := by positivity
  by_cases hw : witness M F b.D b.w A r
  · cases hp : s.pay with
    | nil =>
      have hcore := core_bound hj rfl hsr hW hw
      left
      rw [balance,hp]
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      change dim M F A r b ≤ ((A:ℚ)+1) * b.full.cost J s.t at hcore
      linarith only [hcore]
    | cons x p =>
      obtain ⟨c,hbc,⟨K',hk⟩,hc⟩ := h.quote _ (in_next hs hp) r hsr hW hw
      have hstep := shell_bound hi hk hbc hsr hW hw
      let bill := due (1000+s.R) (-(x:ℤ)) (b.cost I s.t)
      have hbill : 1000*b.cost I s.t ≤ bill := le_max_left _ _
      have hpay : (1000+(s.R:ℚ))*b.cost I s.t + s.money ≤ bill + (s.forward x p).money :=
        forward_due s x p _
      rcases hc with hc | ⟨e,hed,hew,hel,hez,hne,hcut⟩
      · left
        rw [balance,hp]
        change 1000*dim M F A r b ≤ ((A:ℚ)+1)*(bill+rest (s.forward x p))
        linarith only [hstep,hc,mul_le_mul_of_nonneg_left hbill ha]
      · right
        refine ⟨e,hed.trans hbc.degree,hew.trans hbc.width,hel,hez,hne,?_⟩
        rw [balance,hp]
        change (1000+(s.R:ℚ))*(dim M F A r b - dim M F A r e) + ((A:ℚ)+1)*s.money ≤
          ((A:ℚ)+1)*(bill+rest (s.forward x p))
        change (1000+(s.R:ℚ))*(dim M F A r c - dim M F A r e) +
          ((A:ℚ)+1)*(s.forward x p).money ≤ ((A:ℚ)+1)*rest (s.forward x p) at hcut
        linarith only [hcut,mul_le_mul_of_nonneg_left hstep hR,mul_le_mul_of_nonneg_left hpay ha]
  · have hc := List.all_eq_true.mp hb s hs
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    exact Or.inr ⟨b,le_rfl,le_rfl,hc.1,hc.2,hw,by
      simpa using mul_le_mul_of_nonneg_left (cash s hs) ha⟩

end
end Koala7054.Layer.Persistent.Shell
