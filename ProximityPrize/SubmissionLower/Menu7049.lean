import ProximityPrize.SubmissionLower.Singular7049
import ProximityPrize.SubmissionLower.Cert7049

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

open Appendix
variable {v : Class4} {w dh wh off top : ℕ} {G : Poly4}

def BillBox (W : WindowCert) (v : Class4) (s d w dh wh : ℕ) : Prop :=
  ∃ off c,
    let V := fitWindow W d w off
    PriceList V (zone W.hi v) (rowSet V v) c ∧
              staticBill W dh wh + c + s ≤ 271328000000000000

def Plane (W : WindowCert) (v : Class4) (s d w dh wh : ℕ) : Prop :=
  ∀ x y, d ≤ x → w ≤ y → x ≤ dh → y ≤ wh →
    ∃ a b e g, a ≤ x ∧ b ≤ y ∧ x ≤ e ∧ y ≤ g ∧ BillBox W v s a b e g

abbrev Shuttle (W : WindowCert) (v : Class4) (s : ℕ) :=
  Plane W v s 0 0 W.h0.D W.h0.w

lemma BillBox.done (h : BillBox W v s d w dh wh) : Plane W v s d w dh wh :=
  fun _ _ hd hw he hg => ⟨_,_,_,_,hd,hw,he,hg,h⟩

lemma Plane.byD (a : ℕ) (h : Plane W v s d w a wh) (h' : Plane W v s (a+1) w dh wh) :
    Plane W v s d w dh wh := by
  intro x y hd hw he hg
  rcases le_or_gt x a with ha|ha
  · exact h x y hd hw ha hg
  · exact h' x y ha hw he hg

lemma Plane.byW (a : ℕ) (h : Plane W v s d w dh a) (h' : Plane W v s d (a+1) dh wh) :
    Plane W v s d w dh wh := by
  intro x y hd hw he hg
  rcases le_or_gt y a with ha|ha
  · exact h x y hd hw he ha
  · exact h' x y hd ha he hg

def Bonus (W : WindowCert) (b : ℕ) : Prop :=
  let z := W.ones 3
  leClass4 (rowClass4 z) finalBank ∧ z.A/(z.g+1) ≤ b

instance (W : WindowCert) (b : ℕ) : Decidable (Bonus W b) := by
  unfold Bonus
  dsimp only
  unfold leClass4 leCap4
  infer_instance

lemma bonus_bound (x : Covers A J (lotOf (W.ones 3)) G) (hn : Rare A J p)
    (hp : Irreducible p) (h3 : 1 ≤ p.degreeOf 3) (hu : p.degreeOf 3 < p7000)
    (h : Bonus W b₀) : p.degreeOf 3 ≤ b₀ := by
  let z := W.ones 3
  have hd : p ^ (z.g+1) ∣ G := by
    apply pow_dvd_of_forall_hasseZ4_dvd hp h3 hu z.g G
    intro j hj
    by_contra he
    apply hn.2
    refine ⟨hasseZ4 j G,1,by simpa using he,?_,by simpa using hasCap4_C otherBank 1,?_⟩
    · apply hasCap4_mono h.1
      exact hasCap4_mono (c1 := ((rowClass4 z).1,(rowClass4 z).2-j))
        ⟨leCap4_refl _,Nat.sub_le _ _⟩ (hasCap4_hasseZ4 j x.cap)
    · intro γ hγ _
      simpa using x.van γ hγ j hj
  have hle := leClass4_trans (exactClass4_le_of_dvd x.ne hd) (leClass4_exactClass4_of_hasCap4 x.cap)
  rw [exactClass4_pow hp.ne_zero] at hle
  apply le_trans _ h.2
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _),Nat.mul_comm]
  exact hle.2

def Permit (W : WindowCert) (off f top d r i : ℕ) : Prop :=
  ∃ lo hi D R I a k s v,
    lo ≤ max W.lo (edge d r i + 1) ∧ W.hi ≤ hi ∧ d ≤ D ∧ r ≤ R ∧ i ≤ I ∧ a ≤ 800 ∧
    Bonus W a ∧ leClass4 v ((d,0,i,r),0) ∧ (r = 2 → k+s ≤ top) ∧
    Sharp (fitWindow W 0 0 off) f D R I s ∧ Slab lo hi D R I 1 a k ∧ Shuttle W v (k+s)

def Panel (W : WindowCert) : Prop :=
  Shuttle W emptyRoom 0 ∧ (1480 < W.hi → ∃ off f top,
    let V := fitWindow W 0 0 off
    inside V V.h0 f ∧
    (∀ d r i, difficult d r i → 1 ≤ i → r-i ≤ d → edge d r i < W.hi → Permit W off f top d r i) ∧
    (2340 < W.hi → ∃ v a, leClass4 v ((9,0,2,4),0) ∧ 2*top ≤ a ∧ Shuttle W v a))


end
end Koala7049
