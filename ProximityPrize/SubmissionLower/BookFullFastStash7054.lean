import ProximityPrize.SubmissionLower.BookFullFastLine7054
import ProximityPrize.SubmissionLower.BookRectRoofSingle7054

set_option autoImplicit false
set_option Elab.async false

section FullFastStash7054

set_option maxHeartbeats 1770000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {lo hi x₀ x₁ h₀ h₁ f N A B S : ℕ} {ρ σ : ℤ}
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder

open K1 (K)
open Rect.Ladder.LocalCount
open Rect.Ladder.Route
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {π : Grid}

variable {d : Seed}

theorem Safe.obtain (hd : Safe d lo hi k) (P : P1.FamilyAt 178846 M₀ Γ)
    (hm : Interval M₀ lo hi) (hg : Ready d.grid) (hk : k=0 ∨ k=1) :
    Nonempty (Stash M₀ P d lo hi k) := by
  obtain ⟨v,hz⟩ := interpolate hm.base hm.top d.lower d.upper
  have hw := hd.width hz
  have hv : v < d.grid.S * 178846 := hz.small hd.bl hd.bh
  have hn := hd.pl
  have hx := hd.ph
  rw [Seed.offer,hg.cash] at hn hx
  have ht := Price.between hg.shape hz hn hx
  have hu : Nonempty (Contact.Stored M₀ P d.grid.D d.grid.w d.a (k*d.a)
      (tax k M₀.overhead.toNat) v) := by
    rcases hk with rfl | rfl
    · simp only [tax,Seed.depth,zero_mul,Nat.cast_zero,zero_add,one_mul,add_zero] at ht hw ⊢
      exact Contact.keep_one hm.low hm.high (hv.trans_le (Nat.le_add_right _ _)) hw
        (Price.single hg.shape hg.step (hg.ordinary d.a) ht)
    simp only [tax,Seed.depth,one_mul,Nat.cast_one] at ht hw ⊢
    exact Contact.keep_two hm.low hm.high (hv.trans_le (Nat.le_add_right _ _)) hw
      (Price.budget hg.shape hg.step (hg.ordinary d.a) (hg.ordinary d.a) ht)
  obtain ⟨store⟩ := hu
  obtain ⟨y⟩ := split_of_stored store (by rcases hk with rfl|rfl <;> simp)
  exact ⟨v,hz.small hd.vl hd.vh,hz,y⟩

def enough (d : Seed) (lo hi k r c q₀ t : ℕ) : Bool :=
  decide (orderCeil k c q₀ t r lo ≤ d.lower) && decide (orderCeil k c q₀ t r hi ≤ d.upper)

lemma Stash.use {q₀ : ℕ} (s : Stash M₀ P d lo hi k) (hq : 0 < q₀)
    (he : enough d lo hi k r c q₀ t = true) :
    tax k M₀.overhead.toNat*r + spend (tax k M₀.overhead.toNat) (3*M₀.overhead.toNat) c q₀ t ≤ s.v := by
  simp only [enough,Bool.and_eq_true,decide_eq_true_eq] at he
  exact s.span.order_le hq he.1 he.2

end Fast

end
end Koala7054.Columns

end FullFastStash7054

section FullFastOffer7054

set_option maxHeartbeats 1720000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {lo hi x₀ x₁ h₀ h₁ f N A B S : ℕ} {ρ σ : ℤ}
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder

open K1 (K)
open Rect.Ladder.LocalCount
open Rect.Ladder.Route
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {π : Grid}

def sold (π : Grid) (A B : ℕ) (ρ σ : ℤ) (h c q₀ t : ℕ) :=
  let v := orderCeil 1 c q₀ t 0 h
  decide (v < π.S*178846) && decide (0 < (π.price A B ρ σ).value h v)

def sale (π : Grid) (A B : ℕ) (ρ σ : ℤ) (lo hi c q₀ t : ℕ) :=
  sold π A B ρ σ lo c q₀ t && sold π A B ρ σ hi c q₀ t

lemma Ready.tuned {q₀ : ℕ} (hg : Ready π) (P : P1.FamilyAt 178846 M₀ Γ)
    (hm : Interval M₀ lo hi) (hq₀ : 0 < q₀) (he : 0 < c)
    (ha : Band.Earn π.D π.w g A ρ) (hb : Band.Earn π.D π.w f B σ)
    (hp : sale π A B ρ σ lo hi c q₀ t = true) :
    Tuned (dense M₀ P Γ (cutBox π.D π.w A) B c q₀ t) π.D π.w A B g f := by
  simp only [sale,sold,Bool.and_eq_true,decide_eq_true_eq,hg.cash] at hp
  obtain ⟨v,hv⟩ := interpolate hm.base hm.top (orderCeil 1 c q₀ t 0 lo) (orderCeil 1 c q₀ t 0 hi)
  have hq := Price.between hg.shape hv hp.1.2 hp.2.2
  have hx := hv.order_le hq₀ le_rfl le_rfl
  simp only [order,tax,one_mul,mul_zero,zero_add] at hx
  apply tuned_of
  exact Contact.rounded_window M₀ P hm.low hm.high hq₀ he hx
    ((hv.small hp.1.1 hp.2.1).trans_le (Nat.le_add_right _ _))
    (Price.budget hg.shape hg.step ha hb hq)

end Fast

end
end Koala7054.Columns

end FullFastOffer7054

section FullFastFour7054

set_option maxHeartbeats 1890000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Fast
variable {F G : ℕ → ℤ} {m j i l y n h z p v c t g ξ : ℕ} {d e H W : ℤ}

variable {lo hi x₀ x₁ h₀ h₁ f N A B S : ℕ} {ρ σ : ℤ}
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder

open K1 (K)
open Rect.Ladder.LocalCount
open Rect.Ladder.Route
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {π : Grid}

structure Prepared (s : Suite) (lo hi : ℕ) : Prop where
  sound : Sound s hi
  deliver : ∀ {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K}
    (P : P1.FamilyAt 178846 M₀ Γ), Interval M₀ lo hi → Views M₀ P s.p

def inspect (s : Suite) (lo hi : ℕ) (π η : Grid) (ρ σ μ ν : ℤ) : Bool :=
  let p := s.p
  Sound.run s hi &&
  (decide (π.D=p.D) && decide (π.w=p.w)) &&
  (decide (η.D=p.D) && decide (η.w=p.z)) &&
  (sale π p.a p.b (π.plain p.a) (π.plain p.b) lo hi p.e p.q p.m &&
   sale π p.a p.b ρ (π.plain p.b) lo hi p.e p.q (p.m-p.i) &&
   sale π p.a p.b (π.plain p.a) σ lo hi p.e p.q (p.m-p.i) &&
   sale η p.a p.b μ ν lo hi p.e p.q (p.m-p.j))

theorem prepare (s : Suite) (lo hi : ℕ) (π η : Grid) (ρ σ μ ν : ℤ)
    (hπ : Ready π) (hη : Ready η)
    (hρ : Band.Earn π.D π.w s.p.g s.p.a ρ)
    (hσ : Band.Earn π.D π.w s.p.g s.p.b σ)
    (hμ : Band.Earn η.D η.w s.p.l s.p.a μ)
    (hν : Band.Earn η.D η.w s.p.l s.p.b ν)
    (hc : inspect s lo hi π η ρ σ μ ν = true) : Prepared s lo hi := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hs,⟨hd,hw⟩⟩,⟨he,hz⟩⟩,⟨⟨⟨hm,h₁⟩,h₂⟩,h₃⟩⟩ := hc
  have hs' := Sound.ok _ _ hs
  refine ⟨hs',?_⟩
  intro _ _ M₀ Γ P ht
  have hp := hs'.base.ep
  have hqq := hs'.base.qp
  have ha := hπ.ordinary s.p.a
  have hb := hπ.ordinary s.p.b
  have hu := hπ.tuned P ht hqq hp ha hb hm
  have hv := hπ.tuned P ht hqq hp hρ hb h₁
  have hx := hπ.tuned P ht hqq hp ha hσ h₂
  have hy := hη.tuned P ht hqq hp hμ hν h₃
  rw [hd,hw] at hu hv hx
  rw [he,hz] at hy
  refine ⟨?_,⟨hv,hx⟩,hy⟩
  intro h
  obtain ⟨f,hne,hf,_⟩ := hu.sample
  exact hne (Ideal.mem_bot.mp (h f hf))

end Fast

end
end Koala7054.Columns

end FullFastFour7054

section FullRangeBox7054

set_option maxHeartbeats 1690000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

structure Box where
  d : ℕ
  w : ℕ

def Box.cap (x : Box) : Cap4 := (x.d,min x.d x.w,x.w/2,x.w)

def Box.covers (x : Box) (L : Cap4) : Prop := L.1 ≤ x.d ∧ L.2.2.2 ≤ x.w

def Box.run (x : Box) : Bool :=
  decide (2 ≤ x.w) && decide (x.w ≤ 2*x.d) && decide (x.w = 2*(x.w/2)) && decide (x.d ≤ 16000)

def Box.volume (x : Box) := if x.w ≤ x.d then 3*x.w^2*(2*x.d-x.w)
  else 4*x.d^3-(2*x.d-x.w)^3

def Box.size (x : Box) := up x.volume 4
def Box.shadow (x : Box) := min x.d x.w * (2*x.d-min x.d x.w)

variable {X₀ : Box}

lemma Box.room (hx : X₀.run = true) : Room X₀.cap := by
  simp only [Box.run,Bool.and_eq_true,decide_eq_true_eq] at hx
  constructor
  · simp only [Chamber4,Box.cap]; omega
  · simp only [leCap4,J0Class4,Box.cap]; omega
  exact hx.2

lemma Box.le (hc : Chamber4 L) (hl : X₀.covers L) : leCap4 L X₀.cap := by
  simp only [Box.covers,Chamber4] at *
  simp only [leCap4,Box.cap]
  omega

lemma Box.packed (hd : X₀.d ≤ D) (hw : X₀.w ≤ w) : leCap4 X₀.cap (Slim.box D w) :=
  ⟨hd,(min_le_right _ _).trans hw,Nat.div_le_div_right hw,hw⟩

lemma Box.width (hx : X₀.run = true) : X₀.w ≤ 2*X₀.d := by
  simp only [Box.run,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact hx.1.1.2

end Range

end
end Koala7054.Columns

end FullRangeBox7054

section FullRangeVolume7054

set_option maxHeartbeats 1850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {x Y₀ : Box}


def ceiling (hi : ℕ) := (131071+hi+1)*(131071+hi)

lemma ceiling_peak (h : M₀.overhead.toNat ≤ hi) : Roof.peak M₀ ≤ (ceiling hi:ℚ) := by
  unfold Roof.peak ceiling b7000
  dsimp
  exact_mod_cast Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left h 131071) 1)
    (Nat.add_le_add_left h 131071)

lemma Box.cube (hx : x.run = true) : Roof.power x.cap = x.volume := by
  change Roof.volume x.d x.w = _
  unfold Roof.volume Box.volume
  have hw := Box.width hx
  by_cases h : x.w ≤ x.d
  · rw [if_pos h,if_pos (Nat.cast_le.mpr h),Nat.cast_mul,Nat.cast_sub hw]
    push_cast
    rfl
  have he : (2*x.d-x.w)^3 ≤ 4*x.d^3 :=
    (Nat.pow_le_pow_left (by omega : 2*x.d-x.w ≤ x.d) _).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  rw [if_neg h,if_neg (mt Nat.cast_le.mp h),Nat.cast_sub he,Nat.cast_pow,Nat.cast_sub hw]
  push_cast
  rfl

lemma Box.estimate (hx : x.run = true) : (J4 x.cap:ℚ) ≤ x.size := by
  have hv : 4*(J4 x.cap:ℚ) ≤ Roof.power x.cap :=
    Roof.J_bound (Box.room hx).ok (Box.width hx) le_rfl le_rfl
  rw [Box.cube hx] at hv
  apply le_trans _ (up_bound x.volume (by decide : 0 < 4))
  push_cast
  linarith

lemma Box.qeq (x : Box) : (M4 x.cap x.cap ray3:ℚ) = x.shadow := by
  rw [Roof.square_P,Box.shadow,Nat.cast_mul,Nat.cast_sub (by omega : min x.d x.w ≤ 2*x.d)]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  rfl

def Box.back (x : Box) (hi : ℕ) :=
  600000*x.d*x.d + 2*ceiling hi*x.shadow

def Box.capital (x : Box) (hi : ℕ) := (2710000+3*ceiling hi)*x.size

lemma Box.extra (x : Box) (hi : ℕ) :
    Roof.extra x.cap x.cap (ceiling hi) = (x.back hi:ℚ) := by
  rw [Roof.extra,x.qeq,Box.back]
  push_cast
  rfl

lemma Box.fund (hx : x.run = true) (hi : ℕ) :
    Roof.G x.cap (ceiling hi) ≤ (x.capital hi:ℚ) := by
  rw [Roof.G,Box.cube hx,Box.capital, mul_div_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast up_bound x.volume (by decide : 0 < 4))
    (by positivity)

end Range

end
end Koala7054.Columns

end FullRangeVolume7054

section FullRangeStrip7054

set_option maxHeartbeats 1570000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {x Y₀ : Box}


def Box.fee (x y : Box) (hi r : ℕ) :=
  up (x.back hi) ((r+1)^2) + up (1100000*x.size) (r+1) + 542000*y.size

lemma Box.over (hx : x.run = true) (hy : Y₀.run = true) (hi r : ℕ) :
    overhead x.cap Y₀.cap (ceiling hi) r ≤ (x.fee Y₀ hi r:ℚ) := by
  rw [overhead,Box.extra,Box.fee,Nat.cast_add,Nat.cast_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact_mod_cast up_bound (x.back hi) (show 0 < (r+1)^2 by positivity)
  · have hh : 1100000*(J4 x.cap:ℚ) ≤ 1100000*x.size :=
      mul_le_mul_of_nonneg_left (Box.estimate hx) (by norm_num)
    exact (div_le_div_of_nonneg_right hh (by positivity)).trans
      (by exact_mod_cast up_bound (1100000*x.size) (Nat.succ_pos r))
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Box.estimate hy) (by norm_num)

structure Strip where
  base : Box
  side : Box
  top : Box

def strip (d : Seed) (a b : Box) : Strip :=
  ⟨⟨d.grid.D-a.d,d.grid.w-a.w⟩,⟨b.d,min d.grid.w (2*b.d)⟩,⟨d.grid.D,b.w⟩⟩

def finish (d : Seed) : Box := ⟨d.grid.D,d.grid.w⟩
def empty : Box := ⟨0,0⟩
def whole (d : Seed) : Strip := strip d empty (finish d)

def Strip.run (s : Strip) := s.base.run && s.side.run && s.top.run
def Strip.capital (s : Strip) (hi : ℕ) := max (s.side.capital hi) (s.top.capital hi)
def Strip.fee (s : Strip) (hi r : ℕ) := max (s.side.fee s.base hi r) (s.top.fee s.base hi r)

def Within (y : Stash M₀ P d lo hi k) (s : Strip) :=
  leCap4 (cap4OfPoly5 y.split.f) s.base.cap ∧
    (s.side.covers (exactCap4 y.split.S) ∨ s.top.covers (exactCap4 y.split.S))

def Below (y : Stash M₀ P d lo hi k) (a : Box) :=
  a.d ≤ (exactCap4 y.split.S).1 ∧ a.w ≤ (exactCap4 y.split.S).2.2.2

end Range

end
end Koala7054.Columns

end FullRangeStrip7054

section FullRangeSplit7054

set_option maxHeartbeats 1570000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


lemma Below.first (y : Stash M₀ P d lo hi k) : Below y empty :=
  ⟨Nat.zero_le _,Nat.zero_le _⟩

lemma Below.fit (ha : Below y a₀) :
    leCap4 (cap4OfPoly5 y.split.f) (strip d a₀ b₀).base.cap := by
  have h := y.split.total
  simp only [leCap4,addCap4,Slim.box] at h
  apply Box.le (chamber4_cap4OfPoly5 _)
  simp only [Box.covers,strip]
  unfold Below at ha
  omega

lemma Below.split (ha : Below y a₀) (b₀ : Box) :
    Within y (strip d a₀ b₀) ∨ Below y b₀ := by
  have h := y.split.total
  have hc := chamber4_exactCap4 y.split.S
  simp only [leCap4,addCap4,Slim.box] at h
  by_cases hh : Below y b₀
  · exact .inr hh
  refine .inl ⟨ha.fit,?_⟩
  simp only [strip,Box.covers]
  unfold Below at hh
  unfold Chamber4 at hc
  omega

lemma Below.last (ha : Below y a₀) : Within y (strip d a₀ (finish d)) := by
  refine ⟨ha.fit,.inr ?_⟩
  have h := y.split.total
  simp only [leCap4,addCap4,Slim.box] at h
  simp only [strip,finish,Box.covers]
  omega

lemma Within.full (y : Stash M₀ P d lo hi k) : Within y (whole d) := (Below.first y).last

lemma Within.choose (hy : Within y s₀) (hs : s₀.run = true) :
    ∃ x : Box, x.run = true ∧ leCap4 (exactCap4 y.split.S) x.cap ∧
      x.capital hi ≤ s₀.capital hi ∧ ∀ r, x.fee s₀.base hi r ≤ s₀.fee hi r := by
  simp only [Strip.run,Bool.and_eq_true] at hs
  rcases hy.2 with h|h
  · exact ⟨s₀.side,hs.1.2,Box.le (chamber4_exactCap4 _) h,le_max_left _ _,
      fun _ => le_max_left _ _⟩
  exact ⟨s₀.top,hs.2,Box.le (chamber4_exactCap4 _) h,le_max_right _ _,
    fun _ => le_max_right _ _⟩

end Range

end
end Koala7054.Columns

end FullRangeSplit7054

section FullRangeRatio7054

set_option maxHeartbeats 1780000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

def unit : ℕ := 100000000
def level (b : ℕ) : ℚ := b / (unit:ℚ)

structure Line where
  r : ℕ
  b : ℕ
  next : ℕ

def slope (G B a r : ℕ) :=
  decide (a ≤ unit) && decide
    (G*(unit-a)^2 ≤ (unit^2+unit*a+a^2)*(r+1)^3*B)

def adequate (s : Strip) (hi B N : ℕ) (l : Line) :=
  decide (B*l.b^3 + (l.next+s.fee hi l.r)*unit^3 ≤ N*unit^3)

def viable (s : Strip) (hi B N : ℕ) : ℕ → ℕ → List Line → Bool
  | _, b, [] => decide (unit ≤ b)
  | t, a, l::ls => decide (l.r ≤ t) && slope (s.capital hi) B a l.r &&
      adequate s hi B N l && viable s hi B N l.r l.b ls

def follow (R : ℕ → ℕ → Prop) : List Line → Prop
  | [] => True
  | l::ls => R l.r l.next ∧ follow R ls

lemma unit_pos : 0 < (unit:ℚ) := by exact_mod_cast (by decide : 0 < unit)

lemma slope_ok (h : slope G₀ B₀ a₁ r = true) : Roof.step G₀ B₀ r (level a₁) := by
  simp only [slope,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : (G₀:ℚ)*(unit-a₁:ℚ)^2 ≤
      ((unit:ℚ)^2+unit*a₁+(a₁:ℚ)^2)*(r+1:ℚ)^3*B₀ := by
    have H := (Nat.cast_le (α:=ℚ)).mpr h.2
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_sub h.1] at H
    exact H
  unfold Roof.step level
  have := unit_pos
  field_simp
  linarith only [hh]

lemma adequate_ok {s₀ : Strip} {l : Line} (h : adequate s₀ hi B₀ N l = true) :
    (B₀:ℚ)*level l.b^3 + s₀.fee hi l.r ≤ (N:ℚ)-l.next := by
  simp only [adequate,decide_eq_true_eq] at h
  have he := (Nat.cast_le (α:=ℚ)).mpr h
  push_cast at he
  unfold level
  have := unit_pos
  field_simp
  linarith only [he]

end Range

end
end Koala7054.Columns

end FullRangeRatio7054

section FullRangeProof7054

set_option maxHeartbeats 1870000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

def roomAt (s : Strip) (hi N : ℕ) (R : ℕ → ℕ → Prop) (r : ℕ) (C : ℚ) :=
  ∃ n : ℕ, C+s.fee hi r ≤ (N:ℚ)-n ∧ R r n

lemma makeSteps {ls : List Line} {t' : ℕ}
    (he : viable s₀ hi B₀ N t a₁ ls = true) (hh : follow R ls) (ht : t ≤ t') :
    Roof.Chain (s₀.capital hi) B₀ (roomAt s₀ hi N R) t' (level a₁) := by
  induction ls generalizing t a₁ t' with
  | nil =>
    simp only [viable,decide_eq_true_eq] at he
    apply Roof.Chain.done
    rw [level,le_div_iff₀ unit_pos,one_mul]
    exact_mod_cast he
  | cons l ls ih =>
    simp only [viable,Bool.and_eq_true,decide_eq_true_eq] at he
    refine .move (b:=level l.b) (he.1.1.1.trans ht) ?_ (slope_ok he.1.1.2)
      ⟨l.next,adequate_ok he.1.2,hh.1⟩ (ih he.2 hh.2 le_rfl)
    exact div_nonneg (Nat.cast_nonneg _) unit_pos.le

structure Schedule (s : Strip) (hi N : ℕ) (R : ℕ → ℕ → Prop) : Prop where
  ok : s.run = true
  ladder : ∃ B : ℕ, Roof.Ladder (s.capital hi) B (roomAt s hi N R)

lemma schedule (s : Strip) (hi N B : ℕ) (ls : List Line) (R : ℕ → ℕ → Prop)
    (h : (s.run && viable s hi B N 16000 0 ls) = true)
    (hh : follow R ls) : Schedule s hi N R := by
  have he := Bool.and_eq_true _ _ |>.mp h
  refine ⟨he.1,B,Nat.cast_nonneg _,fun t ht => ?_⟩
  simpa only [level,Nat.cast_zero,zero_div] using makeSteps he.2 hh ht

lemma Schedule.take (h : Schedule s₀ hi N R) (hm : Interval M₀ lo hi)
    (hy : Within y s₀) :
    ∃ r n, R r n ∧ Loss Γ (y.split.good r) ((N:ℚ)-n) := by
  obtain ⟨B,hB⟩ := h.ladder
  obtain ⟨x,hx,hl,hg,hf⟩ := hy.choose h.ok
  have hb := h.ok
  simp only [Strip.run,Bool.and_eq_true] at hb
  have hc := hb.1.1
  obtain ⟨r,C,⟨n,hc',hr⟩,hLoss⟩ := y.split.find (Box.room hx) (Box.room hc)
    hm.rangeOK (ceiling_peak hm.top) hl hy.1 hB ((Box.fund hx hi).trans (Nat.cast_le.mpr hg))
  refine ⟨r,n,hr,hLoss.mono (fun _ _ h => h) ?_⟩
  exact (add_le_add le_rfl ((Box.over hx hc hi r).trans (Nat.cast_le.mpr (hf r)))).trans hc'

end Range

end
end Koala7054.Columns

end FullRangeProof7054

section FullRangeLeaf7054

set_option maxHeartbeats 2080000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35523 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178846 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}

lemma Within.grant {q₀ : ℕ} (hy : Within y s₀) (hs : s₀.run = true)
    (ha : A ⊆ Γ) (hv : ∀ γ ∈ A, y.split.good r γ)
    (hq₀ : 0 < q₀) (he : 0 < i) (ht : enough d lo hi k r i q₀ t = true) :
    Grant M₀ P A s₀.base.cap d.a (k*d.a) i q₀ t y.split.f := by
  obtain ⟨x,hx,hc,_,_⟩ := hy.choose hs
  exact Split.grant (Box.room hx) hc hy.1 ha hv (by unfold tax;omega) hq₀ he y.tiny (y.use hq₀ ht)

def ready (x y : Box) (d₁ d₂ : Seed) (lo hi r₁ r₂ N : ℕ)
    (s : Suite) (m n : ℕ) : Bool :=
  let p := s.p
  (decide (x.d ≤ p.D) && decide (x.w ≤ p.w)) &&
  (decide (y.d ≤ p.D) && decide (y.w ≤ p.w)) &&
  (decide (d₁.a ≤ p.a) && decide (d₂.a ≤ p.a) && decide (d₂.a ≤ p.b)) &&
  (decide (p.m-p.i ≤ max m n) && decide (p.m-p.j ≤ m) && decide (2*(p.m-p.j) ≤ n)) &&
  (enough d₁ lo hi 0 r₁ p.e p.q m && enough d₂ lo hi 1 r₂ p.e p.q n) && decide (s.charge hi ≤ N)

def Leaf (x y : Box) (d₁ d₂ : Seed) (lo hi r₁ r₂ N : ℕ) : Prop :=
  ∃ (s : Suite) (m n : ℕ), Prepared s lo hi ∧ ready x y d₁ d₂ lo hi r₁ r₂ N s m n = true

theorem Leaf.count (h : Leaf s₁.base s₂.base d₁ d₂ lo hi r₁ r₂ N)
    (rule : IsolatedJet22JSpec7014) (hm : Interval M₀ lo hi)
    {q : Stash M₀ P d₁ lo hi 0} {f : Stash M₀ P d₂ lo hi 1}
    (hq : Within q s₁) (hf : Within f s₂)
    (h₁ : s₁.run = true) (h₂ : s₂.run = true)
    (hA : A ⊆ Γ) (ha : ∀ γ ∈ A, q.split.good r₁ γ ∧ f.split.good r₂ γ) :
    (A.card:ℚ) ≤ N := by
  obtain ⟨s,m,n,hp,hr⟩ := h
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩,⟨⟨aq,af⟩,bf⟩⟩,⟨⟨ht,hm'⟩,hn'⟩⟩,⟨hc,hd⟩⟩,hn⟩ := hr
  have hg := hp.sound.base.ep
  have hqq := hp.sound.base.qp
  have hu := hq.grant h₁ hA (fun γ hγ => (ha γ hγ).1) hqq hg hc
  have hv := hf.grant h₂ hA (fun γ hγ => (ha γ hγ).2) hqq hg hd
  have hu' := congrArg (fun b => Grant M₀ P A s₁.base.cap d₁.a b s.p.e s.p.q m q.split.f) (Nat.zero_mul d₁.a)
  have hv' := congrArg (fun b => Grant M₀ P A s₂.base.cap d₂.a b s.p.e s.p.q n f.split.f) (Nat.one_mul d₂.a)
  have hh : Fits s.p s₁.base.cap s₂.base.cap d₁.a d₂.a m n :=
    ⟨Box.packed x₁ x₂,Box.packed y₁ y₂,aq,af,bf,ht,hm',hn'⟩
  have hbid := hp.sound.bid hm.rangeOK hm.top (hp.deliver P hm) hh
  exact (hbid.count rule hm.rangeOK hA (hu'.mp hu) (hv'.mp hv)).trans (Nat.cast_le.mpr hn)

end Range

end
end Koala7054.Columns

end FullRangeLeaf7054
