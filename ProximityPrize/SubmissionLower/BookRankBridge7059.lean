import ProximityPrize.SubmissionLower.BookFullRangeCount7054
import ProximityPrize.SubmissionLower.BookLayerLead7059

set_option autoImplicit false
set_option Elab.async false

section RankBridge7059

set_option maxHeartbeats 2080000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Rise
open Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}


open Koala7054.Layer
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7000.StaticDiff (Cstat)
variable {B : Finset K} {g₀ : Poly4} {r₀ : ℕ}

def now (d : Seed) (r : ℕ) : Seed := ⟨d.grid,d.a,r,r⟩

lemma use_now (hm : Interval M₀ lo hi)
    (hc : enough (now d r) lo hi 0 0 i n = true) :
    spend 47729 (3*M₀.overhead.toNat) i n ≤ r := by
  obtain ⟨v,hv⟩ := interpolate hm.base hm.top r r
  have hx : v = r := by
    obtain ⟨a,b,ha,_,he⟩ := hv.mix
    rw [he,←Nat.add_mul,Nat.mul_div_cancel_left _ ha]
  subst v
  simp only [enough,Bool.and_eq_true,decide_eq_true_eq,now] at hc
  simpa only [order,tax,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
    hv.order_le hc.1 hc.2

abbrev testStrip (d₁ d₂ : Seed) (s₂ : Strip) (lo hi r₁ : ℕ) :=
  Leaf (finish d₁) s₂.base (now d₁ r₁) d₂ lo hi 0

abbrev testRow (d₁ d₂ : Seed) (lo hi r₁ : ℕ) :=
  testStrip d₁ d₂ (whole d₂) lo hi r₁

theorem pieceStrip (h : testStrip d₁ d₂ s₂ lo hi r₁ r₂ N)
    (rule : IsolatedJet22JSpec7014) (hm : Interval M₀ lo hi)
    (hq : Hold M₀ P d₁.grid.D d₁.grid.w d₁.a r₁ g₀)
    {f : Stash M₀ P d₂ lo hi 1} (hf : Within f s₂)
    (h₂ : s₂.run = true) (hA : A ⊆ Γ)
    (hvq : ∀ γ ∈ A, clear M₀ P g₀ γ) (ha : ∀ γ ∈ A, f.split.good r₂ γ) :
    (A.card:ℚ) ≤ N := by
  obtain ⟨s,m,n,hp,hr⟩ := h
  simp only [Range.ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩,⟨⟨aq,af⟩,bf⟩⟩,⟨⟨ht,hm'⟩,hn'⟩⟩,⟨hc,hd⟩⟩,hn⟩ := hr
  have hg := hp.sound.base.ep
  have hu := Layer.grant hq hA hvq hg (use_now hm hc)
  have hv := hf.grant h₂ hA (fun γ hγ => ha γ hγ) hg hd
  have hv' := congrArg (fun b => Grant M₀ P A s₂.base.cap d₂.a b s.p.e n f.split.f) (Nat.one_mul d₂.a)
  have hh : Fits s.p (Slim.box d₁.grid.D d₁.grid.w) s₂.base.cap d₁.a d₂.a m n :=
    ⟨⟨x₁,x₂,Nat.div_le_div_right x₂,x₂⟩,Box.packed y₁ y₂,aq,af,bf,ht,hm',hn'⟩
  have hbid := hp.sound.bid hm.rangeOK hm.top (hp.deliver P hm) hh
  exact (hbid.count rule hm.rangeOK hA hu (hv'.mp hv)).trans (Nat.cast_le.mpr hn)

theorem piece (h : testRow d₁ d₂ lo hi r₁ r₂ N)
    (rule : IsolatedJet22JSpec7014) (hm : Interval M₀ lo hi)
    (hq : Hold M₀ P d₁.grid.D d₁.grid.w d₁.a r₁ g₀)
    {f : Stash M₀ P d₂ lo hi 1} (hf : Within f (whole d₂))
    (h₂ : (whole d₂).run = true) (hA : A ⊆ Γ)
    (hvq : ∀ γ ∈ A, clear M₀ P g₀ γ) (ha : ∀ γ ∈ A, f.split.good r₂ γ) :
    (A.card:ℚ) ≤ N :=
  pieceStrip h rule hm hq hf h₂ hA hvq ha

end Rise
end
end Koala7054.Columns

end RankBridge7059

section RankGate7059

set_option maxHeartbeats 2080000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Rise
open Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}


open Koala7054.Layer
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7000.StaticDiff (Cstat)
variable {B : Finset K} {g₀ : Poly4} {r₀ : ℕ}

inductive WindowCover (d f : Seed) (lo hi r n : ℕ) : Box → Prop
  | last (a : Box) :
      Schedule (strip f a (finish f)) hi n (testStrip d f (strip f a (finish f)) lo hi r) →
      WindowCover d f lo hi r n a
  | more (a b : Box) :
      Schedule (strip f a b) hi n (testStrip d f (strip f a b) lo hi r) →
      WindowCover d f lo hi r n b →
      WindowCover d f lo hi r n a

def window (d : Seed) (lo hi r n : ℕ) : Prop :=
  ∃ f : Seed, Ready f.grid ∧ Safe f lo hi 1 ∧
    WindowCover d f lo hi r n empty

lemma window.ofWhole (f : Seed) (hf : Ready f.grid) (hs : Safe f lo hi 1)
    (h : Schedule (whole f) hi n (testRow d f lo hi r)) : window d lo hi r n :=
  ⟨f, hf, hs, .last empty h⟩

lemma WindowCover.limit {f : Seed} {a₀ : Box}
    (h : WindowCover d f lo hi r N a₀) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hB : B ⊆ Γ)
    (hq : Hold M₀ P d.grid.D d.grid.w d.a r g₀)
    (hg : ∀ γ ∈ B, clear M₀ P g₀ γ)
    {st : Stash M₀ P f lo hi 1} (hb : Below st a₀) : (B.card:ℚ) ≤ N := by
  induction h with
  | last a hs =>
    have hu := hb.last
    obtain ⟨i,j,hL,hc⟩ := hs.take hm hu
    have hx : Loss B (st.split.good i) ((N:ℚ)-j) := fun D hD hh => hc _ (hD.trans hB) hh
    obtain ⟨A,hA,ha,hl⟩ := hx.take
    have hp := pieceStrip hL rule hm hq hu hs.ok (hA.trans hB) (fun γ hγ => hg _ (hA hγ)) ha
    linarith only [hl,hp]
  | more a b hs _ ih =>
    rcases hb.split b with hu | hb'
    · obtain ⟨i,j,hL,hc⟩ := hs.take hm hu
      have hx : Loss B (st.split.good i) ((N:ℚ)-j) := fun D hD hh => hc _ (hD.trans hB) hh
      obtain ⟨A,hA,ha,hl⟩ := hx.take
      have hp := pieceStrip hL rule hm hq hu hs.ok (hA.trans hB) (fun γ hγ => hg _ (hA hγ)) ha
      linarith only [hl,hp]
    · exact ih hb'

lemma window.limit (h : window d lo hi r N) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hB : B ⊆ Γ)
    (hq : Hold M₀ P d.grid.D d.grid.w d.a r g₀)
    (hg : ∀ γ ∈ B, clear M₀ P g₀ γ) : (B.card:ℚ) ≤ N := by
  obtain ⟨f,hf,hy,hc⟩ := h
  obtain ⟨a⟩ := hy.obtain P hm hf (.inr rfl)
  exact hc.limit rule hm hB hq hg (Below.first a)

def forcedAt (M₀ : P1.ModelAt 35619 u₀ δ) {Γ : Finset K} (P : P1.FamilyAt 178798 M₀ Γ)
    (d : Seed) (hi r z : ℕ) :=
  Force M₀ P d.grid.D d.grid.w d.a (ceiling hi) r z

lemma shape (h : d.grid.w ≤ d.grid.D) :
    (finish d).cap = Slim.box d.grid.D d.grid.w := by
  simp only [Box.cap,finish,Slim.box,min_eq_right h]

lemma window.due (h : window d lo hi r n) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hx : d.grid.w ≤ d.grid.D) (hu : (finish d).run = true)
    (hb : n + 542000 * (finish d).size + z ≤ N)
    (hn : N < Γ.card) :
    forcedAt M₀ P d hi r z := by
  have he := Box.estimate hu
  have ht := Box.room hu
  rw [shape hx] at he ht
  apply force_limit hm.rangeOK ht (ceiling_peak hm.top) (constant_le hm.rangeOK) hn
  intro B hB q hq hg
  have hd := h.limit rule hm hB hq hg
  have hy : (n:ℚ) + 542000 * ((finish d).size:ℚ) + z ≤ N := by exact_mod_cast hb
  linarith only [hd,he,hy]

structure Stop where
  v : ℕ
  z : ℕ
  n : ℕ

def doors (d : Seed) (lo hi : ℕ) : List Stop → Prop
 | [] => True
 | t::ts => window d lo hi t.v t.n ∧ doors d lo hi ts

def costOK (d : Seed) (N : ℕ) (t : Stop) :=
  decide (t.n + 542000 * (finish d).size + t.z ≤ N)

def secured (M₀ : P1.ModelAt 35619 u₀ δ) {Γ : Finset K} (P : P1.FamilyAt 178798 M₀ Γ)
    (d : Seed) (hi : ℕ) (ts : List Stop) :=
  ∀ t ∈ ts, forcedAt M₀ P d hi t.v t.z

lemma doors.sound {ts : List Stop} (h : doors d lo hi ts) (rule : IsolatedJet22JSpec7014)
    (hm : Interval M₀ lo hi) (hx : d.grid.w ≤ d.grid.D) (hu : (finish d).run = true)
    (hb : ts.all (costOK d N) = true) (hn : N < Γ.card) :
    secured M₀ P d hi ts := by
  intro t ht
  have hw : window d lo hi t.v t.n := by
    clear hb
    induction ts with
    | nil => simp at ht
    | cons a ts ih =>
      rcases List.mem_cons.mp ht with h'|h'
      · subst t;exact h.1
      exact ih h.2 h'
  exact hw.due rule hm hx hu (of_decide_eq_true (List.all_eq_true.mp hb _ ht)) hn

end Rise
end
end Koala7054.Columns

end RankGate7059

section RankStep7059

set_option maxHeartbeats 2080000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Rise
open Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}


open Koala7054.Layer
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7000.StaticDiff (Cstat)
variable {B : Finset K} {g₀ : Poly4} {r₀ : ℕ}

variable {ts : List Stop} {G₂ : ℕ} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : ℕ}

def scale : ℕ := 1000000
def frac (a : ℕ) : ℚ := (a:ℚ) / scale

lemma scale_pos : 0 < (scale:ℚ) := Nat.cast_pos.mpr (by decide)

def edge (G₀ G₂ k a b x y : ℕ) : Bool :=
  let r := y-x
  let m := scale*k
  decide (a*m^3 + r^2*(G₀*r+G₂*m) ≤ b*m^3)

lemma edge_pass (h : edge G₀ G₂ k X₀ X₁ Y₀ Y₁ = true) (hk : 0 < k) :
    stepFee G₀ G₂ X₀ (frac Y₀) k X₁ (frac Y₁) := by
  let r := Y₁-Y₀
  simp only [edge,decide_eq_true_eq] at h
  have he : (X₀:ℚ)*((scale:ℚ)*k)^3 +
      (r:ℚ)^2 * (G₀*r+G₂*((scale:ℚ)*k)) ≤ (X₁:ℚ)*((scale:ℚ)*k)^3 := by
    exact_mod_cast h
  have hr : (Y₁:ℚ) ≤ Y₀+(r:ℚ) := by exact_mod_cast (show Y₁ ≤ Y₀+r by omega)
  have hs := scale_pos
  have hh : 0 < (k:ℚ) := Nat.cast_pos.mpr hk
  refine ⟨r/((scale:ℚ)*k),by positivity,?_,?_⟩
  · unfold frac
    rw [←div_div, mul_div_cancel₀ _ hh.ne', ←add_div]
    exact div_le_div_of_nonneg_right hr hs.le
  · unfold Layer.price
    field_simp
    linarith only [he]

end Rise
end
end Koala7054.Columns

end RankStep7059

section RankPage7059

set_option maxHeartbeats 2080000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Rise
open Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}


open Koala7054.Layer
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7000.StaticDiff (Cstat)
variable {B : Finset K} {g₀ : Poly4} {r₀ : ℕ}

variable {ts : List Stop} {G₂ : ℕ} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : ℕ}

structure Page where
  atV : ℕ
  start : ℕ
  tithe : ℕ
  fees : List ℕ

def score (s : List Stop) (v : ℕ) : ℕ :=
  match s with
  | [] => 0
  | t::ts => if t.v ≤ v then t.z else score ts v

lemma secured.atScore (hs : secured M₀ P d hi ts) (v : ℕ) :
    forcedAt M₀ P d hi v (score ts v) := by
  induction ts with
  | nil => exact Force.zero (Nat.cast_nonneg _)
  | cons t ts ih =>
    rw [score]
    split
    · rename_i ht
      exact Force.more (Nat.cast_nonneg _) (hs t (List.mem_cons_self ..)) ht le_rfl
    exact ih fun x h => hs x (List.mem_cons_of_mem _ h)

def Page.time (p : Page) (i : ℕ) := p.start + i*47729
def Page.atCost (p : Page) (ts : List Stop) : ℕ → ℕ
  | 0 => 0
  | i+1 => score ts (p.time i)
def Page.fromFee (p : Page) : ℕ → ℕ
  | 0 => 0
  | i+1 => p.fees[i]?.getD 0

def Page.each (p : Page) (ts : List Stop) (G B : ℕ) : Bool :=
  let n := p.fees.length
  (List.range (n+1)).all fun j =>
    (List.range j).all fun i =>
      edge G B (n-i) (p.atCost ts i) (p.atCost ts j) (p.fromFee i) (p.fromFee j)

def Page.ok (p : Page) (ts : List Stop) (G B : ℕ) : Bool :=
  let n := p.fees.length
  decide (p.time n ≤ p.atV+47729) &&
  decide (n ≤ p7000) && decide (p.tithe ≤ p.fromFee n) && p.each ts G B

variable {p : Page}

lemma Page.sound (hs : secured M₀ P d hi ts) (h : p.ok ts G₀ G₂ = true) :
    Test M₀ P d.grid.D d.grid.w d.a (ceiling hi) G₀ G₂ p.atV (frac p.tithe) := by
  simp only [Page.ok, Page.each, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨hp,hn⟩,hf⟩,ha⟩ := h
  refine ⟨p.time,p.fees.length,fun i => (p.atCost ts i:ℚ),fun i => frac (p.fromFee i),
    fun i => by unfold Page.time;omega,hn,hp,fun i _ => hs.atScore (p.time i),
    ⟨by simp [atCost],by simp [frac,fromFee],?_⟩,?_⟩
  · intro j hj i hi
    have he := edge_pass (ha j (Nat.lt_succ_of_le hj) i hi)
      (Nat.sub_pos_of_lt (hi.trans_le hj))
    rw [Nat.cast_sub (hi.le.trans hj)] at he
    exact he
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hf) scale_pos.le

end Rise
end
end Koala7054.Columns

end RankPage7059

section RankLedger7059

set_option maxHeartbeats 2080000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Rise
open Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}


open Koala7054.Layer
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7000.StaticDiff (Cstat)
variable {B : Finset K} {g₀ : Poly4} {r₀ : ℕ}

variable {ts : List Stop} {G₂ : ℕ} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : ℕ}

variable {m₀ : ℕ} {ps : List Page} {p : Page}

def bill (m₀ : ℕ) (p : Page) : List Page → ℕ
  | [] => 0
  | q::qs => (q.atV-p.atV)*(m₀-p.tithe)^3 + bill m₀ q qs

def proof (ts : List Stop) (g b s : ℕ) (p : Page) : List Page → Bool
  | [] => p.ok ts g b && decide (s ≤ p.tithe)
  | q::qs => p.ok ts g b && decide (p.atV ≤ q.atV) && proof ts g b s q qs

def full (b : ℕ) : ℚ := (b:ℚ)/(scale:ℚ)^3

lemma full_add (i j k : ℕ) : full (i*j^3+k) = i*(frac j)^3 + full k := by
  rw [full,full,frac,div_pow]
  push_cast
  ring

lemma proof.sound (hs : secured M₀ P d hi ts)
    (hx : 1 + Roof.stake (Slim.box d.grid.D d.grid.w) ray4 ≤ frac m₀)
    (h : proof ts G₀ G₂ m₀ p ps = true) :
    SumOK M₀ P d.grid.D d.grid.w d.a (ceiling hi) G₀ G₂ p.atV (full (bill m₀ p ps)) := by
  induction ps generalizing p with
  | nil =>
    simp only [proof,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [bill,show full 0 = 0 by simp [full]]
    exact SumOK.endAt (Page.sound hs h.1)
      (hx.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2) scale_pos.le))
  | cons q qs ih =>
    simp only [proof,Bool.and_eq_true,decide_eq_true_eq] at h
    have hw : frac m₀ ≤ frac p.tithe + frac (m₀-p.tithe) := by
      rw [frac,frac,frac,←add_div]
      apply div_le_div_of_nonneg_right _ scale_pos.le
      exact_mod_cast (show m₀ ≤ p.tithe+(m₀-p.tithe) by omega)
    rw [bill,full_add]
    apply SumOK.add (Page.sound hs h.1.1) (div_nonneg (Nat.cast_nonneg _) scale_pos.le) (hx.trans hw)
    rw [Nat.add_sub_of_le h.1.2]
    exact ih h.2

end Rise
end
end Koala7054.Columns

end RankLedger7059

section RankFrame7059

set_option maxHeartbeats 2080000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Rise
open Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}


open Koala7054.Layer
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7000.StaticDiff (Cstat)
variable {B : Finset K} {g₀ : Poly4} {r₀ : ℕ}

variable {ts : List Stop} {G₂ : ℕ} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : ℕ}

structure Ticket where
  G : ℕ
  B : ℕ
  pad : ℕ
  pages : List Page

def Ticket.ready (q : Ticket) (d : Seed) (hi : ℕ) : Bool :=
  let C := Slim.box d.grid.D d.grid.w
  let T : ℚ := ceiling hi
  decide (0 < Layer.rate C) && decide (0 < Layer.belt C) &&
  decide (Roof.G C T ≤ q.G) && decide (Layer.quad C T ≤ q.B) &&
  decide (1 + Roof.stake C ray4 ≤ frac q.pad)

variable {y₀ : Ticket}

lemma Ticket.sound (hd : (finish d).run = true) (hw : d.grid.w ≤ d.grid.D)
    (h : y₀.ready d hi = true) :
    Tariff (Slim.box d.grid.D d.grid.w) (ceiling hi) y₀.G y₀.B ∧
    1 + Roof.stake (Slim.box d.grid.D d.grid.w) ray4 ≤ frac y₀.pad := by
  have hh := Box.room hd
  rw [shape hw] at hh
  simp only [Ticket.ready,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hg⟩,hq⟩,hp⟩ := h
  exact ⟨⟨hh.ok,hh.width,ha,hb,Nat.cast_nonneg _,hg,hq⟩,hp⟩

def initial : Page := ⟨0,0,0,[]⟩

def Ticket.ok (q : Ticket) (d : Seed) (hi : ℕ) (s : List Stop) : Bool :=
  proof s q.G q.B q.pad initial q.pages &&
  decide ((finish d).volume * bill q.pad initial q.pages ≤ 24*d.grid.C.count.toNat*d.lower*scale^3)

lemma verify (h : y₀.ok d hi ts = true) (hs : secured M₀ P d hi ts)
    (hg : Ready d.grid) (hd : (finish d).run = true)
    (ht : y₀.ready d hi = true) (hx : d.grid.D < p7000)
    {W : ℕ} (hw : W ≤ p7000) (hp : Supply M₀ P d.grid.D d.grid.w d.a W d.lower) :
    False := by
  obtain ⟨hc,hu⟩ := Ticket.sound hd hg.shape ht
  simp only [Ticket.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  apply SumOK.finish hc hx hw (proof.sound hs hu h.1) _ hp
  have he := Box.cube hd
  rw [shape hg.shape] at he
  rw [he,full,←mul_div_assoc,div_le_iff₀ (pow_pos scale_pos 3)]
  have h' := h.2
  rw [←hg.board,←card_eq hg.shape,table_count,Int.toNat_natCast] at h'
  exact_mod_cast h'

end Rise
end
end Koala7054.Columns

end RankFrame7059

section RankFinish7059

set_option maxHeartbeats 2080000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Columns
noncomputable section

open Finset Koala7000.TriNodeRank Koala7000.Plucker
open scoped BigOperators
variable {D w q k s b r a τ x M u : ℕ}


namespace Rise
open Range
open Fast
open Koala7000.FloorBeforeFrob (cap4OfPoly5 chamber4_cap4OfPoly5)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000)
open Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open K1 (K)
variable {u₀ δ} {M₀ : P1.ModelAt 35619 u₀ δ} {Γ : Finset K} {P : P1.FamilyAt 178798 M₀ Γ}
  {lo hi h i j z v t n g f : ℕ} {d : Seed} {L : Cap4}

variable {y : Stash M₀ P d lo hi k} {a₀ b₀ : Box} {s₀ : Strip}


variable {G₀ B₀ a₁ b₁ N : ℕ} {R : ℕ → ℕ → Prop}

variable {d₁ d₂ : Seed} {s₁ s₂ : Strip} {r₁ r₂ : ℕ} {A : Finset K} {stage : Suite}


open Koala7054.Layer
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7044.Five (Poly5)
open Koala7049.Lift
open Koala7000.StaticDiff (Cstat)
variable {B : Finset K} {g₀ : Poly4} {r₀ : ℕ}

variable {ts : List Stop} {G₂ : ℕ} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : ℕ}

lemma funded (hd : Safe d lo hi 0) (he : d.lower = d.upper) (hg : Ready d.grid)
    (hm : Interval M₀ lo hi) :
    Supply M₀ P d.grid.D d.grid.w d.a
      (d.grid.S*178798+M₀.overhead.toNat*(d.grid.D+d.grid.w)) d.lower := by
  obtain ⟨v,hv⟩ := interpolate hm.base hm.top d.lower d.upper
  have hx : v = d.lower := by
    obtain ⟨a,b,ha,_,h⟩ := hv.mix
    rw [h,←he,←Nat.add_mul,Nat.mul_div_cancel_left _ ha]
  subst v
  have hl := hd.pl
  have hh := hd.ph
  rw [Seed.offer,hg.cash] at hl hh
  have ht := Price.between hg.shape hv hl hh
  simp only [zero_mul,Nat.cast_zero] at ht
  exact Layer.income hm.low hm.high (Price.single hg.shape hg.step (hg.ordinary d.a) ht)

def fitAll (d : Seed) (lo hi N : ℕ) (ts : List Stop) :=
  Safe.run d lo hi 0 && decide (d.lower = d.upper) &&
  decide (d.grid.S*178798+hi*(d.grid.D+d.grid.w) ≤ p7000) &&
  decide (d.grid.D < p7000) && (finish d).run &&
  ts.all (costOK d N)

theorem collectRank (d : Seed) (lo hi N : ℕ) (ts : List Stop) (y : Ticket)
    (hg : Ready d.grid) (h : doors d lo hi ts)
    (ht : y.ready d hi = true) (hq : y.ok d hi ts = true)
    (h₀ : fitAll d lo hi N ts = true) : Works lo hi N := by
  simp only [fitAll,Bool.and_eq_true,decide_eq_true_eq] at h₀
  obtain ⟨⟨⟨⟨⟨ha,he⟩,hw⟩,hx⟩,hd⟩,hu⟩ := h₀
  constructor
  intro _ _ M Γ P rule hm
  by_contra! hn
  have hs := h.sound (P:=P) rule hm hg.shape hd hu hn
  exact verify hq hs hg hd ht hx
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.top) _).trans hw)
    (funded (Safe.ok _ _ _ _ ha) he hg hm)

end Rise
end
end Koala7054.Columns

end RankFinish7059
