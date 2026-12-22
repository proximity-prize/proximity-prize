import ProximityPrize.SubmissionLower.BookFullFastRule7054
import ProximityPrize.SubmissionLower.BookRectMetricRouteBundle7054

set_option autoImplicit false
set_option Elab.async false

section FullFastLine7054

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

variable {A : ℕ}

def head (D w A s l i : ℕ) := (A:ℤ)+1+D+w-s-l-2*i
def bonus (D w g A s l : ℕ) :=
  let F := head D w A s l
  shelved F (fun i => (i:ℤ)+s) D w - stored F D s g -
    shelved (fun _ => 0) (fun i => (D:ℤ)+w-i-l) D w

lemma bonus_eq (hw : w ≤ D) (hg : g ≤ D) (hs : s ≤ w) (A l : ℕ) :
    Band.amount D w g A s l = bonus D w g A s l := by
  have hf : Deg (head D w A s l) 1 := (Deg.of_const _ 1).sub (Deg.id.scalar 2)
  have hx : Deg (fun i : ℕ => (i:ℤ)+s) 1 := Deg.id.add (Deg.of_const _ 1)
  have hy : Deg (fun i : ℕ => (D:ℤ)+w-i-l) 1 :=
    ((Deg.of_const _ 1).sub Deg.id).sub (Deg.of_const _ 1)
  simp only [Band.amount,tally_eq,bonus]
  rw [←shelved_eq hf hx hw,←stored_eq hf hg,←shelved_eq (Deg.of_const _ 1) hy hw,
    ←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he : Band.start D w A i s l = head D w A s l i := by
    rw [mem_range] at hi
    unfold Band.start Band.cutoff head
    omega
  simp only [Band.line,he]

theorem earn (hw : w ≤ D) (hg : g ≤ D) (hs : s ≤ w)
    (hh : D+s+l ≤ A+1+w) (hA : D ≤ A+1) :
    Band.Earn D w g A (bonus D w g A s l) := by
  rw [←bonus_eq hw hg hs]
  exact Band.earn hs hh hA

end Fast

end
end Koala7054.Columns

end FullFastLine7054

section FullFastFan7054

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

variable {U V R : ℕ → ℤ}

def right (w i : ℕ) := (w:ℤ)-i
def fan (f : ℤ → ℤ → ℤ) (w : ℕ) :=
  integrate (fun i => f i i) (w/2+1) +
  integrate (fun i => f (right w i) i) (w-w/2)

lemma fan_sum {f : ℤ → ℤ → ℤ}
    (he : ∀ i ≤ w, F i = f i (radius w i)) :
    tally F (w+1) = (∑ i ∈ range (w/2+1), f i i) +
      ∑ i ∈ range (w-w/2), f (right w i) i := by
  rw [tally_eq,show w+1=w/2+1+(w-w/2) by omega,sum_range_add,
    ←sum_range_reflect (f:=fun i => F (w/2+1+i)) (w-w/2)]
  refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i hi
    rw [mem_range] at hi
    rw [he i (by omega),show radius w i=i by unfold radius;omega]
  intro i hi
  rw [mem_range] at hi
  rw [show w/2+1+(w-w/2-1-i)=w-i by omega,he _ (by omega),
    show radius w (w-i) = i by unfold radius;omega, Nat.cast_sub (by omega : i ≤ w)]
  rfl

def Form (f : ℤ → ℤ → ℤ) := ∀ {U V : ℕ → ℤ}, Deg U 1 → Deg V 1 →
  Deg (fun i => f (U i) (V i)) 4

lemma fan_eq {f : ℤ → ℤ → ℤ} (hf : Form f) (he : ∀ i ≤ w, F i = f i (radius w i)) :
    tally F (w+1) = fan f w := by
  have hr : Deg (right w) 1 := (Deg.of_const _ 1).sub Deg.id
  rw [fan_sum he,integral (hf Deg.id Deg.id).integrable,integral (hf hr Deg.id).integrable]
  rfl

def cells (D : ℕ) (a r : ℤ) := (r+1)*(D+1-a)
def height (D : ℕ) (a r : ℤ) := cells D a r*(D+a)
def wealth (D : ℕ) (a r : ℤ) := cells D a r*(2*a+r)
def swing (D w : ℕ) (a r : ℤ) :=
  let d : ℤ := D-a
  let z := 4*a+r-2*w
  cells D a r*(4*d*(d+2)+r*(r+2)+3*z*(z+2))

lemma cells_eq (ha : a ≤ w) (hw : w ≤ D) :
    (atoms D w a:ℤ) = cells D a (radius w a) := by
  simp only [atoms,cells,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : a ≤ D+1)]

end Fast

end
end Koala7054.Columns

end FullFastFan7054

section FullFastCard7054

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

variable {U V R : ℕ → ℤ}

lemma Deg.cells (hf : Deg F 1) (hv : Deg V 1) (D : ℕ) :
    Deg (fun i => Fast.cells D (F i) (V i)) 2 :=
  (hv.add (of_const 1 1)).mul ((of_const (D+1:ℤ) 1).sub hf)

lemma swing_form (D w : ℕ) : Form (swing D w) := by
  intro U V hx hv
  have hd := (Deg.of_const (↑D) 1).sub hx
  have hz := ((hx.scalar 4).add hv).sub (Deg.of_const (2*w:ℤ) 1)
  exact (hx.cells hv D).mul ((((hd.scalar 4).mul (hd.add (Deg.of_const 2 1))).add
    (hv.mul (hv.add (Deg.of_const 2 1)))).add ((hz.scalar 3).mul (hz.add (Deg.of_const 2 1))))

def card (D w : ℕ) : Table :=
  ⟨fan (cells D) w,fan (height D) w,fan (wealth D) w,fan (swing D w) w⟩

lemma card_eq (hw : w ≤ D) : table D w = card D w := by
  have h1 : Form (cells D) := fun h g => (h.cells g D).more.more
  have h2 : Form (height D) :=
    fun h g => ((h.cells g D).mul ((Deg.of_const (↑D) 1).add h)).more
  have h3 : Form (wealth D) :=
    fun h g => ((h.cells g D).mul ((h.scalar 2).add g)).more
  simp only [table,card,Table.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · exact fan_eq h1 (fun i hi => cells_eq hi hw)
  · apply fan_eq h2
    intro i hi
    rw [height,cells_eq hi hw]
  · apply fan_eq h3
    intro i hi
    rw [wealth,cells_eq hi hw]
  apply fan_eq (swing_form D w)
  intro i hi
  simp only [swing,spread,cells_eq hi hw]

end Fast

end
end Koala7054.Columns

end FullFastCard7054

section FullFastRank7054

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

variable {U V R : ℕ → ℤ}

def quad (x y k : ℤ) :=
  k * (6*x*(x+1)+3*y*(2*x+1)*(k-1)+y^2*(k-1)*(2*k-1))

def endQ (x : ℤ) := if 0 < x then quad x (-2) ((x+1)/2) else 0

lemma endQ_eq (x : ℤ) : endQ x = quadratic x (-2) ((x+1).toNat/2) := by
  unfold endQ
  split
  next h =>
    change _ = quad x (-2) ↑((x+1).toNat/2)
    congr 1
    omega
  next h =>
    rw [show (x+1).toNat/2 = 0 by omega]
    simp [quadratic]

lemma short_quad (x : ℤ) (n : ℕ) :
    quadratic x (-2) (min n ((x+1).toNat/2)) = endQ x - endQ (x-2*n) := by
  rw [endQ_eq,endQ_eq]
  have hh : min n ((x+1).toNat/2) + (x-2*n+1).toNat/2 = (x+1).toNat/2 := by omega
  by_cases hn : n ≤ (x+1).toNat/2
  · rw [min_eq_left hn] at hh ⊢
    conv_rhs => lhs;rw [←hh]
    unfold quadratic
    push_cast
    ring
  rw [min_eq_right (by omega),show (x-2*n+1).toNat/2=0 by omega]
  simp [quadratic]

lemma Deg.quad (hf : Deg F 1) (hv : Deg V 1) (y : ℤ) :
    Deg (fun i => Fast.quad (F i) y (V i)) 3 := by
  have h₁ := (hf.scalar 6).mul (hf.add (of_const 1 1))
  have h₂ := (((hf.scalar 2).add (of_const 1 1)).scalar (3*y)).mul (hv.sub (of_const 1 1))
  have h₃ := ((hv.sub (of_const 1 1)).scalar (y^2)).mul ((hv.scalar 2).sub (of_const 1 1))
  exact hv.mul ((h₁.add h₂).add h₃)

def trimQ (F : ℕ → ℤ) (n : ℕ) :=
  clip F (fun i => quad (F i) (-2) ((F i+1)/2)) n

lemma trimQ_eq (hf : Deg F 1) (n : ℕ) :
    (∑ i ∈ range n, endQ (F i)) = trimQ F n := by
  apply clipping hf
  intro a
  exact (((hf.stride a 2).quad ((hf.add (Deg.of_const 1 1)).halve a) (-2)).more).integrable

end Fast

end
end Koala7054.Columns

end FullFastRank7054

section FullFastNode7054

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

variable {U V R : ℕ → ℤ}

variable {S : ℕ}

def cellRank (S D w : ℕ) (a b : ℤ) :=
  let x := (S:ℤ)+w-3*a+b
  let y := (S:ℤ)+w-D-2*a+b-1
  let z := (w:ℤ)-a-b
  quad x (-2) (b+1) - (endQ y - endQ (y-2*(b+1))) - quad z 1 (b+1)

def site (S D w : ℕ) (F V : ℕ → ℤ) (n : ℕ) :=
  let x := fun i => (S:ℤ)+w-3*F i+V i
  let y := fun i => (S:ℤ)+w-D-2*F i+V i-1
  let z := fun i => (w:ℤ)-F i-V i
  integrate (fun i => quad (x i) (-2) (V i+1)) n -
    (trimQ y n - trimQ (fun i => y i-2*(V i+1)) n) -
    integrate (fun i => quad (z i) 1 (V i+1)) n

def nodes (D w S : ℕ) :=
  site S D w (fun i => i) (fun i => i) (w/2+1) +
  site S D w (right w) (fun i => i) (w-w/2)

lemma sum_site (hf : Deg F 1) (hv : Deg V 1) (S D w n : ℕ) :
    (∑ i ∈ range n, cellRank S D w (F i) (V i)) = site S D w F V n := by
  have hx := ((Deg.of_const ((S:ℤ)+w) 1).sub (hf.scalar 3)).add hv
  have hy := (((Deg.of_const ((S:ℤ)+w-D) 1).sub (hf.scalar 2)).add hv).sub (Deg.of_const 1 1)
  have hz := ((Deg.of_const (↑w) 1).sub hf).sub hv
  have hb := hv.add (Deg.of_const 1 1)
  unfold site
  dsimp only
  rw [←integral (hx.quad hb (-2)).more.integrable,←integral (hz.quad hb 1).more.integrable,
    ←trimQ_eq hy,←trimQ_eq (hy.sub (hb.scalar 2)),←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
  rfl

lemma nodes_eq (D w S : ℕ) : nodeFee D w S = nodes D w S := by
  have he (i : ℕ) (_hi : i ≤ w) : columnRank S D w i = cellRank S D w i (radius w i) := by
    unfold columnRank cellRank
    dsimp only
    rw [short_quad]
    simp only [quadratic,quad,Nat.cast_add,Nat.cast_one]
  rw [nodeFee,fan_sum he,nodes,←sum_site Deg.id Deg.id,
    ←sum_site (F:=right w) ((Deg.of_const (↑w) 1).sub Deg.id) Deg.id]

end Fast

end
end Koala7054.Columns

end FullFastNode7054

section FullFastSpan7054

set_option maxHeartbeats 1780000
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

structure Span (lo hi h x₀ x₁ v : ℕ) : Prop where
  mix : ∃ a b : ℕ, 0 < a+b ∧ (a+b)*h = a*lo+b*hi ∧
    v = (a*x₀+b*x₁)/(a+b)

lemma interpolate (hl : lo ≤ h) (hu : h ≤ hi) (x₀ x₁ : ℕ) :
    ∃ v, Span lo hi h x₀ x₁ v := by
  by_cases hz : lo=hi
  · exact ⟨_,⟨⟨1,0,by decide,by simp [show lo=h by omega],rfl⟩⟩⟩
  refine ⟨_,⟨⟨hi-h,h-lo,by omega,?_,rfl⟩⟩⟩
  zify [hl,hu]
  ring

lemma Span.small (z : Span lo hi h x₀ x₁ v) (ha : x₀ < n) (hb : x₁ < n) : v < n := by
  obtain ⟨a,b,hp,_,rfl⟩ := z.mix
  rw [Nat.div_lt_iff_lt_mul hp,mul_comm n,add_mul]
  rcases Nat.eq_zero_or_pos a with rfl|hx
  · simp at hp ⊢
    exact Nat.mul_lt_mul_of_pos_left hb hp
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ha hx) (Nat.mul_le_mul_left b hb.le)

lemma Span.offset (z : Span lo hi h x₀ x₁ v)
    (h₀ : (d:ℤ)+e*lo ≤ x₀) (h₁ : (d:ℤ)+e*hi ≤ x₁) : (d:ℤ)+e*h ≤ v := by
  obtain ⟨a,b,hp,he,rfl⟩ := z.mix
  have ht : 0 < (a:ℤ)+b := by exact_mod_cast hp
  have hu : ((a:ℤ)+b)*h = (a:ℤ)*lo+(b:ℤ)*hi := by exact_mod_cast he
  have hy := add_le_add (mul_le_mul_of_nonneg_left h₀ (Int.natCast_nonneg a))
    (mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg b))
  rw [Int.natCast_ediv]
  push_cast
  rw [Int.le_ediv_iff_mul_le ht]
  linear_combination hy + e*hu

lemma Span.div_offset {q₀ : ℕ} (z : Span lo hi h x₀ x₁ v) (hq : 0 < q₀)
    (h₀ : d + e * lo ≤ (q₀ : ℤ) * x₀) (h₁ : d + e * hi ≤ (q₀ : ℤ) * x₁) :
    d + e * h < (q₀ : ℤ) * (v + 1) := by
  obtain ⟨a,b,hp,he,rfl⟩ := z.mix
  have ht : 0 < (a:ℤ)+b := by exact_mod_cast hp
  have hu : ((a:ℤ)+b)*h = (a:ℤ)*lo+(b:ℤ)*hi := by exact_mod_cast he
  have hy := add_le_add (mul_le_mul_of_nonneg_left h₀ (Int.natCast_nonneg a))
    (mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg b))
  have hlt : (a:ℤ)*x₀+b*x₁ < ((a:ℤ)+b)*((↑((a*x₀+b*x₁)/(a+b)):ℤ)+1) := by
    have h' : a*x₀+b*x₁ < ((a*x₀+b*x₁)/(a+b) + 1) * (a+b) :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have h'' : a*x₀+b*x₁ < (a+b) * ((a*x₀+b*x₁)/(a+b) + 1) := by
      rwa [mul_comm _ (a+b)] at h'
    exact_mod_cast h''
  have hq' : (0:ℤ) < q₀ := by exact_mod_cast hq
  have hL : ((a:ℤ)+b)*(d+e*h) = (a:ℤ)*(d+e*lo)+(b:ℤ)*(d+e*hi) := by linear_combination e*hu
  have hR : (a:ℤ)*((q₀:ℤ)*x₀)+(b:ℤ)*((q₀:ℤ)*x₁) = (q₀:ℤ)*((a:ℤ)*x₀+b*x₁) := by ring
  have hltq : (q₀:ℤ)*((a:ℤ)*x₀+b*x₁) < ((a:ℤ)+b)*((q₀:ℤ)*((↑((a*x₀+b*x₁)/(a+b)):ℤ)+1)) := by
    calc (q₀:ℤ)*((a:ℤ)*x₀+b*x₁)
        < (q₀:ℤ)*(((a:ℤ)+b)*((↑((a*x₀+b*x₁)/(a+b)):ℤ)+1)) := mul_lt_mul_of_pos_left hlt hq'
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left (by linarith only [hL,hR,hy,hltq]) ht.le

lemma Span.positive {a b c : ℤ} (z : Span lo hi h x₀ x₁ v) (hc : 0 ≤ c)
    (h₀ : 0 < a+b*lo-c*x₀) (h₁ : 0 < a+b*hi-c*x₁) :
    0 < a+b*h-c*v := by
  obtain ⟨l,r,hp,he,rfl⟩ := z.mix
  have ht : 0 < (l:ℤ)+r := by exact_mod_cast hp
  have hu : ((l:ℤ)+r)*h = (l:ℤ)*lo+(r:ℤ)*hi := by exact_mod_cast he
  have hL : (l:ℤ) ≤ l*(a+b*lo-c*x₀) := le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  have hR : (r:ℤ) ≤ r*(a+b*hi-c*x₁) := le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  have hD : (↑((l*x₀+r*x₁)/(l+r)):ℤ)*(l+r:ℤ) ≤ (l:ℤ)*x₀+r*(x₁:ℤ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le hp).mp (le_rfl : (l*x₀+r*x₁)/(l+r) ≤ _)
  apply pos_of_mul_pos_left _ ht.le
  have hz := ht.trans_le (add_le_add hL hR)
  linear_combination hz + c*hD - b*hu

end Fast

end
end Koala7054.Columns

end FullFastSpan7054

section FullFastConvex7054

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

def tax (k h : ℕ) := 47777+k*h
def raw (k e q₀ t r h : ℕ) :=
  q₀*(tax k h*r) + 3*h*t + (q₀*tax k h - 3*h*e)*(t/e)
def order (k e q₀ t r h : ℕ) := tax k h*r + spend (tax k h) (3*h) e q₀ t
def orderCeil (k e q₀ t r h : ℕ) := (raw k e q₀ t r h + q₀ - 1) / q₀

lemma order_eq {k e q₀ t r h : ℕ} (hq : 0 < q₀) :
    order k e q₀ t r h = raw k e q₀ t r h / q₀ := by
  unfold order spend raw
  rw [add_assoc,Nat.mul_add_div hq]

lemma raw_le_iff {h k c q₀ t r : ℕ} {V : ℤ} :
    (raw k c q₀ t r h : ℤ) ≤ V ↔
      (47777*(q₀*r:ℕ):ℤ)+((q₀*k*r+3*t:ℕ):ℤ)*h ≤ V ∧
      (47777*(q₀*(r+(t/c:ℕ)):ℕ):ℤ) + ((q₀*k*r+3*t:ℤ)+((q₀*k:ℤ)-3*c)*(t/c:ℕ))*h ≤ V := by
  have h₁ : (47777*(q₀*r:ℕ):ℤ)+((q₀*k*r+3*t:ℕ):ℤ)*h = (q₀:ℤ)*(tax k h*r)+3*h*t := by
    unfold tax;push_cast;ring
  have h₂ : (47777*(q₀*(r+(t/c:ℕ)):ℕ):ℤ) + ((q₀*k*r+3*t:ℤ)+((q₀*k:ℤ)-3*c)*(t/c:ℕ))*h =
      (q₀:ℤ)*(tax k h*r) + 3*h*t + ((q₀:ℤ)*tax k h-3*h*c)*(t/c:ℕ) := by
    unfold tax;push_cast;ring
  rw [h₁,h₂]
  unfold raw
  by_cases ht : 3*h*c ≤ q₀*tax k h
  · have h₃ : 0 ≤ ((q₀:ℤ)*tax k h-3*h*c)*(t/c:ℕ) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ht)) (by positivity)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_ofNat]
    exact ⟨fun hh => ⟨(le_add_of_nonneg_right h₃).trans hh,hh⟩,And.right⟩
  rw [Nat.sub_eq_zero_of_le (by omega)]
  have h₃ : ((q₀:ℤ)*tax k h-3*h*c)*(t/c:ℕ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge ht))) (by positivity)
  simp only [zero_mul,add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨fun hh => ⟨hh,(add_le_of_nonpos_right h₃).trans hh⟩,And.left⟩

lemma raw_lt_iff {h k c q₀ t r : ℕ} {V : ℤ} :
    (raw k c q₀ t r h : ℤ) < V ↔
      (47777*(q₀*r:ℕ):ℤ)+((q₀*k*r+3*t:ℕ):ℤ)*h < V ∧
      (47777*(q₀*(r+(t/c:ℕ)):ℕ):ℤ) + ((q₀*k*r+3*t:ℤ)+((q₀*k:ℤ)-3*c)*(t/c:ℕ))*h < V := by
  have h₁ : (47777*(q₀*r:ℕ):ℤ)+((q₀*k*r+3*t:ℕ):ℤ)*h = (q₀:ℤ)*(tax k h*r)+3*h*t := by
    unfold tax;push_cast;ring
  have h₂ : (47777*(q₀*(r+(t/c:ℕ)):ℕ):ℤ) + ((q₀*k*r+3*t:ℤ)+((q₀*k:ℤ)-3*c)*(t/c:ℕ))*h =
      (q₀:ℤ)*(tax k h*r) + 3*h*t + ((q₀:ℤ)*tax k h-3*h*c)*(t/c:ℕ) := by
    unfold tax;push_cast;ring
  rw [h₁,h₂]
  unfold raw
  by_cases ht : 3*h*c ≤ q₀*tax k h
  · have h₃ : 0 ≤ ((q₀:ℤ)*tax k h-3*h*c)*(t/c:ℕ) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ht)) (by positivity)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_ofNat]
    exact ⟨fun hh => ⟨(le_add_of_nonneg_right h₃).trans_lt hh,hh⟩,And.right⟩
  rw [Nat.sub_eq_zero_of_le (by omega)]
  have h₃ : ((q₀:ℤ)*tax k h-3*h*c)*(t/c:ℕ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge ht))) (by positivity)
  simp only [zero_mul,add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨fun hh => ⟨hh,(add_le_of_nonpos_right h₃).trans_lt hh⟩,And.left⟩

lemma orderCeil_le_iff {k c q₀ t r h v : ℕ} (hq : 0 < q₀) :
    orderCeil k c q₀ t r h ≤ v ↔ (raw k c q₀ t r h : ℤ) ≤ (q₀ : ℤ) * v := by
  unfold orderCeil
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq]
  have : raw k c q₀ t r h + q₀ - 1 < (v + 1) * q₀ ↔ raw k c q₀ t r h ≤ q₀ * v := by
    have : (v + 1) * q₀ = q₀ * v + q₀ := by ring
    omega
  rw [this]
  exact_mod_cast Iff.rfl

lemma Span.order_le {q₀ : ℕ} (z : Span lo hi h x₀ x₁ v) (hq : 0 < q₀)
    (hl : orderCeil k c q₀ t r lo ≤ x₀) (hu : orderCeil k c q₀ t r hi ≤ x₁) :
    order k c q₀ t r h ≤ v := by
  rw [orderCeil_le_iff hq,raw_le_iff] at hl hu
  rw [order_eq hq,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,mul_comm]
  have hlt : (raw k c q₀ t r h : ℤ) < (q₀ : ℤ) * (v + 1) :=
    raw_lt_iff.mpr ⟨z.div_offset hq hl.1 hu.1,z.div_offset hq hl.2 hu.2⟩
  exact_mod_cast hlt

end Fast

end
end Koala7054.Columns

end FullFastConvex7054

section FullFastCash7054

set_option maxHeartbeats 1860000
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

structure Price where
  fixed : ℤ
  step : ℤ
  units : ℤ

def Price.value (p : Price) (h v : ℕ) := p.fixed+p.step*h-p.units*v

def buy (D w S A B : ℕ) (ρ σ : ℤ) : Price :=
  let C := card D w
  let z := 3*((A:ℤ)+1)*(B+1)
  ⟨z*net C (nodes D w S) 262144 S 178846 0 b7000,
    ((B:ℤ)+1)*ρ + ((A:ℤ)+1)*σ - z*12*C.degree,z*24*C.count⟩

lemma buy_eq :
    (buy D w S A B ρ σ).value h v =
      Band.ticket (card D w) (nodes D w S) 262144 S 178846 v (b7000+h) h A B ρ σ := by
  simp only [Price.value,buy,Band.ticket,net]
  push_cast
  ring

lemma Price.budget (hw : w ≤ D) (hs : 2*w ≤ S)
    (ha : Band.Earn D w g A ρ) (hb : Band.Earn D w f B σ)
    (hp : 0 < (buy D w S A B ρ σ).value h v) :
    Contact.Budget h S 178846 (b7000+h) D w w (w/2) g f A B v := by
  rw [buy_eq,←nodes_eq,←card_eq hw] at hp
  exact Band.budget hw hs ha hb hp

lemma Price.single (hw : w ≤ D) (hs : 2*w ≤ S)
    (ha : Band.Earn D w 0 A ρ) (hp : 0 < (buy D w S A 0 ρ 0).value h v) :
    Contact.singleBudget h S (b7000+h) D w A v := by
  rw [buy_eq,←nodes_eq,←card_eq hw] at hp
  unfold Contact.singleBudget
  rw [ProximityPrize.Benchmark.IRSProfile.card_index]
  unfold Band.ticket net at hp
  rw [table_count,table_degree hw,table_income,table_rank hw hs] at hp
  have hu := mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg h)
  push_cast at hp ⊢
  linarith only [hp,hu]

lemma buy_nn (hw : w ≤ D) : 0 ≤ (buy D w S A B ρ σ).units := by
  simp only [buy,←card_eq hw,table_count]
  positivity

lemma Price.between (hw : w ≤ D) (z : Span lo hi h x₀ x₁ v)
    (hl : 0 < (buy D w S A B ρ σ).value lo x₀)
    (hh : 0 < (buy D w S A B ρ σ).value hi x₁) :
    0 < (buy D w S A B ρ σ).value h v :=
  z.positive (buy_nn hw) hl hh

end Fast

end
end Koala7054.Columns

end FullFastCash7054

section FullFastMarket7054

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

structure Grid where
  D : ℕ
  w : ℕ
  S : ℕ
  C : Table
  F : ℤ

structure Ready (d : Grid) : Prop where
  shape : d.w ≤ d.D
  step : 2*d.w ≤ d.S
  board : card d.D d.w = d.C
  rank : nodes d.D d.w d.S = d.F

def Ready.run (d : Grid) : Bool :=
  decide (d.w ≤ d.D) && decide (2*d.w ≤ d.S) && decide (card d.D d.w = d.C) &&
    decide (nodes d.D d.w d.S = d.F)

lemma Ready.ok (d : Grid) (h : Ready.run d = true) : Ready d := by
  simp only [Ready.run,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def Grid.price (d : Grid) (A B : ℕ) (ρ σ : ℤ) : Price :=
  let z := 3*((A:ℤ)+1)*(B+1)
  ⟨z*net d.C d.F 262144 d.S 178846 0 b7000,
    ((B:ℤ)+1)*ρ + ((A:ℤ)+1)*σ - z*12*d.C.degree,z*24*d.C.count⟩

def Grid.plain (d : Grid) (A : ℕ) := 36*((A:ℤ)+1)*d.C.degree-3*d.C.loss

variable {π : Grid}

lemma Ready.ordinary (hd : Ready π) (A : ℕ) :
    Band.Earn π.D π.w 0 A (π.plain A) := by
  rw [Grid.plain,←hd.board,←card_eq hd.shape]
  exact Band.ordinary hd.shape

lemma Ready.cash (hd : Ready π) : π.price A B ρ σ = buy π.D π.w π.S A B ρ σ := by
  simp only [Grid.price,buy,hd.board,hd.rank]

def checked (D w g A s l : ℕ) (ρ : ℤ) : Bool :=
  decide (w ≤ D) && decide (g ≤ D) && decide (s ≤ w) &&
  decide (D+s+l ≤ A+1+w) && decide (D ≤ A+1) && decide (bonus D w g A s l = ρ)

lemma approve (D w g A s l : ℕ) (ρ : ℤ) (h : checked D w g A s l ρ = true) :
    Band.Earn D w g A ρ := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw,hg⟩,hs⟩,he⟩,ha⟩,rfl⟩ := h
  exact earn hw hg hs he ha

end Fast

end
end Koala7054.Columns

end FullFastMarket7054

section FullFastSeed7054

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

structure Interval (M₀ : P1.ModelAt 35523 u₀ δ) (lo hi : ℕ) : Prop where
  low : 216 ≤ M₀.overhead
  high : M₀.overhead ≤ 3809
  base : lo ≤ M₀.overhead.toNat
  top : M₀.overhead.toNat ≤ hi

lemma Interval.rangeOK (h : Interval M₀ lo hi) : Rect.RangeOK M₀ :=
  ⟨h.low,h.high.trans (by decide)⟩

structure Seed where
  grid : Grid
  a : ℕ
  lower : ℕ
  upper : ℕ

def Seed.depth (d : Seed) (k h : ℕ) :=
  d.grid.S*178846+(k+1)*h*(d.grid.D+d.grid.w)

def Seed.offer (d : Seed) (k : ℕ) :=
  d.grid.price d.a (k*d.a) (d.grid.plain d.a) ((k:ℤ)*d.grid.plain d.a)


structure Safe (d : Seed) (lo hi k : ℕ) : Prop where
  vl : d.lower < p7000
  vh : d.upper < p7000
  bl : d.lower < d.grid.S*178846
  bh : d.upper < d.grid.S*178846
  xl : d.depth k lo ≤ d.lower+p7000
  xh : d.depth k hi ≤ d.upper+p7000
  pl : 0 < (d.offer k).value lo d.lower
  ph : 0 < (d.offer k).value hi d.upper

def Safe.run (d : Seed) (lo hi k : ℕ) : Bool :=
  (((decide (d.lower < p7000) &&
    decide (d.upper < p7000)) &&
    (decide (d.lower < d.grid.S*178846) &&
    decide (d.upper < d.grid.S*178846))) &&
    ((decide (d.depth k lo ≤ d.lower+p7000) &&
    decide (d.depth k hi ≤ d.upper+p7000)) &&
    (decide (0 < (d.offer k).value lo d.lower) &&
    decide (0 < (d.offer k).value hi d.upper))))

lemma Safe.ok (d : Seed) (lo hi k : ℕ) (h : Safe.run d lo hi k = true) : Safe d lo hi k := by
  simp only [Safe.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨vl,vh⟩,⟨bl,bh⟩⟩,⟨⟨xl,xh⟩,⟨pl,ph⟩⟩⟩ := h
  exact ⟨vl,vh,bl,bh,xl,xh,pl,ph⟩

variable {d : Seed}

structure Stash (M₀ : P1.ModelAt 35523 u₀ δ) {Γ : Finset K}
    (P : P1.FamilyAt 178846 M₀ Γ) (d : Seed) (lo hi k : ℕ) where
  v : ℕ
  tiny : v < p7000
  span : Span lo hi M₀.overhead.toNat d.lower d.upper v
  split : Split M₀ P d.grid.D d.grid.w d.a (k*d.a) (tax k M₀.overhead.toNat) v

lemma Safe.width (hd : Safe d lo hi k) (hz : Span lo hi h d.lower d.upper v) :
    d.depth k h - v ≤ p7000 := by
  have key (i j : ℕ) : d.depth k i ≤ j+p7000 ↔
      (↑d.grid.S:ℤ)*178846-p7000+((k+1:ℤ)*(d.grid.D+d.grid.w:ℤ))*i ≤ j := by
    unfold Seed.depth
    zify
    constructor <;> intro le <;> linarith
  exact Nat.sub_le_iff_le_add'.mpr ((key h v).mpr
    (hz.offset ((key lo _).mp hd.xl) ((key hi _).mp hd.xh)))

end Fast

end
end Koala7054.Columns

end FullFastSeed7054
