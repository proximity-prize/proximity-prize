import ProximityPrize.SubmissionLower.Arc021
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
/-! Control the error term from truncating the last jet. -/
namespace Aster71.Trim
open Finset
open scoped Classical

variable {N a b c d i j k m n p r s t v w x y z : ℕ}

def series (p N : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ i ∈ range N, f (x-p*i)

theorem series_zero {f : ℕ → ℕ} (h : f 0 = 0) (p N : ℕ) :
    series p N f 0 = 0 := by
  simp [series,h]

theorem series_est {f : ℕ → ℕ} (hz : f 0 = 0)
    (hb : ∀ x, c*f x ≤ (x+s)^n)
    (hd : ∀ t, t^(n+1) + ((n+1)*p)*t^n ≤ (t+p)^(n+1)) (N x : ℕ) :
    (((n+1)*p)*c)*series p N f x ≤ (x+s+p)^(n+1) := by
  induction N generalizing x with
  | zero => simp [series]
  | succ N ih =>
    have hh : series p (N+1) f x = series p N f (x-p) + f x := by
      unfold series
      rw [sum_range_succ']
      simp only [Nat.mul_succ,Nat.mul_zero,Nat.sub_zero]
      refine congrArg (· + f x) (sum_congr rfl fun i _ => ?_)
      rw [Nat.add_comm (p*i),Nat.sub_sub]
    have he : (((n+1)*p)*c)*series p N f (x-p) ≤ (x+s)^(n+1) := by
      by_cases h : p ≤ x
      · simpa only [show x-p+s+p=x+s by omega] using ih (x-p)
      · rw [Nat.sub_eq_zero_of_le (by omega : x ≤ p),series_zero hz,mul_zero]
        exact Nat.zero_le _
    rw [hh,Nat.mul_add,Nat.mul_assoc _ c (f x)]
    exact (Nat.add_le_add he (Nat.mul_le_mul_left _ (hb x))).trans (hd (x+s))

def correction (R k x : ℕ) : ℕ :=
  ∑ e ∈ range (k+1), ∑ r ∈ range (R+1), ∑ y ∈ range (R+1),
    ∑ z ∈ range (R+1),
      let u := R-(3*r+2*y+2*z)
      let h := x-(2*e+4*r+3*y+z)
      if 3*r+2*y+2*z ≤ R then h+(if 0 < u then h-2*u else 0) else 0

theorem series_four (n k x : ℕ) :
    2880*series 2 k (series 4 n (series 3 n (series 1 n id))) x ≤ (x+10)^5 := by
  have h₁ (x : ℕ) : 2 * series 1 n id x ≤ (x+1)^2 := by
    simpa using series_est (p:=1) (n:=1) (s:=0) (c:=1) (f:=id) rfl
      (fun _ => by simp) (fun t => by ring_nf; omega) n x
  have h₂ (x : ℕ) : 18 * series 3 n (series 1 n id) x ≤ (x+4)^3 := by
    simpa only [Nat.add_assoc] using series_est (p:=3) (series_zero rfl 1 n) h₁
      (fun t => by ring_nf; omega) n x
  have h₃ (x : ℕ) : 288 * series 4 n (series 3 n (series 1 n id)) x ≤ (x+8)^4 := by
    simpa only [Nat.add_assoc] using series_est (p:=4) (series_zero (series_zero rfl 1 n) 3 n) h₂
      (fun t => by ring_nf; omega) n x
  simpa only [Nat.add_assoc] using series_est (p:=2)
    (series_zero (series_zero (series_zero rfl 1 n) 3 n) 4 n) h₃
    (fun t => by ring_nf; omega) k x

def error (x : ℕ) := (x+10)^5/1440

theorem correction_le (R k x : ℕ) : correction R k x ≤ error x := by
  have h : correction R k x ≤
      2 * series 2 (k+1) (series 4 (R+1) (series 3 (R+1) (series 1 (R+1) id))) x := by
    simp only [series,correction,mul_sum,id_eq,one_mul]
    refine sum_le_sum fun e _ => sum_le_sum fun r _ =>
      sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    split_ifs <;> omega
  rw [error,Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
  have := series_four (R+1) (k+1) x
  omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
/-! Exact extra rank for one row of the restricted box. -/
namespace Aster71.Trim
open Finset Tickets Biv
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def cut (b c s e : ℕ) := Tickets.limit b c s e
def raw (b c s : ℕ) := min (3*s) (min (s+b+c) ((6*s+3*b)/4))

def first (v u m a n j : ℕ) :=
  if v < j ∧ j ≤ u then m+1-j-(j+2)/3 - (m+n-j-a) else 0

def extra (v e w : ℕ) : ℕ :=
  ∑ i ∈ range (w+1), ∑ j ∈ range (w+1),
    if j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i then 1 else 0

theorem card_interval {N A B : ℕ} (hb : B ≤ N) :
    (∑ i ∈ range N, if A ≤ i ∧ i < B then 1 else 0) = B-A := by
  rw [←sum_filter]
  have h : (range N).filter (fun i => A ≤ i ∧ i < B) = Ico A B := by
    ext i
    rw [mem_filter,mem_range,mem_Ico]
    omega
  rw [h]
  simp

theorem each_unit (hu : u ≤ w) (hv : v ≤ u) (e i m : ℕ) :
    m - (i+min (min (3*i) (2*i+e)) v) =
    m - (i+min (3*i) u) +
      (∑ j ∈ range (w+1), if v < j ∧ j ≤ u ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) +
      (∑ j ∈ range (w+1), if j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) := by
  have h₁ := card_interval (N:=w+1) (A:=v+1)
    (B:=min u (min (3*i) (m-i))+1) (by omega)
  have h₂ := card_interval (N:=w+1) (A:=2*i+e+1)
    (B:=min v (min (3*i) (m-i))+1) (by omega)
  have t₁ (j : ℕ) : (v < j ∧ j ≤ u ∧ j ≤ 3*i ∧ j+i ≤ m) ↔
      v+1 ≤ j ∧ j < min u (min (3*i) (m-i))+1 := by omega
  have t₂ (j : ℕ) : (j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i ∧ j+i ≤ m) ↔
      2*i+e+1 ≤ j ∧ j < min v (min (3*i) (m-i))+1 := by omega
  simp only [t₁,t₂,h₁,h₂]
  omega

theorem first_sum (hn : n ≤ w) (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hu : u ≤ w) (v j : ℕ) :
    (∑ i ∈ range (a+1-n), if v < j ∧ j ≤ u ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) =
    first v u m a n j := by
  by_cases h : v < j ∧ j ≤ u
  · have hu' := card_interval (N:=a+1-n) (A:=(j+2)/3) (B:=min (a+1-n) (m+1-j))
      (by omega)
    have hi : (∑ i ∈ range (a+1-n), if v < j ∧ j ≤ u ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) =
        min (a+1-n) (m+1-j) - (j+2)/3 := by
      rw [←hu']
      refine sum_congr rfl fun i ih => ?_
      rw [mem_range] at ih
      split_ifs <;> omega
    rw [hi, first, ite_eq_left h]
    omega
  · rw [first, ite_eq_right h]
    refine sum_eq_zero fun i _ => ?_
    split <;> omega

theorem last_sum (hn : n ≤ w) (ha : 2*w ≤ a) (hm : 3*v ≤ 2*m+e)
    (hv : v ≤ w) :
    (∑ i ∈ range (a+1-n), ∑ j ∈ range (w+1),
      if j ≤ v ∧ 2*i+e < j ∧ j ≤ 3*i ∧ j+i ≤ m then 1 else 0) = extra v e w := by
  unfold extra
  have hx : range (w+1) ⊆ range (a+1-n) := range_mono (by omega)
  rw [←sum_subset hx]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  · intro i _ hi
    rw [mem_range] at hi
    refine sum_eq_zero fun j _ => ?_
    split <;> omega

theorem row (hW : b+2*c+3*d+s=w) (ha : 2*w ≤ a)
    (hm : 4*w ≤ 3*m) (ht : 3*w ≤ 2*m+k) (hk : d ≤ k) :
    (∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w k m i b c d) =
    (∑ i ∈ range (a+1-(b+c+d)), Tickets.fee w w m i b c d) +
    (∑ j ∈ range (w+1), first (cut b c s (k-d)) (raw b c s) m a (b+c+d) j) +
    extra (cut b c s (k-d)) (k-d) w := by
  have hu : raw b c s ≤ w := by unfold raw; omega
  have hv : cut b c s (k-d) ≤ raw b c s := by unfold cut raw Tickets.limit; omega
  have hw : 3*cut b c s (k-d) ≤ 2*m+(k-d) := by unfold cut Tickets.limit; omega
  have hn : b+c+d ≤ w := by omega
  have h (i : ℕ) : Tickets.fee w k m i b c d =
      Tickets.fee w w m i b c d +
      (∑ j ∈ range (w+1), if cut b c s (k-d)<j ∧ j≤raw b c s ∧ j≤3*i ∧ j+i≤m then 1 else 0) +
      (∑ j ∈ range (w+1), if j≤cut b c s (k-d) ∧ 2*i+(k-d)<j ∧ j≤3*i ∧ j+i≤m then 1 else 0) := by
    rw [Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*d≤w by omega)]
    unfold Tickets.saved Tickets.gain
    simp only [Koala73.Pivot7101.gap,show w-(b+2*c+3*d)=s by omega]
    exact each_unit hu hv (k-d) i m
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,last_sum hn ha hw (hv.trans hu)]
  congr 1
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => first_sum hn ha hm hu _ _

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
/-! Parameterize the losses imposed by the upper bound on the last exponent. -/
namespace Aster71.Trim
open Finset Tickets Biv
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

def cells (R : ℕ) := face R 0 3 2 2 1

theorem cells_mem {R : ℕ} : (r,y,z,u) ∈ cells R ↔ 3*r+2*y+2*z+u=R := by
  rw [cells,mem_face (by decide) (by decide) (by decide) (by decide)]
  simp [high]

def hit (W e : ℕ) := (cube W).filter fun x => x.1+2*x.2.1+x.2.2.1=W ∧
  cut x.1 x.2.1 x.2.2.1 e < x.2.2.2 ∧ x.2.2.2 ≤ raw x.1 x.2.1 x.2.2.1

theorem hit_mem : (b,c,s,j) ∈ hit w e ↔
    b+2*c+s=w ∧ cut b c s e < j ∧ j ≤ raw b c s := by
  simp only [hit,mem_filter,cube,mem_product,mem_range]
  unfold raw
  omega

def pos (R : ℕ) := (cells R).filter fun x => 0<x.2.2.2
def front (W e : ℕ) := (hit W e).filter fun x => x.2.2.2≤x.2.2.1+x.1
def back (W e : ℕ) := (hit W e).filter fun x => x.2.2.2>x.2.2.1+x.1

def left (e : ℕ) : Cell → Cell
 | (r,y,z,u) =>
    let n := e+1+r
    (2*n+y+u,z,n+y,3*n+2*y)
def peel (e : ℕ) : Cell → Cell
 | (b,c,s,j) => (j-2*s-1-e,3*s-j,c,b+s-j)
def right (e : ℕ) : Cell → Cell
 | (r,y,z,u) =>
    let n := e+1+r
    (2*(n-u)+y,min n u+z,n+u+y,3*n+2*y+(u-n))
def strip (e : ℕ) : Cell → Cell
 | (b,c,s,j) =>
    let q := j-s-b
    let n := max q (3*j-4*s-2*b)
    (n-1-e,b-2*(n-q),c-q,max q (2*s-j))

theorem front_iff : (b,c,s,j) ∈ front w e ↔ b+2*c+s=w ∧
    j≤s+b ∧ 2*s+e<j ∧ j≤3*s := by
  rw [front,mem_filter,hit_mem]
  unfold raw cut Tickets.limit
  dsimp only
  omega

theorem back_iff : (b,c,s,j) ∈ back w e ↔ b+2*c+s=w ∧ s+b<j ∧
    j≤s+b+c ∧ 4*j≤6*s+3*b ∧ (s+b+e<j ∨ 4*s+2*b+e<3*j) := by
  rw [back,mem_filter,hit_mem]
  unfold raw cut Tickets.limit
  dsimp only
  omega

theorem valid_left (hx : (r,y,z,u) ∈ cells w) (e : ℕ) :
    left e (r,y,z,u) ∈ front (3*e+w+3) e := by
  rw [cells_mem] at hx
  simp only [left,front_iff]
  omega

theorem valid_peel (hx : (b,c,s,j) ∈ front (3*e+w+3) e) :
    peel e (b,c,s,j) ∈ cells w ∧ left e (peel e (b,c,s,j))=(b,c,s,j) := by
  rw [front_iff] at hx
  simp only [left,peel,cells_mem,Prod.mk.injEq,true_and]
  omega

theorem right_hi (hu : e+1+r ≤ u) :
    right e (r,y,z,u)=(y,e+1+r+z,e+1+r+u+y,2*(e+1+r)+2*y+u) := by
  simp only [right,Prod.mk.injEq,true_and]; omega

theorem right_lo (hu : u ≤ e+1+r) :
    right e (r,y,z,u)=(2*(e+1+r-u)+y,u+z,e+1+r+u+y,3*(e+1+r)+2*y) := by
  simp only [right,Prod.mk.injEq,true_and]; omega

theorem valid_right (hx : (r,y,z,u) ∈ pos w) (e : ℕ) :
    right e (r,y,z,u) ∈ back (3*e+w+3) e := by
  simp only [pos,mem_filter,cells_mem] at hx
  rcases le_total (e+1+r) u with h|h
  · rw [right_hi h,back_iff]; omega
  · rw [right_lo h,back_iff]; omega

theorem valid_strip (hx : (b,c,s,j) ∈ back (3*e+w+3) e) :
    strip e (b,c,s,j) ∈ pos w ∧ right e (strip e (b,c,s,j))=(b,c,s,j) := by
  rw [back_iff] at hx
  by_cases ht : 2*j ≤ 3*s+b
  · have hr : strip e (b,c,s,j)=(j-s-b-1-e,b,c-(j-s-b),2*s-j) := by
      simp only [strip,Prod.mk.injEq,true_and]
      rw [max_eq_left (show 3*j-4*s-2*b≤j-s-b by omega)]
      omega
    rw [hr,right_hi (by omega)]
    simp only [pos,mem_filter,cells_mem,Prod.mk.injEq,true_and]
    omega
  · have hr : strip e (b,c,s,j)=(3*j-4*s-2*b-1-e,6*s+3*b-4*j,c-(j-s-b),j-s-b) := by
      simp only [strip,Prod.mk.injEq,true_and]
      rw [max_eq_right (show j-s-b≤3*j-4*s-2*b by omega)]
      omega
    rw [hr,right_lo (by omega)]
    simp only [pos,mem_filter,cells_mem,Prod.mk.injEq]
    omega

theorem retract (e r y z u : ℕ) : strip e (right e (r,y,z,u))=(r,y,z,u) := by
  rcases le_total (e+1+r) u with h|h
  · rw [right_hi h]
    simp only [strip,Prod.mk.injEq]
    omega
  · rw [right_lo h]
    simp only [strip,Prod.mk.injEq]
    omega

theorem split_hit (w e : ℕ) (f : Cell → ℤ) :
    ∑ x ∈ hit (3*e+w+3) e, f x =
      (∑ x ∈ cells w, f (left e x)) + ∑ x ∈ pos w, f (right e x) := by
  let A := hit (3*e+w+3) e
  have he : (∑ x ∈ front (3*e+w+3) e, f x) + ∑ x ∈ back (3*e+w+3) e, f x =
      ∑ x ∈ A, f x := by
    simpa only [front,back,not_le] using
      sum_filter_add_sum_filter_not A (fun x => x.2.2.2≤x.2.2.1+x.1) f
  rw [←he]
  apply congrArg₂ (· + ·)
  · symm
    refine sum_nbij' (left e) (peel e) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i,j,h,l⟩ hi
      exact valid_left hi _
    · rintro ⟨i,j,h,l⟩ hi
      exact (valid_peel hi).1
    · rintro ⟨i,j,h,l⟩ _
      simp only [left,peel,Prod.mk.injEq,true_and]
      omega
    · rintro ⟨i,j,h,l⟩ hi
      exact (valid_peel hi).2
  · symm
    refine sum_nbij' (right e) (strip e) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨i,j,h,l⟩ hi
      exact valid_right hi _
    · rintro ⟨i,j,h,l⟩ hi
      exact (valid_strip hi).1
    · rintro ⟨i,j,h,l⟩ _
      exact retract e i j h l
    · rintro ⟨i,j,h,l⟩ hi
      exact (valid_strip hi).2

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-! Split the contribution from the second cutoff into two prisms. -/
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {b c d e i j k m n r s t u w x y z : ℕ}

abbrev Line := ℕ × ℕ × ℕ
abbrev Tick := Line × ℕ × ℕ
abbrev Dot := Cell × ℕ

def lines (w : ℕ) : Finset Line :=
  let a := range (w+1)
  (a ×ˢ a ×ˢ a).filter fun x => x.1+2*x.2.1+x.2.2=w

theorem lines_mem : (b,c,s) ∈ lines w ↔ b+2*c+s=w := by
  simp only [lines,mem_filter,mem_product,mem_range]; omega

def ticks (w e : ℕ) : Finset Tick :=
  let a := range (w+1)
  (lines w ×ˢ a ×ˢ a).filter fun t =>
    t.2.2 ≤ cut t.1.1 t.1.2.1 t.1.2.2 e ∧ 2*t.2.1+e < t.2.2 ∧ t.2.2 ≤ 3*t.2.1

theorem ticks_mem : ((b,c,s),i,j) ∈ ticks w e ↔
    b+2*c+s=w ∧ j ≤ cut b c s e ∧ 2*i+e<j ∧ j≤3*i := by
  rw [ticks,mem_filter,mem_product,mem_product,mem_range,mem_range,lines_mem]
  simp only [cut,Tickets.limit]
  omega

def W (e w : ℕ) := 3*e+w+3
def J (e r y : ℕ) := 3*e+3+3*r+2*y
def I (e r y : ℕ) := e+1+r+y
def base (e r y : ℕ) := e+(4+3*r)/2+y
def size (e r y : ℕ) := 2*e+(3+3*r)/2+y+1

theorem tick_shape :
    ((b,c,s),I e r y,J e r y) ∈ ticks (W e w) e ↔
    b+2*c+s=W e w ∧ 3*r+2*y+c ≤ w ∧ 3*r+2*y+2*c ≤ w+e ∧
      base e r y ≤ s ∧ base e r y+3*r+2*y+2*c ≤ s+w := by
  rw [ticks_mem]
  unfold I J W base cut Tickets.limit
  omega

theorem tick_sum (w e : ℕ) :
    (∑ x ∈ lines w, extra (cut x.1 x.2.1 x.2.2 e) e w) = (ticks w e).card := by
  have h : (ticks w e).card = ∑ _ ∈ ticks w e,(1:ℕ) := by simp
  rw [h,ticks,sum_filter,sum_product]
  simp only [sum_product,extra]

def sideA (w e : ℕ) := (ticks (W e w) e).filter fun x => 2*x.1.2.1+x.2.2 ≤ W e w
def sideB (w e : ℕ) := (ticks (W e w) e).filter fun x => W e w < 2*x.1.2.1+x.2.2
def countA (e : ℕ) (x : Cell) := size e x.1 x.2.1 + x.2.2.2
def countB (e : ℕ) (x : Cell) := if x.2.2.2 ≤ e then size e x.1 x.2.1 - 2*x.2.2.2 else 0
def prism (a : Finset Cell) (f : Cell → ℕ) : Finset Dot :=
  a.biUnion fun x => ({x} ×ˢ range (f x))

theorem prism_mem {a : Finset Cell} {x : Cell} {f : Cell → ℕ} :
    (x,t) ∈ prism a f ↔ x ∈ a ∧ t < f x := by
  simp [prism]

theorem prism_card (a : Finset Cell) (f : Cell → ℕ) :
    (prism a f).card = ∑ x ∈ a, f x := by
  rw [prism,card_biUnion]
  · simp
  · intro x _ y _ he
    refine disjoint_left.mpr fun t hx hy => ?_
    simp only [mem_product,mem_singleton] at hx hy
    exact he (hx.1.symm.trans hy.1)

def paintA (e : ℕ) : Dot → Tick
 | ((r,y,z,u),t) => ((size e r y+u-1-t,z,base e r y+t),I e r y,J e r y)
def paintB (e : ℕ) : Dot → Tick
 | ((r,y,z,u),t) => ((size e r y-2*u-1-t,z+u,base e r y+u+t),I e r y,J e r y)

def readA (w e : ℕ) : Tick → Dot
 | ((_,c,s),i,j) =>
    let r := j-2*i-e-1
    let y := 3*i-j
    ((r,y,c,W e w-j-2*c),s-base e r y)
def readB (w e : ℕ) : Tick → Dot
 | ((_,c,s),i,j) =>
    let r := j-2*i-e-1
    let y := 3*i-j
    let u := 2*c+j-W e w
    ((r,y,c-u,u),s-base e r y-u)

theorem sideA_mem :
    ((b,c,s),I e r y,J e r y) ∈ sideA w e ↔
      b+2*c+s=W e w ∧ 3*r+2*y+2*c≤w ∧ base e r y≤s := by
  simp only [sideA,mem_filter,tick_shape]
  unfold J W
  omega
theorem sideB_mem :
    ((b,c,s),I e r y,J e r y) ∈ sideB w e ↔
      b+2*c+s=W e w ∧ 3*r+2*y+c≤w ∧ w<3*r+2*y+2*c ∧
      3*r+2*y+2*c ≤ w+e ∧ base e r y+3*r+2*y+2*c ≤ s+w := by
  simp only [sideB,mem_filter,tick_shape]
  unfold J W
  omega

theorem tick_param (h : ((b,c,s),i,j) ∈ ticks (W e w) e) :
    ∃ r y, i=I e r y ∧ j=J e r y := by
  rw [ticks_mem] at h
  refine ⟨j-2*i-e-1,3*i-j,?_⟩
  unfold I J; omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {b c d e i j k m n r s t u w x y z : ℕ}

theorem paintA_good (h : ((r,y,z,u),t) ∈ prism (cells w) (countA e)) :
    paintA e ((r,y,z,u),t) ∈ sideA w e ∧ readA w e (paintA e ((r,y,z,u),t))=((r,y,z,u),t) := by
  simp only [prism_mem,cells_mem,countA] at h
  rw [paintA]
  constructor
  · rw [sideA_mem]
    unfold W base size at *
    omega
  · simp only [readA,I,J,Prod.mk.injEq]
    have hr : (3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r := by omega
    have hy : 3*(e+1+r+y)-(3*e+3+3*r+2*y)=y := by omega
    rw [hr,hy]
    unfold W
    simp only [true_and]
    omega

theorem paintB_good (h : ((r,y,z,u),t) ∈ prism (pos w) (countB e)) :
    paintB e ((r,y,z,u),t) ∈ sideB w e ∧ readB w e (paintB e ((r,y,z,u),t))=((r,y,z,u),t) := by
  simp only [prism_mem,pos,mem_filter,cells_mem,countB] at h
  split at h
  · rw [paintB]
    constructor
    · rw [sideB_mem]
      unfold W base size at *
      omega
    · simp only [readB,I,J,Prod.mk.injEq]
      have hr : (3*e+3+3*r+2*y)-2*(e+1+r+y)-e-1=r := by omega
      have hy : 3*(e+1+r+y)-(3*e+3+3*r+2*y)=y := by omega
      rw [hr,hy]
      unfold W
      simp only [true_and]
      omega
  · omega

theorem readA_good (h : ((b,c,s),i,j) ∈ sideA w e) :
    readA w e ((b,c,s),i,j) ∈ prism (cells w) (countA e) ∧
      paintA e (readA w e ((b,c,s),i,j))=((b,c,s),i,j) := by
  obtain ⟨r,y,rfl,rfl⟩ := tick_param (mem_filter.mp h).1
  rw [sideA_mem] at h
  have hr : J e r y-2*I e r y-e-1=r := by unfold I J; omega
  have hy : 3*I e r y-J e r y=y := by unfold I J; omega
  simp only [readA,hr,hy,prism_mem,cells_mem,countA,paintA,Prod.mk.injEq,and_true,true_and]
  unfold W J base size at *
  omega

theorem readB_good (h : ((b,c,s),i,j) ∈ sideB w e) :
    readB w e ((b,c,s),i,j) ∈ prism (pos w) (countB e) ∧
      paintB e (readB w e ((b,c,s),i,j))=((b,c,s),i,j) := by
  obtain ⟨r,y,rfl,rfl⟩ := tick_param (mem_filter.mp h).1
  rw [sideB_mem] at h
  have hr : J e r y-2*I e r y-e-1=r := by unfold I J; omega
  have hy : 3*I e r y-J e r y=y := by unfold I J; omega
  simp only [readB,hr,hy,prism_mem,pos,mem_filter,cells_mem,countB,paintB,Prod.mk.injEq,and_true]
  unfold W J base size at *
  split <;> omega

theorem extra_split (w e : ℕ) :
    (∑ x ∈ lines (W e w), extra (cut x.1 x.2.1 x.2.2 e) e (W e w)) =
    (∑ x ∈ cells w,countA e x) + ∑ x ∈ pos w,countB e x := by
  rw [tick_sum,←prism_card,←prism_card]
  have hd : (sideA w e).card + (sideB w e).card = (ticks (W e w) e).card := by
    simpa only [sideA,sideB,not_le] using
      card_filter_add_card_filter_not (s:=ticks (W e w) e)
        (fun x => 2*x.1.2.1+x.2.2 ≤ W e w)
  rw [←hd]
  symm
  apply congrArg₂ (·+·)
  · refine card_nbij' (paintA e) (readA w e) ?_ ?_ ?_ ?_
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (paintA_good hx).1
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (readA_good hx).1
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (paintA_good hx).2
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (readA_good hx).2
  · refine card_nbij' (paintB e) (readB w e) ?_ ?_ ?_ ?_
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (paintB_good hx).1
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (readB_good hx).1
    · rintro ⟨⟨r,y,z,u⟩,t⟩ hx
      exact (paintB_good hx).2
    · rintro ⟨⟨b,c,s⟩,i,j⟩ hx
      exact (readB_good hx).2

end Aster71.Trim
end
