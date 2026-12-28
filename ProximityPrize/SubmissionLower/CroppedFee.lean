import ProximityPrize.SubmissionLower.Arc021
set_option linter.all false
set_option Elab.async false

section AgMerge_CroppedRows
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
end AgMerge_CroppedRows

section AgMerge_CroppedMoments
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
/-! First moments on an integer slice, encoded using the inherited coefficient operations. -/
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}
abbrev SeqZ := ℕ → ℤ
def part (w i : ℕ) (f : SeqZ) :=
  ∑ u ∈ range (w+1), (f u:Series)*rune (i*u) 0

theorem agree_moment (hi : 0 < i) (w : ℕ) (f : SeqZ) :
    Agree w (strand i 0 f) (part w i f) := by
  intro n hn m
  have hp : Past i 0 n m (w+1) :=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [part,Biv.picked hp,zero_mul,map_sum,pick_int]

theorem marks (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (w a : ℕ) (f g h p : SeqZ) :
    pick w 0 (strand i 0 f * strand j 0 g * strand k 0 h * strand l 0 p * rune a 0) =
      ∑ x ∈ face w a i j k l, f x.1 * g x.2.1 * h x.2.2.1 * p x.2.2.2 := by
  have hh := ((((agree_moment hi w f).mul (agree_moment hj w g)).mul
    (agree_moment hk w h)).mul (agree_moment hl w p)).mul (Agree.self w (rune a 0))
  rw [hh w le_rfl,face,sum_filter]
  have rev (a b c d : Series) : a*b*c*d=d*c*b*a := by ring
  rw [rev (part w i f) (part w j g) (part w k h) (part w l p)]
  simp only [part,sum_mul,mul_sum,map_sum,cube,sum_product,high]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ =>
    sum_congr rfl fun e _ => ?_
  have regroup (v u t s : ℤ) (A B C D : Series) :
      (s*D)*(t*C)*(u*B)*(v*A)*rune a 0 = v*(u*(t*(s*(rune a 0*(A*B*C*D))))) := by ring
  rw [regroup,pick_int,pick_int,pick_int,pick_int]
  simp only [rune_mul,Nat.zero_add,pick_rune,and_true,Nat.add_assoc]
  split <;> ring

def unitZ : SeqZ := fun _ => 1
def natZ : SeqZ := fun n => n
def G (i : ℕ) := geo i 0
def R (i : ℕ) := rune i 0
def M (i : ℕ) := R i * (G i)^2
theorem seq_one (i : ℕ) : strand i 0 unitZ = G i := rfl

theorem seq_nat (hi : 0 < i) : strand i 0 natZ = M i := by
  have h := strand_step (i:=i) (j:=0) (by omega) natZ
  have he : (fun x => natZ (x+1))=(fun x => natZ x+unitZ x) := by
    funext x; simp [natZ,unitZ]
  rw [he,strand_plus,seq_one,show natZ 0=0 by rfl,Int.cast_zero,zero_add] at h
  have hg : G i*(1-R i)=1 := geo_inv (by omega)
  change _ = (_ + _) * R i at h
  have hn : strand i 0 natZ*(1-R i)=G i*R i := by
    rw [mul_sub,mul_one,sub_eq_iff_eq_add]
    rw [add_mul] at h
    exact h.trans (add_comm _ _)
  rw [M,←mul_one (strand i 0 natZ),←hg,mul_comm (G i),←mul_assoc,hn]
  ring

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {i j n k : ℕ}

theorem R_add (i j : ℕ) : R (i+j) = R i * R j := by
  rw [R,R,R,rune_mul,Nat.zero_add]
theorem R_pow (i n : ℕ) : R (i*n) = R i ^ n := by
  rw [R,R,rune_pow,Nat.zero_mul]
theorem G_inv (h : 0 < i) : G i * (1-R i) = 1 := geo_inv (by omega)
theorem solve_seq {F A : Series} (hk : 0 < k) (h : F=A+F*R k) : F=A*G k := by
  have hf : F*(1-R k)=A := by rw [mul_sub,mul_one,sub_eq_iff_eq_add]; exact h
  calc
    _ = F*(G k*(1-R k)) := by rw [G_inv hk,mul_one]
    _ = _ := by rw [←hf]; ring

theorem seq_two (hi : 0 < i) (f : SeqZ) (c : ℤ) (hf : ∀ x,f (x+2)=f x+c) :
    strand i 0 f = (f 0 + f 1 * R i + c*G i*R (i*2))*G (i*2) := by
  apply solve_seq (by omega)
  have a := strand_step (j:=0) (i:=i) (by omega) f
  have b := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1))
  have hl : (fun t => f (t+1+1)) = fun t => f t+c*unitZ t := by
    funext t
    simp only [unitZ,mul_one]; exact hf t
  rw [hl,strand_plus,strand_scale,seq_one] at b
  rw [b] at a
  rw [R_pow]
  unfold R
  linear_combination a

theorem seq_three (hi : 0 < i) (f : SeqZ) (c : ℤ) (hf : ∀ x,f (x+3)=f x+c) :
    strand i 0 f = (f 0 + f 1 * R i + f 2 * R (i*2) + c*G i*R (i*3))*G (i*3) := by
  apply solve_seq (by omega)
  have a := strand_step (j:=0) (i:=i) (by omega) f
  have b := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1))
  have d := strand_step (j:=0) (i:=i) (by omega) (fun t => f (t+1+1))
  have hl : (fun t => f (t+1+1+1)) = fun t => f t+c*unitZ t := by
    funext t
    simp only [unitZ,mul_one]; exact hf t
  rw [hl,strand_plus,strand_scale,seq_one] at d
  rw [d] at b
  rw [b] at a
  rw [R_pow,R_pow]
  unfold R
  linear_combination a

def leftWeight : SeqZ := fun r => ((1+3*r)/2:ℕ)
def hWeight : SeqZ := fun r => ((5*r)/2:ℕ)
def yWeight : SeqZ := fun y => ((5*y+2)/3:ℕ)
def f0 : SeqZ := fun t => ((t+3)/3:ℕ)
def f1 : SeqZ := fun t => ((t+2)/3:ℕ)
def f2 : SeqZ := fun t => ((t+1)/3:ℕ)
def oneMod (u : ℕ) : SeqZ := fun t => if t%3=u then 1 else 0

theorem weights (y t : ℕ) :
    (((2*y+t+3)/3:ℕ):ℤ) - ((2*y+2)/3:ℕ) =
      oneMod 0 y*f0 t+oneMod 1 y*f1 t+oneMod 2 y*f2 t := by
  unfold oneMod f0 f1 f2
  split_ifs <;> simp only [one_mul,zero_mul] <;> omega

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {i j n k : ℕ}

theorem seq_leftWeight :
    strand 3 0 leftWeight = (2*R 3+3*G 3*R 6)*G 6 := by
  rw [seq_two (by decide) leftWeight 3 (fun x => by unfold leftWeight; omega)]
  norm_num [leftWeight]

theorem seq_hWeight :
    strand 3 0 hWeight = (2*R 3+5*G 3*R 6)*G 6 := by
  rw [seq_two (by decide) hWeight 5 (fun x => by unfold hWeight; omega)]
  norm_num [hWeight]

theorem seq_yWeight :
    strand 2 0 yWeight = (2*R 2+4*R 4+5*G 2*R 6)*G 6 := by
  rw [seq_three (by decide) yWeight 5 (fun x => by unfold yWeight; omega)]
  norm_num [yWeight]

theorem seq_f0 :
    strand 1 0 f0 = (1+R 1+R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f0 1 (fun x => by unfold f0; omega)]
  norm_num [f0]

theorem seq_f1 :
    strand 1 0 f1 = (R 1+R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f1 1 (fun x => by unfold f1; omega)]
  norm_num [f1]

theorem seq_f2 :
    strand 1 0 f2 = (R 2+G 1*R 3)*G 3 := by
  rw [seq_three (by decide) f2 1 (fun x => by unfold f2; omega)]
  norm_num [f2]

theorem seq_oneMod0 :
    strand 2 0 (oneMod 0) = (1)*G 6 := by
  rw [seq_three (by decide) (oneMod 0) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

theorem seq_oneMod1 :
    strand 2 0 (oneMod 1) = (R 2)*G 6 := by
  rw [seq_three (by decide) (oneMod 1) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

theorem seq_oneMod2 :
    strand 2 0 (oneMod 2) = (R 4)*G 6 := by
  rw [seq_three (by decide) (oneMod 2) 0 (fun x => by unfold oneMod; simp)]
  norm_num [oneMod]

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical

def NX : Series := G 1 * G 2 * G 3 * G 1
def YX : Series :=
  M 1 * G 2 * G 3 * G 1 + G 1 * M 2 * G 3 * G 1 + 2 * (G 1 * G 2 * M 3 * G 1)

def AX : Series :=
  strand 3 0 hWeight * G 2 * G 2 * G 1 +
  G 3 * strand 2 0 yWeight * G 2 * G 1

def BX : Series := (G 3 * G 2 * G 2 * M 1)
def CX : Series :=
  strand 3 0 leftWeight * G 2 * G 2 * G 1 + G 3 * M 2 * G 2 * G 1 -
    2*(G 3 * G 2 * G 2 * M 1)
def DX : Series :=
  G 4 * G 2 * G 2 * M 1 + G 4 * G 2 * G 2 * G 1 +
  G 4 * strand 2 0 (oneMod 0) * G 2 * strand 1 0 f0 +
  G 4 * strand 2 0 (oneMod 1) * G 2 * strand 1 0 f1 +
  G 4 * strand 2 0 (oneMod 2) * G 2 * strand 1 0 f2

theorem invOfG (i : ℕ) (hi : 0 < i) :
    G i * (1-R 1 ^ i)=1 := by
  rw [←R_pow,one_mul,G_inv hi]

theorem generated {i n : ℕ} {q : Series} (hn : 0 < n) (h : 0 < i) (he : (1-R 1 ^ i)*q=1-R 1^n) :
    G i = q*G n := by
  rw [←mul_one (G i),←invOfG n hn,←he]
  calc
    _ = (G i*(1-R 1 ^ i))*(q*G n) := by ring
    _ = _ := by rw [invOfG i h,one_mul]

theorem R_eq (j : ℕ) : R j = R 1 ^ j := by rw [←R_pow,one_mul]
theorem oneTwo : G 1 = (1+R 1)*G 2 := generated (by decide) (by decide) (by ring)
theorem twoSix : G 2 = (1+R 1^2+R 1^4)*G 6 := generated (by decide) (by decide) (by ring)
theorem threeSix : G 3 = (1+R 1^3)*G 6 := generated (by decide) (by decide) (by ring)

theorem width_total : G 3 * G 2 * G 2 * G 1 * (1+R 1) = NX := by
  unfold NX
  rw [oneTwo]
  ring

theorem hw : strand 3 0 hWeight = (2*R 1^3+3*R 1^6)*G 3*G 6 := by
  rw [seq_hWeight,R_eq 3,R_eq 6]
  linear_combination -2*R 1^3*G 6 * invOfG 3 (by decide)
theorem yw : strand 2 0 yWeight = (2*R 1^2+2*R 1^4+R 1^6)*G 2*G 6 := by
  rw [seq_yWeight,R_eq 2,R_eq 4,R_eq 6]
  linear_combination -(2*R 1^2+4*R 1^4)*G 6 * invOfG 2 (by decide)

def meanY : Series :=
    (2*R 1^3+4*R 1^6+2*R 1^2+2*R 1^4)*G 6 + R 1*G 2
theorem moment_total : AX*(1+R 1) + BX = YX := by
  calc
    _ = NX*meanY := by
      unfold AX BX NX meanY M
      rw [hw,yw,oneTwo]
      ring
    _ = NX*(R 1*G 1+R 1^2*G 2+2*R 1^3*G 3) := by
      unfold meanY
      rw [oneTwo,twoSix,threeSix]
      ring
    _ = YX := by
      unfold NX YX M
      rw [R_eq 2,R_eq 3]
      ring

theorem lw : strand 3 0 leftWeight = (2*R 1^3+R 1^6)*G 3*G 6 := by
  rw [seq_leftWeight,R_eq 3,R_eq 6]
  linear_combination -2*R 1^3*G 6 * invOfG 3 (by decide)
theorem fz : strand 1 0 f0 = G 1*G 3 := by
  rw [seq_f0,R_eq 2,R_eq 3]
  linear_combination -(1+R 1+R 1^2)*G 3 * invOfG 1 (by decide)
theorem fo : strand 1 0 f1 = R 1*G 1*G 3 := by
  rw [seq_f1,R_eq 2,R_eq 3]
  linear_combination -(R 1+R 1^2)*G 3 * invOfG 1 (by decide)
theorem ft : strand 1 0 f2 = R 1^2*G 1*G 3 := by
  rw [seq_f2,R_eq 2,R_eq 3]
  linear_combination -R 1^2*G 3 * invOfG 1 (by decide)

def meanC : Series := (2*R 1^3+R 1^6)*G 6 + R 1^2*G 2 - 2*R 1*G 1

theorem cx_expr : CX = G 3*G 2^2*G 1*meanC := by
  unfold CX M meanC
  rw [lw,R_eq 2]
  ring
theorem dx_expr : DX = G 4*G 2^2*G 1^2 + G 4*G 2*G 6*G 1*G 3*(1+R 1^3+R 1^6) := by
  unfold DX M
  rw [seq_oneMod0,seq_oneMod1,seq_oneMod2,fz,fo,ft,R_eq 2,R_eq 4]
  linear_combination -G 4*G 2^2*G 1 * invOfG 1 (by decide)

theorem cancel_mean :
    meanC*(1-R 1^4) + R 1*((1-R 1^3)*G 1 + (1-R 1^2)*G 6*(1+R 1^3+R 1^6))=0 := by
  unfold meanC
  rw [oneTwo,twoSix]
  ring

theorem cancel_total : CX + DX * R 1 = 0 := by
  rw [cx_expr,dx_expr]
  linear_combination G 3*G 2^2*G 1*G 4 * cancel_mean -
    G 3*G 2^2*G 1*meanC * invOfG 4 (by decide) -
    R 1*G 2^2*G 1^2*G 4 * invOfG 3 (by decide) -
    R 1*G 3*G 2*G 1*G 4*G 6*(1+R 1^3+R 1^6) * invOfG 2 (by decide)
end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical

def gC (x : Cell) : ℤ := leftWeight x.1 + x.2.1 - 2*x.2.2.2
def gD (x : Cell) : ℤ :=
  (x.2.2.2:ℤ)+1 + (((2*x.2.1+x.2.2.2+3)/3:ℕ):ℤ) - ((2*x.2.1+2)/3:ℕ)
def weight (x : Cell) : ℤ := hWeight x.1 + yWeight x.2.1
def bias (x : Cell) : ℤ := x.2.2.2
def degMark (x : Cell) : ℤ := (x.1:ℤ)+x.2.1+2*x.2.2.1
def count (w : ℕ) : ℕ := (sheets w).card
def slope (w : ℕ) : ℤ := ∑ x ∈ sheets w,degMark x

theorem atC (w a : ℕ) :
    pick w 0 (CX * R a) =
      ∑ x ∈ face w a 3 2 2 1, gC x := by
  have atC0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a leftWeight unitZ unitZ unitZ
  have atC1 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ natZ unitZ unitZ
  have atC2 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atC0 atC1 atC2
  unfold CX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atC0,atC1,atC2]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold gC
  ring

theorem atD (w a : ℕ) :
    pick w 0 (DX * R a) =
      ∑ x ∈ face w a 4 2 2 1, gD x := by
  have atD0 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  have atD1 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ unitZ
  have atD2 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 0) unitZ f0
  have atD3 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 1) unitZ f1
  have atD4 := marks (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ (oneMod 2) unitZ f2
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atD0 atD1 atD2 atD3 atD4
  unfold DX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atD0,atD1,atD2,atD3,atD4]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold gD
  have h := weights x.2.1 x.2.2.2
  linear_combination -h

theorem atA (w a : ℕ) :
    pick w 0 (AX * R a) =
      ∑ x ∈ face w a 3 2 2 1, weight x := by
  have atA0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a hWeight unitZ unitZ unitZ
  have atA1 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ yWeight unitZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atA0 atA1
  unfold AX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atA0,atA1]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold weight
  ring

theorem atB (w a : ℕ) :
    pick w 0 (BX * R a) =
      ∑ x ∈ face w a 3 2 2 1, bias x := by
  have atB0 := marks (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1) w a unitZ unitZ unitZ natZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atB0
  unfold BX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atB0]
  refine sum_congr rfl fun x _ => ?_
  unfold bias
  ring

theorem atY (w a : ℕ) :
    pick w 0 (YX * R a) =
      ∑ x ∈ face w a 1 2 3 1, degMark x := by
  have atY0 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a natZ unitZ unitZ unitZ
  have atY1 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ natZ unitZ unitZ
  have atY2 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ unitZ natZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atY0 atY1 atY2
  unfold YX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atY0,atY1,atY2]
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold degMark
  ring

theorem atN (w a : ℕ) :
    pick w 0 (NX * R a) =
      ∑ x ∈ face w a 1 2 3 1, (1:ℤ) := by
  have atN0 := marks (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 1) w a unitZ unitZ unitZ unitZ
  simp only [seq_one,seq_nat (by decide : 0 < 1),seq_nat (by decide : 0 < 2),
    seq_nat (by decide : 0 < 3),natZ,unitZ,one_mul,mul_one] at atN0
  unfold NX R
  simp only [add_mul,sub_mul,
    map_add,map_sub,show (2:Series)=1+1 by norm_num,one_mul,atN0]

end Aster71.Trim
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def liftT (a b : ℕ) : Cell → Cell
 | (r,y,z,t) => (r,y,z,t+(a+b*r))
def dropT (a b : ℕ) : Cell → Cell
 | (r,y,z,t) => (r,y,z,t-(a+b*r))
def rest (w a b : ℕ) := (cells w).filter fun x => a+b*x.1 ≤ x.2.2.2

theorem mapT (w a b : ℕ) (f : Cell → ℤ) :
    ∑ x ∈ face w a (3+b) 2 2 1, f x =
      ∑ x ∈ rest w a b, f (dropT a b x) := by
  have he (r y z t : ℕ) :
      (r,y,z,t) ∈ face w a (3+b) 2 2 1 ↔ a+(3+b)*r+2*y+2*z+t=w := by
    rw [mem_face (by omega) (by decide) (by decide) (by decide)]
    simp only [high,one_mul,Nat.add_assoc]
  refine sum_nbij' (liftT a b) (dropT a b) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,y,z,t⟩ h
    rw [he,Nat.add_mul] at h
    simp only [liftT,rest,mem_filter,cells_mem]
    omega
  · rintro ⟨r,y,z,t⟩ h
    simp only [rest,mem_filter,cells_mem] at h
    rw [dropT,he,Nat.add_mul]
    omega
  · rintro ⟨r,y,z,t⟩ _
    simp [dropT,liftT]
  · rintro ⟨r,y,z,t⟩ h
    simp only [rest,mem_filter,cells_mem] at h
    simp [dropT,liftT,h.2]
  · rintro ⟨r,y,z,t⟩ _
    simp [dropT,liftT]

theorem pos_iff (w : ℕ) : rest w 1 0 = pos w := by
  ext x
  simp only [rest,pos,mem_filter,zero_mul,add_zero]
  exact and_congr_right fun _ => by omega

theorem count_sum (w : ℕ) :
    (∑ _ ∈ cells w, (1:ℤ)) + ∑ _ ∈ pos w,(1:ℤ) = count w := by
  have h0 : R 0 = 1 := rune_zero
  have h := congrArg (pick w 0) width_total
  have hx : pick w 0 NX = (count w:ℤ) := by
    have ha := atN w 0
    rw [h0,mul_one] at ha
    rw [ha]
    simp [count,sheets]
  have hc (a : ℕ) : pick w 0 (G 3 * G 2 * G 2 * G 1 * R a) =
      ∑ _ ∈ face w a 3 2 2 1,(1:ℤ) := by
    simpa only [seq_one,unitZ,one_mul,R] using
      marks (by decide : 0<3) (by decide : 0<2) (by decide : 0<2) (by decide : 0<1)
        w a unitZ unitZ unitZ unitZ
  have ht := hc 0
  rw [h0,mul_one] at ht
  rw [mul_add,mul_one,map_add,ht,hc,hx] at h
  have hd := mapT w 1 0 (fun _ => 1)
  rw [pos_iff] at hd
  exact (congrArg (fun j => (∑ _ ∈ cells w,(1:ℤ)) + j) hd.symm).trans h

theorem slope_sum (w : ℕ) :
    (∑ x ∈ cells w, weight x) + (∑ x ∈ pos w, weight x) + ∑ x ∈ cells w,bias x =
      slope w := by
  have h0 : R 0 = 1 := rune_zero
  have h := congrArg (pick w 0) moment_total
  have hy := atY w 0
  have ha := atA w 0
  have hb := atB w 0
  rw [h0,mul_one] at hy ha hb
  rw [mul_add,mul_one,map_add,map_add,ha,atA,hb,hy] at h
  have hd := mapT w 1 0 weight
  rw [pos_iff] at hd
  have hx : (fun x => weight (dropT 1 0 x)) = weight := by
    funext x
    rcases x with ⟨r,y,z,t⟩
    rfl
  change (∑ x ∈ face w 1 3 2 2 1,weight x)=∑ x ∈ pos w,weight (dropT 1 0 x) at hd
  rw [hd,hx] at h
  exact h

theorem bias_shift (w : ℕ) : (∑ x ∈ pos w,bias x)=∑ x ∈ cells w,bias x := by
  apply sum_subset (filter_subset ..)
  intro x hx hn
  simp only [mem_filter,hx,true_and,not_lt] at hn
  unfold bias
  omega

theorem canceled (w e : ℕ) :
    (∑ x ∈ rest w (e+1) 0, gC (dropT (e+1) 0 x)) +
      ∑ x ∈ rest w (e+2) 1, gD (dropT (e+2) 1 x) = 0 := by
  rw [←mapT,←mapT,←atC,←atD,←map_add]
  have h : R (e+2) = R 1*R (e+1) := by
    rw [←R_add];congr 1;omega
  rw [h,←mul_assoc,←add_mul,cancel_total,zero_mul,map_zero]

end Aster71.Trim
end
end
end AgMerge_CroppedMoments

section AgMerge_CroppedCost
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def firstVal (m a d : ℕ) (p : Cell) : ℤ :=
  let j := p.2.2.2
  ((m+1-j-(j+2)/3-(m+(p.1+p.2.1+d)-j-a):ℕ):ℤ)

theorem firstVal_eq (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hn : b+c+d≤w) (hj : j≤w) :
    firstVal m a d (b,c,s,j) =
      (m:ℤ)+1-j-((j+2)/3:ℕ) - ((m+b+c+d-j-a:ℕ):ℤ) := by
  unfold firstVal
  dsimp only
  omega

theorem firstVal_at (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e z+3*d=w) (h : (b,c,s,j) ∈ hit (W e z) e) :
    firstVal m a d (b,c,s,j) =
      (m:ℤ)+1-j-((j+2)/3:ℕ) - ((m+b+c+d-j-a:ℕ):ℤ) := by
  rw [hit_mem] at h
  unfold raw at h
  exact firstVal_eq ha hm (by omega) (by omega)

def origin (m e : ℕ) : ℤ := (m:ℤ)-1-2*e
def tailA (x e : ℕ) (p : Cell) : ℤ :=
  ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1):ℕ):ℤ)
def tailB (x e : ℕ) (p : Cell) : ℤ :=
  ((x-(2*e+4*p.1+3*p.2.1+p.2.2.1)-2*p.2.2.2:ℕ):ℤ)
def arg (w m a k : ℕ) := w+m-a-2*k-4

def subC (e : ℕ) (p : Cell) : ℤ :=
  if e+1+0*p.1 ≤ p.2.2.2 then gC (dropT (e+1) 0 p) else 0
def subD (e : ℕ) (p : Cell) : ℤ :=
  if e+2+1*p.1 ≤ p.2.2.2 then gD (dropT (e+2) 1 p) else 0

theorem incomeA (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e n+3*d=w) (hp : (r,y,z,u) ∈ cells n) :
    firstVal m a d (left e (r,y,z,u)) + countA e (r,y,z,u) =
      origin m e - weight (r,y,z,u) + bias (r,y,z,u) -
        tailA (arg w m a (d+e)) e (r,y,z,u) := by
  have hh := firstVal_at ha hm hw (mem_filter.mp (valid_left hp e)).1
  rw [cells_mem] at hp
  rw [left,hh]
  simp only [origin,weight,bias,countA,size,hWeight,yWeight,tailA,arg]
  have hr : (3+3*r)/2 + (5*r)/2 = 1+4*r := by omega
  have hr' : (3+3*r)/2 = (1+3*r)/2 + 1 := by omega
  have hy : (5*y+2)/3 = y+(2*y+2)/3 := by omega
  have hj (t : ℕ) : (3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3 := by omega
  have h₀ : (3*(e+1+r)+2*y+2)/3=e+1+r+(2*y+2)/3 := by simpa using hj 0
  unfold W at hw
  omega

theorem incomeB' (e m r y u : ℕ) :
    (m:ℤ)+1-(3*(e+1+r)+2*y+(u-(e+1+r)):ℕ) -
      ((3*(e+1+r)+2*y+(u-(e+1+r))+2)/3:ℕ) + ↑(countB e (r,y,z,u)) =
      origin m e - weight (r,y,z,u) - 2*bias (r,y,z,u) - subC e (r,y,z,u) - subD e (r,y,z,u) := by
  simp only [origin,weight,bias,countB,size,hWeight,yWeight,subC,subD,dropT,gC,gD,leftWeight,
    Nat.zero_mul,one_mul,add_zero]
  have hr : (3+3*r)/2 + (5*r)/2 = 1+4*r := by omega
  have hr' : (3+3*r)/2 = (1+3*r)/2 + 1 := by omega
  have hy : (5*y+2)/3 = y+(2*y+2)/3 := by omega
  have hj (t : ℕ) : (3*(e+1+r)+2*y+t+2)/3=e+1+r+(2*y+t+2)/3 := by omega
  rw [hj]
  split_ifs <;> omega

theorem incomeB (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m)
    (hw : W e n+3*d=w) (hp : (r,y,z,u) ∈ pos n) :
    firstVal m a d (right e (r,y,z,u)) + countB e (r,y,z,u) =
      origin m e - weight (r,y,z,u) - 2*bias (r,y,z,u) - subC e (r,y,z,u) - subD e (r,y,z,u) -
        tailB (arg w m a (d+e)) e (r,y,z,u) := by
  have hh := firstVal_at ha hm hw (mem_filter.mp (valid_right hp e)).1
  simp only [pos,mem_filter,cells_mem] at hp
  rw [right,hh,sub_add_eq_add_sub, incomeB']
  unfold W at hw
  simp only [tailB,arg]
  omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
namespace Aster71.Trim
open Finset Biv
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem rem_sum (n e : ℕ) :
    (∑ x ∈ pos n, subC e x) + (∑ x ∈ pos n, subD e x) = 0 := by
  have he (a b : ℕ) (ha : 0<a) :
      rest n a b = (pos n).filter fun x => a+b*x.1 ≤ x.2.2.2 := by
    ext x
    simp only [rest,pos,mem_filter]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨⟨h,by omega⟩,g⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  have h := canceled n e
  rw [he _ _ (by omega),he _ _ (by omega),sum_filter,sum_filter] at h
  exact h

def tails (n e v : ℕ) :=
  (∑ x ∈ cells n,tailA v e x) + ∑ x ∈ pos n,tailB v e x

theorem incomes (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (hw : W e n+3*d=w) :
    (∑ x ∈ hit (W e n) e, firstVal m a d x) +
      ↑(∑ x ∈ lines (W e n), extra (cut x.1 x.2.1 x.2.2 e) e (W e n)) =
        origin m e * count n - slope n - tails n e (arg w m a (d+e)) := by
  rw [extra_split,W, split_hit,Nat.cast_add,Nat.cast_sum,Nat.cast_sum,add_add_add_comm,
    ←sum_add_distrib,←sum_add_distrib]
  have h₁ (p : Cell) (hp : p ∈ cells n) :
      firstVal m a d (left e p)+countA e p =
        origin m e - weight p + bias p - tailA (arg w m a (d+e)) e p := by
    rcases p with ⟨r,y,z,u⟩
    exact incomeA ha hm hw hp
  have h₂ (p : Cell) (hp : p ∈ pos n) :
      firstVal m a d (right e p)+countB e p =
        origin m e - weight p - 2*bias p - subC e p - subD e p -
          tailB (arg w m a (d+e)) e p := by
    rcases p with ⟨r,y,z,u⟩
    exact incomeB ha hm hw hp
  rw [sum_congr rfl h₁,sum_congr rfl h₂,←count_sum,←slope_sum,tails,mul_add]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,bias_shift]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  linear_combination -rem_sum n e

def ink (A : Line) (e m a d j : ℕ) := first (cut A.1 A.2.1 A.2.2 e)
  (raw A.1 A.2.1 A.2.2) m a (A.1+A.2.1+d) j

theorem hit_sum (w m a d e : ℕ) :
    ((∑ p ∈ lines w, ∑ j ∈ range (w+1), ink p e m a d j : ℕ) : ℤ) =
      ∑ p ∈ hit w e, firstVal m a d p := by
  let S := ((lines w) ×ˢ (range (w+1))).filter fun x =>
    cut x.1.1 x.1.2.1 x.1.2.2 e < x.2 ∧ x.2 ≤ raw x.1.1 x.1.2.1 x.1.2.2
  have h : (∑ p ∈ hit w e,firstVal m a d p) =
      ∑ x ∈ S,firstVal m a d (x.1.1,x.1.2.1,x.1.2.2,x.2) := by
    refine sum_nbij' (fun x => ((x.1,x.2.1,x.2.2.1),x.2.2.2))
      (fun x => (x.1.1,x.1.2.1,x.1.2.2,x.2)) ?_ ?_ (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    · rintro ⟨b,c,s,j⟩ h
      rw [hit_mem] at h
      simp only [S,mem_filter,mem_product,lines_mem,mem_range]
      exact ⟨⟨h.1,by have hx := h.2.2;unfold raw at hx;omega⟩,h.2⟩
    · rintro ⟨⟨b,c,s⟩,j⟩ h
      simp only [S,mem_filter,mem_product,lines_mem,mem_range] at h
      exact hit_mem.mpr ⟨h.1.1,h.2⟩
  rw [h]
  simp only [S,sum_filter,sum_product,Nat.cast_sum,ink,first,firstVal]
  refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
  split <;> simp

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

/-! Move between the row count in Contact and the cells of a single face. -/
theorem lines_eq (w : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ p ∈ lines w, f p.1 p.2.1 =
    ∑ c ∈ range (w/2+1), ∑ b ∈ range (w-2*c+1), f b c := by
  rw [sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2.1,x.1⟩)
    (fun x => (x.2,x.1,w-2*x.1-x.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    simp only [mem_sigma,mem_range]
    omega
  · rintro ⟨c,b⟩ h
    simp only [mem_sigma,mem_range] at h
    simp only [lines_mem]; omega
  · rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · rintro ⟨c,b⟩ _
    rfl

def layerCost (a w k m d : ℕ) :=
  ∑ p ∈ lines (w-3*d), ∑ i ∈ range (a+1-(p.1+p.2.1+d)), Tickets.fee w k m i p.1 p.2.1 d

theorem sum_layers (hk : k ≤ w/3) (a m : ℕ) :
    cost a w k m = ∑ d ∈ range (k+1),layerCost a w k m d := by
  let f := fun b c d => ∑ i ∈ range (a+1-(b+c+d)),Tickets.fee w k m i b c d
  have hf : Contact.rows w k f = cost a w k m := Contact.rows_eq fun _ _ _ _ _ => rfl
  rw [←hf]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hh : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext x
    rw [mem_filter,mem_range,mem_range];omega
  rw [hh]
  refine sum_congr rfl fun d _ => ?_
  exact (lines_eq (w-3*d) (fun b c => f b c d)).symm

theorem full_layers (a w m : ℕ) :
    cost a w w m = ∑ d ∈ range (w/3+1),layerCost a w w m d := by
  let f := fun b c d => ∑ i ∈ range (a+1-(b+c+d)),Tickets.fee w w m i b c d
  have hf : Contact.rows w w f = cost a w w m := Contact.rows_eq fun _ _ _ _ _ => rfl
  rw [←hf]
  simp only [Contact.rows,loop_eq]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_range] at hd
  rw [ite_eq_left (by omega)]
  exact (lines_eq (w-3*d) (fun b c => f b c d)).symm

theorem layer_step (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (ht : 3*w ≤ 2*m+k)
    (hw : 3*k+n+3=w) (hd : d≤k) :
    (layerCost a w k m d:ℤ) = layerCost a w w m d +
      (origin m (k-d) * count n - slope n - tails n (k-d) (arg w m a k)) := by
  have he : W (k-d) n = w-3*d := by unfold W; omega
  have hp : layerCost a w k m d = layerCost a w w m d +
      (∑ p ∈ lines (W (k-d) n),∑ j ∈ range (w+1),ink p (k-d) m a d j) +
      (∑ p ∈ lines (W (k-d) n),extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w) := by
    unfold layerCost
    rw [he,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨b,c,s⟩ h
    rw [lines_mem] at h
    exact row (by omega : b+2*c+3*d+s=w) ha hm ht hd
  rw [hp,Nat.cast_add,Nat.cast_add,add_assoc]
  have h := incomes ha hm (show W (k-d) n + 3*d=w by omega)
  rw [Nat.add_sub_of_le hd] at h
  rw [←h,←hit_sum]
  have hg : W (k-d) n ≤ w := by omega
  have eqi (p : Line) (hx : p ∈ lines (W (k-d) n)) :
      (∑ j ∈ range (w+1),ink p (k-d) m a d j) =
      ∑ j ∈ range (W (k-d) n+1),ink p (k-d) m a d j := by
    rcases p with ⟨b,c,s⟩
    rw [lines_mem] at hx
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    rw [mem_range] at hj
    simp only [ink,first,raw]
    exact ite_eq_right (by omega)
  have eqx (p : Line) (hx : p ∈ lines (W (k-d) n)) :
      extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) w =
      extra (cut p.1 p.2.1 p.2.2 (k-d)) (k-d) (W (k-d) n) := by
    rcases p with ⟨b,c,s⟩
    rw [lines_mem] at hx
    have hu : cut b c s (k-d) ≤ W (k-d) n := by unfold cut Tickets.limit;omega
    simp only [extra]
    symm
    refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
    · intro i hi
      have hi' := (mem_sdiff.mp hi).2
      rw [mem_range] at hi'
      refine sum_eq_zero fun j _ => ?_
      split <;> omega
    · intro i _
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [mem_range] at hj
      split <;> omega
  rw [sum_congr rfl eqi,sum_congr rfl eqx]

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem rest_layer (hw : 3*k+n+3=w) (ha : k<a) (hd : d≤n/3) (m : ℕ) :
    layerCost a w w m (k+1+d) = layerCost (a-k-1) n n m d := by
  unfold layerCost
  rw [show w-3*(k+1+d)=n-3*d by omega]
  refine sum_congr rfl ?_
  rintro ⟨b,c,s⟩ h
  rw [lines_mem] at h
  dsimp only
  rw [show a+1-(b+c+(k+1+d))=a-k-1+1-(b+c+d) by omega]
  refine sum_congr rfl fun i _ => ?_
  rw [Tickets.fee,Tickets.fee,Tickets.unbounded (show b+2*c+3*(k+1+d)≤w by omega),
    Tickets.unbounded (show b+2*c+3*d≤n by omega)]
  unfold Koala73.Pivot7101.gap
  rw [show w-(b+2*c+3*(k+1+d))=n-(b+2*c+3*d) by omega]

theorem full_split (hw : 3*k+n+3=w) (ha : k<a) (m : ℕ) :
    cost a w w m = (∑ d ∈ range (k+1),layerCost a w w m d) + cost (a-k-1) n n m := by
  rw [full_layers,full_layers,show w/3+1=(k+1)+(n/3+1) by omega,sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun d h => rest_layer hw ha
    (Nat.le_of_lt_succ (mem_range.mp h)) m)

def triangle (n : ℕ) : Finset Line :=
  let a := range (n+1)
  (a ×ˢ a ×ˢ a).filter fun p => 3*p.1+2*p.2.1+2*p.2.2≤n

theorem triangle_mem : (r,y,z) ∈ triangle n ↔ 3*r+2*y+2*z≤n := by
  simp only [triangle,mem_filter,mem_product,mem_range]
  omega

theorem cells_eq (w : ℕ) (f : Cell → ℤ) :
    ∑ p ∈ cells w,f p =
    ∑ p ∈ triangle w,f (p.1,p.2.1,p.2.2,w-(3*p.1+2*p.2.1+2*p.2.2)) := by
  refine sum_nbij' (fun x => (x.1,x.2.1,x.2.2.1))
    (fun x => (x.1,x.2.1,x.2.2,w-(3*x.1+2*x.2.1+2*x.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [triangle_mem]; omega
  · rintro ⟨r,y,z⟩ h
    rw [triangle_mem] at h
    simp only [cells_mem]; omega
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [Prod.mk.injEq,true_and]; omega
  · rintro ⟨r,y,z⟩ _; rfl
  · rintro ⟨r,y,z,u⟩ h
    rw [cells_mem] at h
    simp only [show w-(3*r+2*y+2*z)=u by omega]

theorem tails_eq (n k x : ℕ) :
    ∑ e ∈ range (k+1),tails n e x = (correction n k x:ℤ) := by
  rw [correction,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [tails,pos,sum_filter,←sum_add_distrib,cells_eq]
  simp only [triangle,sum_filter,sum_product,Nat.cast_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [tailA,tailB]
  split_ifs <;> omega

theorem origin_sum (m k : ℕ) :
    (∑ e ∈ range (k+1),origin m e) = (k+1:ℤ)*((m:ℤ)-(k+1)) := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
    rw [sum_range_succ,ih,origin]
    push_cast
    ring

theorem gains (m k n x : ℕ) :
    (∑ d ∈ range (k+1), (origin m (k-d)*count n-slope n-tails n (k-d) x)) =
    (k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)-correction n k x := by
  have hh := sum_range_reflect (fun e => origin m e*count n-slope n-tails n e x) (k+1)
  simp only [Nat.add_sub_cancel] at hh
  rw [hh,sum_sub_distrib,sum_sub_distrib,←sum_mul,origin_sum,sum_const,nsmul_eq_mul,
      card_range,tails_eq]
  push_cast
  ring

noncomputable def middle (a w k m n : ℕ) : ℤ :=
  (cost a w w m:ℤ)-cost (a-k-1) n n m+(k+1:ℤ)*(((m:ℤ)-(k+1))*count n-slope n)

theorem cost_formula (ha : 2*w ≤ a) (hm : 4*w ≤ 3*m) (ht : 3*w ≤ 2*m+k)
    (hw : 3*k+n+3=w) :
    (cost a w k m:ℤ) = middle a w k m n - correction n k (arg w m a k) := by
  rw [sum_layers (by omega : k≤w/3),Nat.cast_sum]
  have hh (d : ℕ) (hd : d ∈ range (k+1)) := layer_step ha hm ht hw
    (Nat.le_of_lt_succ (mem_range.mp hd))
  rw [sum_congr rfl hh,sum_add_distrib,gains,middle,full_split hw (by omega : k<a),
    Nat.cast_add,Nat.cast_sum]
  ring

end Aster71.Trim
end
end AgMerge_CroppedCost

set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem count_eq (w : ℕ) : count w = momentN 0 w := by
  rw [←moment_eq (by decide)]
  simp [count]

theorem total_deg (w : ℕ) :
    (∑ x ∈ sheets w,(prefixDegree x:ℤ)) = momentN 1 w := by
  rw [←moment_eq (by decide)]
  simp only [pow_one,Nat.cast_sum]

theorem slope_eq (w : ℕ) :
    slope w = (w:ℤ)*count w - momentN 1 w := by
  have hh : (∑ x ∈ sheets w,(x.1:ℤ)) = ∑ x ∈ sheets w,(x.2.2.2:ℤ) := by
    let sw : Cell → Cell := fun (b,c,d,s) => (s,c,d,b)
    have h : ∀ x ∈ sheets w, sw x ∈ sheets w := by
      rintro ⟨b,c,d,s⟩ hx
      rw [sheet_mem] at hx
      rw [show sw (b,c,d,s)=(s,c,d,b) by rfl,sheet_mem]
      omega
    refine sum_nbij' sw sw h h ?_ ?_ ?_ <;> rintro ⟨b,c,d,s⟩ _ <;> rfl
  have hm : (w:ℤ)*count w = ∑ _ ∈ sheets w,(w:ℤ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
  rw [eq_sub_iff_add_eq,←total_deg,hm,slope]
  have hz := sub_eq_zero.mpr hh
  rw [←sum_sub_distrib] at hz
  conv_rhs => rw [←add_zero (∑ _ ∈ sheets w,(w:ℤ)),←hz]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d,s⟩ hx
  rw [sheet_mem] at hx
  simp only [degMark,prefixDegree]
  omega

theorem r_eq (w : ℕ) :
    (∑ x ∈ cells w,(x.1:ℤ)) + ∑ x ∈ pos w,(x.1:ℤ) =
      slope w - momentN 1 w := by
  have hm : M 3*G 2*G 2*G 1*(1+R 1) = G 1*G 2*M 3*G 1 := by
    rw [oneTwo]; ring
  have h0 : R 0 = 1 := rune_zero
  have hc (a : ℕ) : pick w 0 (M 3 * G 2 * G 2 * G 1 * R a) =
      ∑ x ∈ face w a 3 2 2 1, (x.1:ℤ) := by
    simpa only [seq_one,seq_nat (by decide : 0<3),natZ,unitZ,mul_one,R] using
      marks (by decide : 0<3) (by decide : 0<2) (by decide : 0<2) (by decide : 0<1)
        w a natZ unitZ unitZ unitZ
  have hd : pick w 0 (G 1*G 2*M 3*G 1*R 0) = ∑ x ∈ sheets w,(x.2.2.1:ℤ) := by
    simpa only [seq_one,seq_nat (by decide : 0<3),natZ,unitZ,one_mul,mul_one,R,sheets] using
      marks (by decide : 0<1) (by decide : 0<2) (by decide : 0<3) (by decide : 0<1)
        w 0 unitZ unitZ natZ unitZ
  have h := congrArg (pick w 0) hm
  have ht := hc 0
  rw [h0,mul_one] at ht hd
  rw [mul_add,mul_one,map_add,ht,hc,hd] at h
  have hx := mapT w 1 0 (fun x => (x.1:ℤ))
  rw [pos_iff] at hx
  rw [hx] at h
  refine h.trans ?_
  rw [slope,←total_deg,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [prefixDegree,degMark]
  omega

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

def skew (x : Cell) : ℤ := (x.2.2.1:ℤ)-x.2.1
def flipYZ : Cell → Cell := fun (r,y,z,u) => (r,z,y,u)

theorem skew_sum {S : Finset Cell} (h : ∀ x ∈ S, flipYZ x ∈ S) :
    ∑ x ∈ S,skew x = 0 := by
  have hh : (∑ x ∈ S,(x.2.2.1:ℤ)) = ∑ x ∈ S,(x.2.1:ℤ) := by
    refine sum_nbij' flipYZ flipYZ h h ?_ ?_ ?_ <;> rintro ⟨r,y,z,u⟩ _ <;> rfl
  unfold skew
  rw [sum_sub_distrib,hh,sub_self]

theorem flip_cell (n : ℕ) : ∀ x ∈ cells n,flipYZ x ∈ cells n := by
  rintro ⟨r,y,z,u⟩ hx
  rw [cells_mem] at hx
  rw [flipYZ,cells_mem]
  omega

theorem flip_pos (n : ℕ) : ∀ x ∈ pos n,flipYZ x ∈ pos n := by
  rintro ⟨r,y,z,u⟩ hx
  rw [pos,mem_filter] at hx ⊢
  exact ⟨flip_cell n _ hx.1,hx.2⟩

theorem tails_high (hh : 2*e+2*n≤x) :
    tails n e x = ((x:ℤ)-2*e-n)*count n - (slope n - momentN 1 n) := by
  let L := (x:ℤ)-2*e-n
  have ha : (∑ p ∈ cells n,tailA x e p) =
      L*(∑ _ ∈ cells n,(1:ℤ)) - ∑ p ∈ cells n,(p.1:ℤ) +
      (∑ p ∈ cells n,skew p) + ∑ p ∈ cells n,bias p := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [cells_mem] at hp
    simp only [mul_one,L,tailA,skew,bias]
    omega
  have hb : (∑ p ∈ pos n,tailB x e p) =
      L*(∑ _ ∈ pos n,(1:ℤ)) - ∑ p ∈ pos n,(p.1:ℤ) +
      (∑ p ∈ pos n,skew p) - ∑ p ∈ pos n,bias p := by
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl ?_
    rintro ⟨r,y,z,u⟩ hp
    rw [pos,mem_filter,cells_mem] at hp
    simp only [mul_one,L,tailB,skew,bias]
    omega
  rw [tails,ha,hb,bias_shift,skew_sum (flip_cell _),skew_sum (flip_pos _),←r_eq,←count_sum]
  unfold L
  ring

theorem correction_high (hh : 2*k+2*n≤x) :
    (correction n k x:ℤ) =
      (k+1:ℤ)*(((x:ℤ)-k-n)*count n - (slope n - momentN 1 n)) := by
  rw [←tails_eq]
  have he (e : ℕ) (he : e ∈ range (k+1)) :
      tails n e x = origin (x+1) e*count n-((n:ℤ)*count n+slope n-momentN 1 n) := by
    rw [tails_high (by rw [mem_range] at he;omega),origin]
    push_cast
    ring
  rw [sum_congr rfl he,sum_sub_distrib,←sum_mul,origin_sum,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

noncomputable def add3 (k : ℕ) (p : Shape) : Shape := p + Finsupp.single 3 k
noncomputable def sub3 (k : ℕ) (p : Shape) : Shape := p - Finsupp.single 3 k

theorem slot3 (p : Shape) (k : ℕ) : add3 k p 3 = p 3 + k := by
  simp [add3]

theorem add3_degree (p : Shape) (k : ℕ) : (add3 k p).degree = p.degree + k := by
  simp [add3,Finsupp.degree_single]

theorem add3_order (p : Shape) (k : ℕ) : ord (add3 k p) = ord p + 3*k := by
  rw [ord_eq,ord_eq,slot3]
  simp only [add3,Finsupp.add_apply,Finsupp.single_apply]
  norm_num
  omega

theorem sub3_add3 (p : Shape) (k : ℕ) : sub3 k (add3 k p) = p := by
  exact add_tsub_cancel_right _ _

theorem add3_sub3 (p : Shape) (h : k ≤ p 3) : add3 k (sub3 k p) = p := by
  apply tsub_add_cancel_of_le
  intro j
  by_cases hj : j=3
  · subst j
    simpa using h
  · simp [Ne.symm hj]

theorem entries_split (hw : 3*k+n+3=w) (ha : k<a) {M : Type} [AddCommMonoid M]
    (f : Shape → M) :
    ∑ p ∈ Contact.entries a w w,f p = ∑ p ∈ Contact.entries a w k,f p +
      ∑ p ∈ Contact.entries (a-k-1) n n,f (add3 (k+1) p) := by
  have he : (Contact.entries a w w).filter (fun p => p 3 ≤ k) = Contact.entries a w k := by
    ext p
    simp only [mem_filter,entry]
    omega
  rw [←sum_filter_add_sum_filter_not (Contact.entries a w w) (fun p => p 3 ≤ k),he]
  congr 1
  symm
  have hd (p : Shape) (hp : p ∈ (Contact.entries a w w).filter fun p => ¬ p 3 ≤ k) :
      add3 (k+1) (sub3 (k+1) p)=p := add3_sub3 p (by have := (mem_filter.mp hp).2;omega)
  refine sum_nbij' (add3 (k+1)) (sub3 (k+1)) ?_ ?_ (fun _ _ => sub3_add3 ..) hd ?_
  · intro p hp
    simp only [mem_filter,entry,slot3,add3_degree,add3_order] at hp ⊢
    omega
  · intro p hp
    have h := hd p hp
    have ho := add3_order (sub3 (k+1) p) (k+1)
    have he := add3_degree (sub3 (k+1) p) (k+1)
    rw [h] at ho he
    rw [entry]
    rw [mem_filter,entry] at hp
    have hv := ord_eq (sub3 (k+1) p)
    omega
  · intro p _
    rfl

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}

theorem size_int (ha : w≤a) :
    (sizeBox a w:ℤ) = ((a:ℤ)+1)*count w - momentN 1 w := by
  have hh : sizeBox a w+momentN 1 w=(a+1)*count w := by
    rw [size_sheet,←moment_eq (by decide)]
    have he : (a+1)*count w = ∑ _ ∈ sheets w,(a+1) := by
      rw [sum_const,smul_eq_mul,mul_comm]; rfl
    rw [he,←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have := (prefix_le hp).trans ha
    rw [pow_one]
    omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hh

theorem cost_high (ha : 2*w≤a) (hw : 3*k+n+3=w) (hm : m=a+2*w) :
    (cost a w k m:ℤ) = (cost a w w m:ℤ)-cost (a-k-1) n n m +
      (k+1:ℤ)*sizeBox (a-k-1) n := by
  have he : (arg w m a k:ℤ)-k-n = (m:ℤ)-a-1 := by
    unfold arg;omega
  rw [cost_formula ha (by omega) (by omega) hw,middle,
    correction_high (by unfold arg;omega),he,size_int (by omega : n≤a-k-1)]
  rw [show ((a-k-1:ℕ):ℤ)=(a:ℤ)-k-1 by omega]
  ring

theorem columns_high (ha : 2*w≤a) (hw : 3*k+n+3=w) (hd : d*a≤m) :
    (columns a w k d m:ℤ) = (columns a w w d m:ℤ) - columns (a-k-1) n n d m +
      d*(k+1:ℤ)*sizeBox (a-k-1) n := by
  have ht : columns a w w d m + d*(k+1)*sizeBox (a-k-1) n =
      columns a w k d m + columns (a-k-1) n n d m := by
    have hs : d*(k+1)*sizeBox (a-k-1) n =
        ∑ _ ∈ Contact.entries (a-k-1) n n,d*(k+1) := by
      rw [sum_const,smul_eq_mul,mul_comm];rfl
    unfold columns
    rw [entries_split hw (by omega),hs,add_assoc,←sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hb := (entry.mp hp).1
    have hc := (Nat.mul_le_mul_left d (show p.degree + (k+1)≤a by omega)).trans hd
    rw [add3_degree,Nat.mul_add]
    rw [Nat.mul_add] at hc
    omega
  have ht' := congrArg (Nat.cast : ℕ → ℤ) ht
  push_cast at ht'
  omega

theorem balance (ha : 2*w≤a) (hw : 3*k+n+3=w) (hm : m=a+2*w)
    (hf : costFast a w m = m*massFast a w-1*degFast a w)
    (ht : costFast (a-k-1) n m = m*massFast (a-k-1) n-1*degFast (a-k-1) n) :
    cost a w k m ≤ columns a w k 1 m := by
  apply Int.ofNat_le.mp
  rw [cost_high ha hw hm,columns_high ha hw (by omega),
    cost_fast (by omega : w≤a),cost_fast (by omega : n≤a-k-1),hf,ht,
    linear_fast (by omega : w≤a) (by omega),linear_fast (by omega : n≤a-k-1) (by omega)]
  simp only [Nat.cast_one,one_mul]
  exact le_rfl

end Aster71.Trim
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
namespace Aster71.Trim
open Finset Biv Contact
open scoped Classical
variable {a b c d e i j k l m n r s t u w x y z : ℕ}


def price (a w k m : ℕ) : ℤ :=
  let K := k+1
  let n := w-3*K
  (costFast a w m:ℤ) - costFast (a-K) n m +
    K*(((m:ℤ)-K)*momentN 0 n-((n:ℤ)*momentN 0 n-momentN 1 n))

noncomputable def errorFix (a w k m : ℕ) := correction (w-3*(k+1)) k (arg w m a k)

theorem price_eq (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) (ht : 3*w≤2*m+k) :
    (cost a w k m:ℤ) = price a w k m - errorFix a w k m := by
  rw [cost_formula ha hm ht (n:=w-3*(k+1)) (by omega),middle,price,errorFix,
    cost_fast (by omega : w≤a),cost_fast (by omega : w-3*(k+1)≤a-k-1),slope_eq,count_eq]
  simp only [Nat.sub_sub,Nat.cast_add,Nat.cast_one]

def charge (a w k m : ℕ) := error (arg w m a k)

theorem bracket (ha : 2*w≤a) (hw : 3*(k+1)≤w) (hm : 4*w≤3*m) (ht : 3*w≤2*m+k) :
    price a w k m - charge a w k m ≤ (cost a w k m:ℤ) ∧
    (cost a w k m:ℤ) ≤ price a w k m := by
  rw [price_eq ha hw hm ht,charge,errorFix]
  have := correction_le (w-3*(k+1)) k (arg w m a k)
  omega

structure TrimPre where
  a : ℕ
  w : ℕ
  K : ℕ
  n : ℕ
  aSub : ℕ
  Km0 : ℕ
  Km1 : ℕ
  KKn0 : ℕ

def makeTrimPre (a w k : ℕ) : TrimPre :=
  let K := k + 1
  let n := w - 3 * K
  let m0 := momentN 0 n
  ⟨a, w, K, n, a - K, K * m0, K * momentN 1 n, K * ((K + n) * m0)⟩

def trimPiecesPre (p : TrimPre) (m : ℕ) : ℕ × ℕ :=
  match p with
  | ⟨a, w, _, n, aSub, Km0, Km1, KKn0⟩ =>
    (costFast a w m + (m * Km0 + Km1), costFast aSub n m + KKn0)

theorem trimPiecesPre_eq (a w k m : ℕ) :
    ((trimPiecesPre (makeTrimPre a w k) m).1 : ℤ) -
    (trimPiecesPre (makeTrimPre a w k) m).2 = price a w k m := by
  simp only [trimPiecesPre, makeTrimPre, price]
  push_cast
  ring

def pass (a w k m : ℕ) : Bool :=
  Nat.ble (2*w) a && Nat.ble (3*(k+1)) w && Nat.ble (4*w) (3*m) && Nat.ble (3*w) (2*m+k)

def testFee (a w k b m e δ j : ℕ) : Bool :=
  let v := m-e*j
  let z := m-(e+1)*j
  pass a w k v && pass (a-b) (w-6) (k-2) z &&
    match trimPiecesPre (makeTrimPre a w k) v, trimPiecesPre (makeTrimPre (a-b) (w-6) (k-2)) z with
    | (f1, f2), (g1, g2) =>
      Nat.ble (f1 + g2 + charge (a-b) (w-6) (k-2) z) (g1 + f2 + δ)

theorem checked_price (h : pass a w k m = true) :
    price a w k m - charge a w k m ≤ (cost a w k m:ℤ) ∧
    (cost a w k m:ℤ) ≤ price a w k m := by
  simp only [pass, Bool.and_eq_true, Nat.ble_eq] at h
  exact bracket h.1.1.1 h.1.1.2 h.1.2 h.2

theorem checked_fee {δ : ℕ} (h : testFee a w k b m e δ j = true) :
    cost a w k (m-e*j) ≤ δ + cost (a-b) (w-6) (k-2) (m-(e+1)*j) := by
  unfold testFee at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := (checked_price h.1.1).2
  have h2 := (checked_price h.1.2).1
  have hle : (trimPiecesPre (makeTrimPre a w k) (m-e*j)).1 +
      (trimPiecesPre (makeTrimPre (a-b) (w-6) (k-2)) (m-(e+1)*j)).2 +
      charge (a-b) (w-6) (k-2) (m-(e+1)*j) ≤
      (trimPiecesPre (makeTrimPre (a-b) (w-6) (k-2)) (m-(e+1)*j)).1 +
      (trimPiecesPre (makeTrimPre a w k) (m-e*j)).2 + δ := Nat.ble_eq.mp h.2
  have hf := trimPiecesPre_eq a w k (m-e*j)
  have hg := trimPiecesPre_eq (a-b) (w-6) (k-2) (m-(e+1)*j)
  omega

end Aster71.Trim
end
