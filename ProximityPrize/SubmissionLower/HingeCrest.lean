import ProximityPrize.SubmissionLower.HingeStack
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section HingeCrest
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset
variable {a w p m k P R C d t n : ℕ}

def units (a m P b : ℕ) :=
  ∑ i ∈ range (a-b-P+1), (m-(i+b+P))

def ridge (a m P R : ℕ) :=
  ∑ b ∈ range (R+1),units a m P b

theorem ridge_eq (a m P R : ℕ) :
    ridge a m P R = ∑ t ∈ range (R+1),units a m P (R-t) := by
  unfold ridge
  refine sum_nbij' (fun b => R-b) (fun t => R-t) ?_ ?_ ?_ ?_ ?_
  · intro b _;rw [mem_range];omega
  · intro t _;rw [mem_range];omega
  · intro b hb;rw [mem_range] at hb;omega
  · intro t ht;rw [mem_range] at ht;omega
  · intro b hb;rw [mem_range] at hb;rw [show R-(R-b)=b by omega]

theorem high_head (hp : R≤P) (ha : P+2*R≤a) (hm : a+2*R≤m) (ht : t≤R) :
    head a m P R t = units a m P (R-t) +
      (a-(R-t)-P+1)*(P+R-2*t) + triangle t := by
  have hz : 2*t≤P+R := by omega
  have h₁ := sum_triangle t (a-(R-t)-P+1)
  rw [show t-(a-(R-t)-P+1)=0 by omega, show triangle 0=0 by simp [triangle],Nat.add_zero] at h₁
  rw [←h₁]
  have h₂ : (a-(R-t)-P+1)*(P+R-2*t) =
      ∑ _i ∈ range (a-(R-t)-P+1),(P+R-2*t) := by simp
  rw [h₂,head,units,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi;omega

def spread (a P R d t : ℤ) :=
  2*(a+1-P-R+t)*(P+R-2*t)+t*(t+1)-2*(P-d+R-t)*(a+1-P-t)

theorem high_row (hc : R≤C) (ha : 2*(2*C+R+3*d)≤a)
    (hm : a+2*(2*C+R+3*d)≤m) (ht : t≤R) :
    2*((head a m (C+d) R t:ℤ) - units a m (C+d) (R-t) -
      (∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t : ℕ)) =
      spread a (C+d:ℕ) R d t := by
  have hb : (∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t) =
      (C+R-t)*(a+1-(C+d)-t) := by
    have h := sum_congr (s₁:=range (C+R-t)) (s₂:=range (C+R-t)) rfl
      (f:=fun i => payout a m (C+d) R (i+1) t)
      (g:=fun _ => a+1-(C+d)-t) (by
        intro i hi;rw [mem_range] at hi;unfold payout;omega)
    rw [h,sum_const,card_range,smul_eq_mul]
  have hu : 2*(triangle t:ℤ) = (t:ℤ)*(t+1) := by exact_mod_cast triangle_twice t
  rw [hb,high_head (by omega) (by omega) (by omega) ht,spread]
  push_cast [Nat.cast_sub (show R≥t by omega),Nat.cast_sub (show t≤C+R by omega),
    Nat.cast_sub (show C+d≤a+1 by omega),Nat.cast_sub (show R-t≤a by omega),
    Nat.cast_sub (show C+d≤a-(R-t) by omega),Nat.cast_sub (show 2*t≤C+d+R by omega),
    Nat.cast_sub (show t≤a+1-(C+d) by omega)]
  linear_combination hu

def piece (a P R d n : ℤ) :=
  n*(-6*P*R-6*P*d+9*P*n-9*P-6*R^2+12*R*n-12*R+6*a*d-3*a*n+3*a-3*d*n+9*d-5*n^2+6*n-1)

def strip (a P R d : ℤ) :=
  (R+1)*(3*P*R-6*P*d+R^2-3*R*a-3*R*d-4*R+6*a*d+6*d)

theorem spread_sum (a P R d n : ℕ) :
    3*(∑ t ∈ range n, spread a P R d t) = piece a P R d n := by
  induction n with
  | zero => simp [piece]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold spread piece;ring

theorem high_change (hc : 2≤C) (hr : R≤k) (he : k≤C)
    (ha : 2*(2*C+R+3*d)≤a) (hm : a+2*(2*C+R+3*d)≤m) :
    6*((total a m C R k d:ℤ)-total a m (C-1) (R+2) k d - ridge a m (C+d) R) =
      strip a (C+d:ℕ) R d := by
  have h := total_step hc hr he ha (by omega : 3*(2*C+R+3*d)≤2*m)
  rw [before_formula hr he,origin_total] at h
  have hs := spread_sum a (C+d) R d (R+1)
  have hs' : piece a (C+d:ℕ) R d (R+1:ℕ)=strip a (C+d:ℕ) R d := by
    rw [Nat.cast_add (m:=R),Nat.cast_one];unfold piece strip;ring
  rw [hs'] at hs
  have ht : 2*((∑ t ∈ range (R+1),head a m (C+d) R t : ℕ) -
      (ridge a m (C+d) R:ℤ) - (countAt a m C R d:ℤ)) =
      ∑ t ∈ range (R+1),spread a (C+d:ℕ) R d t := by
    rw [ridge_eq,countAt]
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t th => ?_
    rw [mem_range] at th
    simpa only [Nat.cast_sum] using high_row (hr.trans he) ha hm (t:=t) (by omega)
  unfold countAt at ht
  omega
end Aster71.Hinge
end HingeCrest

section HingePool
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Aster71.Hinge
open Finset Contact Koala73.Geometry Koala73.Geometry.Halyard71 Koala73.Loom Koala73.Pivot7101
open scoped Classical
variable {a w k p m d c b i R P : ℕ} {x : Shape}

noncomputable def pool (a w k p : ℕ) := (Contact.entries a w k).filter fun x => x 2+x 3≤p

theorem inside : x ∈ pool a w k p ↔ x.degree≤a ∧ ord x≤w ∧ x 3≤k ∧ x 2+x 3≤p := by
  rw [pool,mem_filter,entry];tauto

theorem pool_full (a w k : ℕ) : pool a w k (w/2) = Contact.entries a w k := by
  ext x; rw [inside,entry,ord_eq];omega

noncomputable def charge (w k p m : ℕ) (x : Shape) :=
  Tickets.Joint.fee w k p m (x 0) (x 1) (x 2) (x 3)

theorem bill_eq (hk : 3*k≤w) (a p m : ℕ) :
    bill a w k p m = ∑ x ∈ pool a w k p, charge w k p m x := by
  let g := fun b c d => if c+d≤p then
    ∑ i ∈ range (a+1-(b+c+d)),Tickets.Joint.fee w k p m i b c d else 0
  have h : Contact.rows w k g = ∑ x ∈ pool a w k p, charge w k p m x := by
    rw [pool,sum_filter]
    refine Contact.rows_eq fun b c d _ _ => ?_
    have he : ∀ i, vec i b c d 2+vec i b c d 3=c+d := fun _ => rfl
    simp only [g,he]
    by_cases ht : c+d≤p
    · simp only [ht,ite_true]; rfl
    · simp only [ht,ite_false,sum_const_zero]
  rw [←h]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hf : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext d;rw [mem_filter,mem_range,mem_range];omega
  rw [hf,bill]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  simp only [g]
  split <;> simp_all only [ite_true,ite_false,sum_const_zero]

noncomputable def band (a P R : ℕ) (f : Shape → ℕ) :=
  ∑ d ∈ range (R+1), ∑ b ∈ range (R-d+1), ∑ i ∈ range (a-b-P+1),
    f (vec i b (P-d) d)

theorem pool_step (hw : w=2*P+R) (ha : w≤a) (hr : R≤k) (hk : 3*k≤w ∧ k<P) (f : Shape → ℕ) :
    (∑ x ∈ pool a w k P,f x) =
      (∑ x ∈ pool a w k (P-1), f x) + band a P R f := by
  let s := (Contact.entries a w k).filter fun x => x 2+x 3=P
  have hs : pool a w k P=pool a w k (P-1) ∪ s := by
    ext x
    by_cases hx : x ∈ Contact.entries a w k <;> simp only [s,mem_filter,mem_union,pool,hx,true_and,false_and,or_self] <;> omega
  have hd : Disjoint (pool a w k (P-1)) s := by
    rw [disjoint_left]
    intro x hx hy
    have hx' := (inside.mp hx).2.2.2
    have hy' := (mem_filter.mp hy).2
    omega
  rw [hs,sum_union hd]
  congr 1
  let g := fun b c d => if c+d=P then ∑ i ∈ range (a+1-(b+c+d)), f (vec i b c d) else 0
  have h : Contact.rows w k g = ∑ x ∈ s,f x := by
    rw [show s=(Contact.entries a w k).filter (fun x => x 2+x 3=P) from rfl,sum_filter]
    refine Contact.rows_eq fun b c d _ _ => ?_
    have he : ∀ i, vec i b c d 2+vec i b c d 3=c+d := fun _ => rfl
    simp only [g,he]
    split <;> simp_all only [ite_true,ite_false,sum_const_zero]
  rw [←h]
  simp only [Contact.rows,loop_eq,←sum_filter]
  have hf : (range (w/3+1)).filter (fun d => d≤k)=range (k+1) := by
    ext d;rw [mem_filter,mem_range,mem_range];omega
  rw [hf,band]
  let F := fun d => ∑ c ∈ range ((w-3*d)/2+1),∑ b ∈ range (w-3*d-2*c+1),g b c d
  have hh : (∑ d ∈ range (R+1),F d) = ∑ d ∈ range (k+1),F d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd' he
    rw [mem_range] at hd'
    simp only [mem_range] at he
    refine sum_eq_zero fun c hc => sum_eq_zero fun b _ => ?_
    rw [mem_range] at hc
    exact if_neg (by omega : ¬ c+d=P)
  rw [←hh]
  refine sum_congr rfl fun d hd' => ?_
  rw [mem_range] at hd'
  unfold F
  rw [sum_eq_single_of_mem (P-d) (mem_range.mpr (by omega)) (by
    intro c _ hc
    exact sum_eq_zero fun b _ => if_neg (by omega : ¬ c+d=P))]
  rw [show w-3*d-2*(P-d)=R-d by omega]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_range] at hb
  simp only [g,if_pos (by omega : P-d+d=P),show a+1-(b+(P-d)+d)=a-b-P+1 by omega]

noncomputable def space (a w k p e n : ℕ) := ∑ x ∈ pool a w k p, (n-e*x.degree)

theorem space_step (hw : w=2*P+R) (ha : w≤a) (hr : R≤k) (hk : 3*k≤w ∧ k<P) (m : ℕ) :
    space a w k P 1 m = space a w k (P-1) 1 m +
      ∑ d ∈ range (R+1),ridge a m P (R-d) := by
  rw [space,space,pool_step hw ha hr hk,band]
  refine congrArg (_+·) (sum_congr rfl fun d hd =>
    sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_)
  rw [mem_range] at hd
  rw [one_mul,deg_eq]
  change m-(i+b+(P-d)+d) = m-(i+b+P)
  omega
end Aster71.Hinge
end HingePool

section HingeBalance
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Aster71.Hinge
open Finset Contact
variable {a w p m k P R C d t n : ℕ}

def primitive (a P R n : ℤ) :=
  n*(-n+R+1)*(-n+R+2)*(3*P-3*a-n+R-3)

theorem strip_sum (hn : n≤R+1) (a P : ℕ) :
    ∑ d ∈ range n, strip a P (R-d:ℕ) d = primitive a P R n := by
  induction n with
  | zero => simp [primitive]
  | succ n ih =>
    rw [sum_range_succ,ih (by omega),Nat.cast_sub (by omega : n≤R),Nat.cast_succ]
    unfold primitive strip;ring

theorem strip_zero (R a P : ℕ) :
    ∑ d ∈ range (R+1), strip a P (R-d:ℕ) d = 0 := by
  rw [strip_sum le_rfl,Nat.cast_add,Nat.cast_one]
  unfold primitive;ring

theorem high_d (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤k) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P))
    (hd : d≤R) :
    6*((face a w k P m d:ℤ)-face a w k (P-1) m d - ridge a m P (R-d)) =
      strip a P (R-d:ℕ) d := by
  have h := high_change (C:=P-d) (R:=R-d) (k:=k-d) (d:=d) (a:=a) (m:=m)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf := face_eq (C:=P-d) (R:=R-d) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  have hg := face_eq (C:=P-d-1) (R:=R-d+2) (d:=d) (w:=w) (a:=a) (by omega) (by omega) k m
  rw [Nat.sub_add_cancel (by omega : d≤P)] at h hf
  rw [show P-d-1+d=P-1 by omega] at hg
  rw [hf,hg,h]

theorem high_p (hw : w=2*P+R) (ha : 2*w≤a) (hm : a+2*w≤m) (hr : R≤k) (hk : (3*k≤w ∧ k+2≤P ∧ 2*R≤P ∧ R+2≤P)) :
    bill a w k P m = bill a w k (P-1) m + ∑ d ∈ range (R+1),ridge a m P (R-d) := by
  let g := fun d => (face a w k P m d:ℤ) - face a w k (P-1) m d
  have hs : (∑ d ∈ range (R+1),g d) = ∑ d ∈ range (k+1),g d := by
    refine sum_subset (range_mono (by omega)) ?_
    intro d hd he
    simp only [mem_range] at hd he
    unfold g
    rw [unrestricted (by omega) (by omega),unrestricted (by omega) (by omega),sub_self]
  have hu : (bill a w k P m:ℤ)-bill a w k (P-1) m = ∑ d ∈ range (R+1),g d := by
    rw [hs,bill,bill,Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib]
  have hv : 6*((bill a w k P m:ℤ)-bill a w k (P-1) m -
      (∑ d ∈ range (R+1),ridge a m P (R-d) : ℕ))=0 := by
    rw [hu,Nat.cast_sum,←sum_sub_distrib,mul_sum,←strip_zero R a P]
    exact sum_congr rfl fun d hd => high_d hw ha hm hr hk (Nat.le_of_lt_succ (mem_range.mp hd))
  omega

theorem balanced (ha : 2*w≤a) (hm : a+2*w≤m) (hk : (3*k≤w ∧ k+2≤p ∧ 2*w≤5*p+4))
    (hp : 2*p≤w) (hr : w≤2*p+k) (h : cost a w k m ≤ columns a w k 1 m) :
    bill a w k p m ≤ space a w k p 1 m := by
  have aux : ∀ n, p≤n → 2*n≤w →
      (bill a w k n m≤space a w k n 1 m ↔ bill a w k p m≤space a w k p 1 m) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ n hn ih =>
      intro he
      have hw : w=2*(n+1)+(w-2*(n+1)) := by omega
      have h₁ := high_p (k:=k) hw ha hm (by omega) (by exact ⟨by omega,by omega,by omega,by omega⟩)
      have h₂ := space_step (a:=a) (k:=k) hw (by omega) (by omega) (by omega) m
      rw [h₁,h₂,Nat.add_le_add_iff_right,Nat.add_sub_cancel]
      exact ih (by omega)
  apply (aux (w/2) (by omega) (by omega)).mp
  rw [last_bill (by omega),space,pool_full]
  exact h

end Aster71.Hinge
end HingeBalance
