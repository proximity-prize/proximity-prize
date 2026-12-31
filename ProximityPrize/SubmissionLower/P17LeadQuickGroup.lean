import ProximityPrize.SubmissionLower.P17LeadBoundGroup

section PartP16LeadQuick
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000
set_option Elab.async false
noncomputable section
namespace Pine71.Swell
open Finset
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

namespace FastRow
def pos (n a b c d e : ℕ) :=
  n*(120*a+(n-1)*(60*b+(n-2)*(20*(c+a)+(n-3)*(5*(d+3*b)+(n-4)*(e+6*c+a)))))

def neg (n a b c d e : ℕ) :=
  n*(n-1)*(60*a+(n-2)*(40*b+(n-3)*(5*(3*c+a)+(n-4)*(4*d+4*b))))

def delta (n a b c d e : ℕ) : ℤ :=
  (pos n a b c d e : ℤ) - neg n a b c d e

theorem delta_eq (n a b c d e : ℕ) :
    delta n a b c d e = newtonSum n a b c d e := by
  unfold delta pos neg newtonSum
  by_cases hn : n<4
  · interval_cases n <;> norm_num <;> ring
  push_cast [Nat.cast_sub (show 4≤n by omega), Nat.cast_sub (show 3≤n by omega),
    Nat.cast_sub (show 2≤n by omega), Nat.cast_sub (show 1≤n by omega)]
  ring

def grid (f : ℕ → ℕ) (h i j A B : ℕ) :=
  let v := fun t => f t*(A+B*t)
  iSum (fun r => let t := i+r
                 delta (many (j-i) h r) (v t) (v (t+h)) (v (t+2*h)) (v (t+3*h)) (v (t+4*h))) h

theorem grid_eq {f : ℕ → ℕ} {F : ℕ → ℤ} (hf : ∀ t,(f t:ℤ)=F t) (h i j A B : ℕ) :
    grid f h i j A B = gridSum F h i j A B := by
  unfold grid gridSum
  dsimp only
  apply congrArg (fun u => iSum u h)
  funext r
  rw [delta_eq]
  unfold quadrature
  simp only [Nat.cast_mul,Nat.cast_add,hf,mul_zero,add_zero,mul_one,one_mul,zero_mul,Nat.cast_one,Nat.cast_zero,mul_comm h]

end FastRow
namespace RowPlan
variable {P : RowPlan} {g f : ℕ → ℕ} {A B : ℤ} {ks : List ℕ}
def light (P : RowPlan) (f : ℕ → ℕ) (i j : ℕ) (A B : ℤ) (d : ℕ) :=
  if 0≤A ∧ 0≤B then (FastRow.grid f P.stride i j A.toNat B.toNat).toNat / (720*d)
  else P.leaf i j A B d

theorem light_eq (hf : ∀ t,(f t:ℤ)=P.eval t) (i j : ℕ) (A B : ℤ) (d : ℕ) :
    P.light f i j A B d = P.leaf i j A B d := by
  unfold light
  split
  next h => rw [FastRow.grid_eq hf,Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2]; rfl
  rfl

def compact (P : RowPlan) (f : ℕ → ℕ) (j : ℕ) (A B : ℤ) (d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] => if i=j then some 0 else if P.valid i j then some (P.light f i j A B d) else none
  | i, k::ks =>
    if i=j then some 0 else
    if P.valid i j then some (P.light f i j A B d) else
    if i<k ∧ k<j then
      if P.valid i k then (P.compact f j A B d k ks).map (P.light f i k A B d + ·) else none
    else P.compact f j A B d i ks


theorem compact_eq (hf : ∀ t,(f t:ℤ)=P.eval t) (j : ℕ) (A B : ℤ) (d i : ℕ) (ks : List ℕ) :
    P.compact f j A B d i ks = P.splitSum j A B d i ks := by
  induction ks generalizing i <;> simp only [compact,splitSum,light_eq hf, *]

def short (P : RowPlan) (f : ℕ → ℕ) (s t x : ℕ) := P.compact f t x 0 1 s P.breaks
def slope (P : RowPlan) (f : ℕ → ℕ) (s t q d i x j y : ℕ) :=
  let a := min t (max s ((i*d+q-1)/q))
  let den := (j-i)*d
  let b := y-x
  add (P.short f s a x) (P.compact f t ((x:ℤ)*den-(i:ℤ)*d*b) (q*b) den a P.breaks)
def march (P : RowPlan) (f : ℕ → ℕ) (w u q s i x : ℕ) : List Node → Option ℕ
  | [] => P.short f s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (stop w u q j)
    if i<j then add (P.slope f s r q (6*radius u) i x j y) (P.march f w u q r j y xs) else none

theorem march_eq (hf : ∀ t,(f t:ℤ)=P.eval t) (w u q s i x : ℕ) (xs : List Node) :
    P.march f w u q s i x xs = P.scaled w u q s i x xs := by
  induction xs generalizing s i x with
  | nil => simp only [march,short,scaled,constantSum,compact_eq hf]
  | cons h xs ih =>
    cases h
    simp only [march,scaled,slope,short,ramp,constantSum,compact_eq hf,ih]

end RowPlan
end Pine71.Swell
end
end PartP16LeadQuick

section PartP16LeadRill
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option Elab.async false
noncomputable section
namespace Pine71.Swell
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {xs : List Node}

def rowN (a w q t : ℕ) : ℕ :=
  if q ≤ t then
    let z := t-q
    3*((w+1-z)*num z*(2*a+1+z%2+num z-w))
  else 0

theorem rowN_eq (a w q t : ℕ) : (rowN a w q t:ℤ)=plainEval a w q t := by
  unfold rowN plainEval
  split <;> simp

def tailN (a w z q t : ℕ) :=
  rowN a w q t - rowN (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) t

theorem tailN_eq (ha : Clipped.Fits a w z) (q t : ℕ) :
    (tailN a w z q t:ℤ)=rillEval a w z q t := by
  have hh : 0≤rillEval a w z q t := by rw [rillEval_eq ha];positivity
  rw [rillEval,←rowN_eq,←rowN_eq] at hh ⊢
  unfold tailN
  omega

def rillN (a w z b u r q t : ℕ) :=
  tailN a w z 0 t - tailN (a-b) (w-u) (z-r) q t

theorem rillN_eq (ha : Clipped.Fits a w z) (ht : Clipped.Fits (a-b) (w-u) (z-r))
    (hu : q ≤ u) (hr : 1 ≤ r) (hz : r ≤ z)
    (hd : u ≤ 2*b) (hu' : u ≤ w) (hb : b ≤ a) (hq : 3 ≤ q) (t : ℕ) :
    (rillN a w z b u r q t:ℤ)=(rillPlan a w z b u r q).eval t := by
  have hh : 0 ≤ (rillPlan a w z b u r q).eval t := by
    rw [(rillPlan_sound ha ht hu hr hz hd hu' hb hq).clear];positivity
  simp only [rillPlan,←tailN_eq ha,←tailN_eq ht,rillN] at hh ⊢
  omega

def rapidRill (a w z b u r q i x c : ℕ) (xs : List Node) :=
  match (rillPlan a w z b u r q).march (rillN a w z b u r q) w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem fastStreamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rapidRill a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  refine streamCard h ha ht ok ?_
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  intro q hq hu
  have hk := hc q hq hu
  rw [rapidRill, RowPlan.march_eq (rillN_eq (fits_sound ha) (fits_sound ht)
    (le_min_iff.mp hu).1 hr hz hd hu' hb hq)] at hk
  exact hk
end Pine71.Swell
end
end PartP16LeadRill
