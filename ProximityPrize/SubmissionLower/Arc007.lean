import ProximityPrize.SubmissionLower.Arc005
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum

set_option linter.all false
set_option Elab.async false

section UnitArc007
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterBiv71 -/
section
/-! Two formal variables for width and local precision. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

abbrev Series := PowerSeries (PowerSeries ℤ)
def pick (i j : ℕ) : Series →+ ℤ :=
  (PowerSeries.coeff (R:=ℤ) j).toAddMonoidHom.comp
    (PowerSeries.coeff (R:=PowerSeries ℤ) i).toAddMonoidHom

theorem separate {A B : Series} (h : ∀ i j,pick i j A = pick i j B) : A=B :=
  PowerSeries.ext fun i => PowerSeries.ext fun j => h i j

def build (f : ℕ → ℕ → ℤ) : Series := PowerSeries.mk fun i => PowerSeries.mk (f i)

theorem pick_build (i j : ℕ) (f : ℕ → ℕ → ℤ) : pick i j (build f) = f i j := by
  simp [build,pick]

theorem pick_one (i j : ℕ) : pick i j 1 = if i=0 ∧ j=0 then 1 else 0 := by
  simp only [pick,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
    PowerSeries.coeff_one]
  split_ifs <;> simp_all [PowerSeries.coeff_one]

def rune (i j : ℕ) : Series :=
  (PowerSeries.X:Series)^i * PowerSeries.C ((PowerSeries.X:PowerSeries ℤ)^j)

@[simp] theorem rune_zero : rune 0 0 = 1 := by simp [rune]

theorem rune_mul (i j n m : ℕ) :
    rune i j*rune n m = rune (i+n) (j+m) := by
  simp only [rune,pow_add,map_mul]
  ring

theorem rune_pow (i j n : ℕ) : rune i j ^ n = rune (i*n) (j*n) := by
  simp only [rune,mul_pow,map_pow,pow_mul]

theorem pick_mul (i j n m : ℕ) (A : Series) :
    pick n m (rune i j * A) = if i≤n ∧ j≤m then pick (n-i) (m-j) A else 0 := by
  change PowerSeries.coeff m (PowerSeries.coeff n (rune i j*A)) = _
  rw [rune,mul_assoc,PowerSeries.coeff_X_pow_mul']
  split
  · rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
    split_ifs <;> first | rfl | omega
  rw [map_zero,if_neg (by omega)]

theorem pick_rune (i j n m : ℕ) :
    pick n m (rune i j) = if i=n ∧ j=m then 1 else 0 := by
  rw [←mul_one (rune i j),pick_mul,pick_one]
  split_ifs <;> first | rfl | omega

theorem pick_int (i j : ℕ) (x : ℤ) (A : Series) :
    pick i j (x*A) = x*pick i j A := by
  change PowerSeries.coeff j (PowerSeries.coeff i ((x:Series)*A)) = _
  rw [PowerSeries.coeff_intCast_mul,PowerSeries.coeff_intCast_mul]
  rfl

end Aster71.Biv
end
end

/- AsterDigits71 -/
section
/-! Vanishing at a base larger than the coefficient mass implies every linear interpretation vanishes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {ι : Type}

theorem digit_zero (S : Finset ι) (f : ι → ℕ) (v : ι → ℤ) (V : ℕ → Series)
    (hh : ∀ x ∈ S,f x < n)
    (hw : ∑ x ∈ S,(v x).natAbs < b)
    (hz : ∑ x ∈ S,v x * (b:ℤ)^f x = 0) :
    ∑ x ∈ S,(v x:Series)*V (f x)=0 := by
  induction n generalizing S f V with
  | zero =>
    exact sum_eq_zero fun x hx => (Nat.not_lt_zero _ (hh x hx)).elim
  | succ n ih =>
    let A := S.filter fun x => f x=0
    let B := S.filter fun x => ¬f x=0
    have hs {G : Type} [AddCommMonoid G] (g : ι → G) :
        ∑ x ∈ S,g x = (∑ x ∈ A,g x) + ∑ x ∈ B,g x :=
      (sum_filter_add_sum_filter_not _ (fun x => f x=0) _).symm
    have hw' := hw
    rw [hs] at hw'
    have he : ∑ x ∈ A,v x*(b:ℤ)^f x = ∑ x ∈ A,v x := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2,pow_zero,mul_one]
    have hn : ∑ x ∈ B,v x*(b:ℤ)^f x =
        (∑ x ∈ B,v x*(b:ℤ)^(f x-1)) * b := by
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [mul_assoc,←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)]
    rw [hs,he,hn] at hz
    have ha : ∑ x ∈ A,v x = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(b:ℤ))
      · rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      exact lt_of_le_of_lt (Int.natAbs_sum_le A v) (show ∑ x ∈ A,(v x).natAbs < b by omega)
    rw [ha,zero_add,mul_eq_zero] at hz
    have hb := hz.resolve_right (by omega)
    have ha' : ∑ x ∈ A,(v x:Series)*V (f x) = 0 := by
      calc
        _ = ((∑ x ∈ A,v x:ℤ):Series)*V 0 := by
          rw [Int.cast_sum,sum_mul]
          refine sum_congr rfl fun x hx => ?_
          rw [(mem_filter.mp hx).2]
        _ = 0 := by rw [ha,Int.cast_zero,zero_mul]
    rw [hs,ha',zero_add]
    have hb' := ih B (fun x => f x-1) (fun t => V (t+1))
      (fun x hx => by
        obtain ⟨hs,hf⟩ := mem_filter.mp hx
        have := hh x hs
        omega) (by omega) hb
    apply Eq.trans _ hb'
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)]

end Aster71.Biv
end
end

/- AsterSeal71 -/
section
/-! Pack two-variable polynomials into integers with explicit width and mass bounds. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Seal where
  p : ℕ
  q : ℕ
  deg : ℕ
  weight : ℕ

def radix : ℕ := 2^48
def mark (i j : ℕ) := i+80*j
def Seal.code (s : Seal) : ℤ := (s.p:ℤ)-s.q
def Seal.atom (i j p q : ℕ) : Seal :=
  ⟨p*radix^mark i j,q*radix^mark i j,i,p+q⟩
def Seal.add (s t : Seal) : Seal :=
  ⟨s.p+t.p,s.q+t.q,max s.deg t.deg,s.weight+t.weight⟩
def Seal.mul (s t : Seal) : Seal :=
  ⟨s.p*t.p+s.q*t.q,s.p*t.q+s.q*t.p,s.deg+t.deg,s.weight*t.weight⟩
def Seal.neg (s : Seal) : Seal := ⟨s.q,s.p,s.deg,s.weight⟩
def Seal.good (s : Seal) : Bool := s.p==s.q && s.deg<80 && s.weight<radix

def Models (s : Seal) (A : Series) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → ℤ) (f g : ι → ℕ),
    (∀ x,f x ≤ s.deg) ∧ (∑ x,(v x).natAbs ≤ s.weight) ∧
    (∑ x,v x*(radix:ℤ)^mark (f x) (g x) = s.code) ∧
    (∑ x,(v x:Series)*rune (f x) (g x) = A)

theorem Models.sound {s : Seal} {A : Series} (h : Models s A) (hs : s.good=true) : A=0 := by
  obtain ⟨ι,I,v,f,g,hd,hw,hv,ha⟩ := h
  let : Fintype ι := I
  simp only [Seal.good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
  obtain ⟨⟨hp,hd'⟩,hw'⟩ := hs
  rw [Seal.code,hp,sub_self] at hv
  let e (x : ι) := mark (f x) (g x)
  let V (n : ℕ) := rune (n%80) (n/80)
  have hh (x : ι) (_ : x ∈ univ) : e x < univ.sup e + 1 :=
    Nat.lt_succ_of_le (le_sup (f:=e) (mem_univ x))
  have ht := digit_zero univ e v V hh (hw.trans_lt hw') hv
  rw [←ha]
  apply Eq.trans _ ht
  refine sum_congr rfl fun x _ => ?_
  have := hd x
  simp only [V,e,mark,show (f x+80*g x)%80=f x by omega,show (f x+80*g x)/80=g x by omega]

theorem Models.atom (i j p q : ℕ) :
    Models (Seal.atom i j p q) (((p:Series)-q)*rune i j) := by
  refine ⟨Unit,inferInstance,fun _ => (p:ℤ)-q,fun _ => i,fun _ => j,fun _ => le_rfl,?_,?_,?_⟩
  · simp only [Fintype.sum_unique,Seal.atom];omega
  · simp only [Fintype.sum_unique,Seal.atom,Seal.code,Nat.cast_mul,Nat.cast_pow]
    ring
  simp

end Aster71.Biv
end
end

/- AsterSealOps71 -/
section
/-! Addition, negation and multiplication preserve the numerical certificate. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {x y : Seal} {A B : Series}

theorem Models.add (h : Models x A) (k : Models y B) : Models (x.add y) (A+B) := by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩ := h
  obtain ⟨J,_,b,p,q,hb,wb,cb,eb⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim f p,Sum.elim g q,?_,?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact le_max_of_le_left (ha i)
    | inr i => exact le_max_of_le_right (hb i)
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add wa wb
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ca,cb,Seal.code,Seal.add,
      Nat.cast_add]
    ring
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ea,eb]

theorem Models.neg (h : Models x A) : Models x.neg (-A) := by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩ := h
  refine ⟨I,inferInstance,fun i => -a i,f,g,ha,?_,?_,?_⟩
  · simpa only [Int.natAbs_neg,Seal.neg] using wa
  · simp only [neg_mul,sum_neg_distrib,ca,Seal.code,Seal.neg]
    ring
  simp only [Int.cast_neg,neg_mul,sum_neg_distrib,ea]

theorem Models.mul (h : Models x A) (k : Models y B) : Models (x.mul y) (A*B) := by
  obtain ⟨I,_,a,f,g,ha,wa,ca,ea⟩ := h
  obtain ⟨J,_,b,p,q,hb,wb,cb,eb⟩ := k
  refine ⟨I × J,inferInstance,fun z => a z.1*b z.2,fun z => f z.1+p z.2,fun z => g z.1+q z.2,
    fun _ => Nat.add_le_add (ha _) (hb _),?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,Int.natAbs_mul,←mul_sum,←sum_mul]
    exact Nat.mul_le_mul wa wb
  · have hp : (x.mul y).code=x.code*y.code := by
      simp only [Seal.mul,Seal.code,Nat.cast_add,Nat.cast_mul]
      ring
    rw [hp,←ca,←cb,sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show mark (f i+p j) (g i+q j)=mark (f i) (g i)+mark (p j) (q j) by unfold mark;omega,
      pow_add]
    ring
  rw [←ea,←eb,sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul,←rune_mul]
  ring

end Aster71.Biv
end
end

/- AsterStamp71 -/
section
/-! Polynomial arithmetic whose evaluated certificate is sound in the power series ring. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Stamp where
  sigil : Seal
  val : Series
  checked : Models sigil val

namespace Stamp
def raw (i j p q : ℕ) : Stamp := ⟨_,_,Models.atom i j p q⟩
def lone (i j : ℕ) : Stamp :=
  ⟨Seal.atom i j 1 0,rune i j,by simpa using Models.atom i j 1 0⟩
def zero : Stamp :=
  ⟨Seal.atom 0 0 0 0,0,by simpa using Models.atom 0 0 0 0⟩
def one : Stamp :=
  ⟨Seal.atom 0 0 1 0,1,by simpa using Models.atom 0 0 1 0⟩
def add (x y : Stamp) : Stamp := ⟨_,_,x.checked.add y.checked⟩
def mul (x y : Stamp) : Stamp := ⟨_,_,x.checked.mul y.checked⟩
def neg (x : Stamp) : Stamp := ⟨_,_,x.checked.neg⟩
def sub (x y : Stamp) : Stamp := x.add y.neg
def pow (x : Stamp) : ℕ → Stamp
  | 0 => one
  | n+1 => (x.pow n).mul x

@[simp] theorem val_raw (i j p q : ℕ) :
    (raw i j p q).val=((p:Series)-q)*rune i j := rfl
@[simp] theorem val_lone (i j : ℕ) : (lone i j).val=rune i j := rfl
@[simp] theorem val_zero : zero.val=0 := rfl
@[simp] theorem val_one : one.val=1 := rfl
@[simp] theorem val_add (x y : Stamp) : (x.add y).val=x.val+y.val := rfl
@[simp] theorem val_mul (x y : Stamp) : (x.mul y).val=x.val*y.val := rfl
@[simp] theorem val_neg (x : Stamp) : x.neg.val= -x.val := rfl
@[simp] theorem val_sub (x y : Stamp) : (x.sub y).val=x.val-y.val := by
  rw [sub,val_add,val_neg,sub_eq_add_neg]

@[simp] theorem val_pow (x : Stamp) (n : ℕ) : (x.pow n).val=x.val^n := by
  induction n with
  | zero => rw [pow,val_one,pow_zero]
  | succ n ih => rw [pow,val_mul,ih,pow_succ]

theorem eq {x y : Stamp} (h : (x.sub y).sigil.good=true) : x.val=y.val :=
  sub_eq_zero.mp ((val_sub x y).symm.trans ((x.sub y).checked.sound h))

def total {ι : Type} (f : ι → Stamp) : List ι → Stamp
  | [] => zero
  | i::is => (f i).add (total f is)

def group {ι : Type} (f : ι → Stamp) : List ι → Stamp
  | [] => one
  | i::is => (f i).mul (group f is)

def diff (i j : ℕ) : Stamp := one.sub (lone i j)
@[simp] theorem val_diff (i j : ℕ) : (diff i j).val=1-rune i j := val_sub _ _

end Stamp
end Aster71.Biv
end
end

/- AsterStrand71 -/
section
/-! Finite sections of geometric series suffice for coefficient extraction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def strand (i j : ℕ) (v : ℕ → ℤ) : Series :=
  build fun n m => ∑ t ∈ range (n+m+1),v t * pick n m (rune (i*t) (j*t))

def Past (i j n m T : ℕ) : Prop := n < i*T ∨ m < j*T

theorem Past.bound (h : Past i j n m t) (hu : t ≤ u) : Past i j n m u :=
  h.imp (fun h => lt_of_lt_of_le h (Nat.mul_le_mul_left i hu))
    (fun h => lt_of_lt_of_le h (Nat.mul_le_mul_left j hu))

theorem Past.smaller (h : Past i j n m t) (ha : a ≤ n) (hb : b ≤ m) : Past i j a b t :=
  h.imp (fun h => lt_of_le_of_lt ha h) (fun h => lt_of_le_of_lt hb h)

theorem Past.edge (h : 0 < i+j) (n m : ℕ) : Past i j n m (n+m+1) := by
  rcases (show 1 ≤ i ∨ 1 ≤ j by omega) with hi|hj
  · exact Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hi))
  exact Or.inr (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hj))

theorem picked (hp : Past i j n m t) (v : ℕ → ℤ) :
    pick n m (strand i j v) =
      ∑ u ∈ range t,v u * pick n m (rune (i*u) (j*u)) := by
  rw [strand,pick_build]
  have he (a b : ℕ) (ha : Past i j n m a) (hab : a ≤ b) :
      ∑ u ∈ range a,v u * pick n m (rune (i*u) (j*u)) =
        ∑ u ∈ range b,v u * pick n m (rune (i*u) (j*u)) := by
    refine sum_subset (range_mono hab) fun u _ hu => ?_
    rw [mem_range] at hu
    have hz := ha.bound (le_of_not_gt hu)
    rw [pick_rune,ite_eq_right (by unfold Past at hz;omega),mul_zero]
  rcases le_total (n+m+1) t with hh|hh
  · apply he _ _ _ hh
    refine Past.edge ?_ _ _
    by_contra! hu
    obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
    simp [Past] at hp
  exact (he _ _ hp hh).symm

theorem pick_prod (n m : ℕ) (A B : Series) :
    pick n m (A*B) = ∑ p ∈ antidiagonal n,∑ q ∈ antidiagonal m,
      pick p.1 q.1 A * pick p.2 q.2 B := by
  simp only [pick, AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,PowerSeries.coeff_mul,map_sum]

theorem pick_agree {A B : Series} (h : ∀ a ≤ n,∀ b ≤ m,pick a b A=pick a b B) (C : Series) :
    pick n m (A*C) = pick n m (B*C) := by
  rw [pick_prod,pick_prod]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rw [h _ (Nat.le.intro (mem_antidiagonal.mp hp)) _ (Nat.le.intro (mem_antidiagonal.mp hq))]

theorem pick_strand (hp : Past i j n m t) (v : ℕ → ℤ) (A : Series) :
    pick n m (strand i j v * A) =
      ∑ u ∈ range t,v u * pick n m (rune (i*u) (j*u)*A) := by
  let B := ∑ u ∈ range t,(v u:Series)*rune (i*u) (j*u)
  have he : ∀ a ≤ n,∀ b ≤ m,pick a b (strand i j v)=pick a b B := by
    intro a ha b hb
    rw [picked (hp.smaller ha hb)]
    simp only [B,map_sum,pick_int]
  rw [pick_agree he]
  simp only [B,sum_mul,map_sum,mul_assoc,pick_int]

end Aster71.Biv
end
end

/- AsterGeom71 -/
section
/-! Geometric denominators along rays, with exact finite extraction. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def geo (i j : ℕ) : Series := strand i j (fun _ => 1)

theorem strand_step (h : 0< i+j) (v : ℕ → ℤ) :
    strand i j v = (v 0:Series)+strand i j (fun t => v (t+1))*rune i j := by
  apply separate
  intro n m
  have hp := Past.edge h n m
  rw [picked (hp.bound (Nat.le_succ _)),map_add,pick_strand hp,sum_range_succ',add_comm]
  simp only [Nat.mul_add,mul_one,mul_zero,rune_zero,rune_mul]
  rw [←mul_one (v 0:Series),pick_int]

theorem strand_plus (i j : ℕ) (v w : ℕ → ℤ) :
    strand i j (fun t => v t+w t) = strand i j v + strand i j w := by
  apply separate
  intro n m
  simp only [map_add,strand,pick_build,add_mul,sum_add_distrib]

theorem strand_scale (i j : ℕ) (v : ℕ → ℤ) (x : ℤ) :
    strand i j (fun t => x*v t) = (x:Series)*strand i j v := by
  apply separate
  intro n m
  simp only [pick_int,strand,pick_build,mul_assoc,mul_sum]

theorem geo_inv (h : 0< i+j) : geo i j * (1-rune i j) = 1 := by
  have he := strand_step h (fun _ => 1)
  rw [Int.cast_one] at he
  rw [mul_sub,mul_one]
  exact sub_eq_iff_eq_add.mpr he

theorem geo_cut (h : 0< i+j) (n : ℕ) :
    geo i j = (∑ t ∈ range n,rune (i*t) (j*t)) + rune (i*n) (j*n)*geo i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := geo_inv h
    have hh : geo i j = 1+geo i j*rune i j := by
      rw [mul_sub,mul_one] at he
      exact sub_eq_iff_eq_add.mp he
    rw [sum_range_succ, Nat.mul_succ,Nat.mul_succ,←rune_mul]
    nth_rw 1 [ih]
    nth_rw 1 [hh]
    ring

theorem pick_geo (h : Past i j n m t) (A : Series) :
    pick n m (geo i j*A) = ∑ u ∈ range t,pick n m (rune (i*u) (j*u)*A) := by
  simp only [geo,pick_strand h,one_mul]

theorem pick_geo_width (hi : 0< i) (j n m : ℕ) (A : Series) :
    pick n m (geo i j*A) = ∑ u ∈ range (n+1),pick n m (rune (i*u) (j*u)*A) :=
  pick_geo (Or.inl (lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le_mul_of_pos_left (n+1) hi))) _

theorem pick_geo_order (hj : 0<j) (i n m : ℕ) (A : Series) :
    pick n m (geo i j*A) = ∑ u ∈ range (m+1),pick n m (rune (i*u) (j*u)*A) :=
  pick_geo (Or.inr (lt_of_lt_of_le (Nat.lt_succ_self m)
    (Nat.le_mul_of_pos_left (m+1) hj))) _

end Aster71.Biv
end
end

/- AsterRayCover71 -/
section
/-! Clear a list of geometric factors from an explicitly supplied common denominator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

abbrev Ray := ℕ × ℕ
def denominator (D : List Ray) := Stamp.group (fun p => Stamp.diff p.1 p.2) D

def basket : List Ray → Series
  | [] => 1
  | t :: ts => geo t.1 t.2 * basket ts

def cover (D : List Ray) : List Ray → Bool
  | [] => true
  | t::ts => 0<t.1+t.2 && decide (t ∈ D) && cover (D.erase t) ts

def leftover (D : List Ray) : List Ray → List Ray
  | [] => D
  | t::ts => leftover (D.erase t) ts

theorem den_cons (p : Ray) (D : List Ray) :
    (denominator (p::D)).val = (1-rune p.1 p.2) * (denominator D).val := by
  simp [denominator,Stamp.group]

theorem den_erase {D : List Ray} {p : Ray} (h : p ∈ D) :
    (denominator D).val = (1-rune p.1 p.2) * (denominator (D.erase p)).val := by
  induction D with
  | nil => contradiction
  | cons q D ih =>
    by_cases hp : p=q
    · subst q
      rw [List.erase_cons_head,den_cons]
    rw [List.erase_cons_tail (by simpa using Ne.symm hp),den_cons,den_cons q,
      ih ((List.mem_cons.mp h).resolve_left hp)]
    ring

theorem cover_eq {D T : List Ray} (h : cover D T=true) :
    basket T * (denominator D).val = (denominator (leftover D T)).val := by
  induction T generalizing D with
  | nil => rw [basket,one_mul,leftover]
  | cons p T ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [basket,leftover,den_erase h.1.2,←ih h.2]
    calc
      _ = geo p.1 p.2 * (1-rune p.1 p.2) *
          (basket T*(denominator (D.erase p)).val) := by ring
      _ = _ := by rw [geo_inv h.1.1,one_mul]

theorem basket_inv {D : List Ray} (h : D.all (fun p => decide (0<p.1+p.2))=true) :
    basket D * (denominator D).val = 1 := by
  induction D with
  | nil => rw [basket,denominator,Stamp.group,Stamp.val_one,one_mul]
  | cons p D ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [basket,den_cons,mul_mul_mul_comm,geo_inv h.1,ih h.2,mul_one]

end Aster71.Biv
end
end

/- AsterRise71 -/
section
/-! Pascal recurrence for powers of the geometric series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def rise (p n : ℕ) : ℤ := (n+p).choose p

theorem rise_start (p : ℕ) : rise p 0=1 := by simp [rise]

theorem rise_step (p n : ℕ) : rise (p+1) (n+1) = rise (p+1) n + rise p (n+1) := by
  unfold rise
  rw [←Nat.add_assoc,Nat.choose_succ_succ',show n+(p+1)=n+1+p by omega,Nat.cast_add]
  ring

theorem strand_pascal (h : 0< i+j) (p : ℕ) :
    strand i j (rise (p+1)) * (1-rune i j) = strand i j (rise p) := by
  have ha := strand_step h (rise (p+1))
  have hb := strand_step h (rise p)
  rw [rise_start,Int.cast_one] at ha hb
  simp only [rise_step,strand_plus] at ha
  rw [mul_sub,mul_one,hb]
  rw [sub_eq_iff_eq_add]
  exact ha.trans (by ring)

theorem geo_pow (h : 0< i+j) (p : ℕ) :
    geo i j ^ (p+1) = strand i j (rise p) := by
  induction p with
  | zero =>
    rw [pow_one,geo]
    simp [show rise 0 = fun _ => (1:ℤ) by ext n;simp [rise]]
  | succ p ih =>
    rw [pow_succ,ih,←strand_pascal h p,mul_assoc,mul_comm (1-rune i j),geo_inv h,mul_one]

theorem pick_pure (hp : 0 < p) (n m d : ℕ) :
    pick n m (geo 0 p ^ (d+1)) =
      if n=0 ∧ m%p=0 then rise d (m/p) else 0 := by
  have ht : Past 0 p n m (m+1) := Or.inr
    (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
  rw [geo_pow (by omega),picked ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [pick_rune,zero_mul]
    have he : p*(m/p)=m ↔ m%p=0 := by
      have hm := Nat.mod_add_div m p
      omega
    simp only [he,show 0=n ↔ n=0 from eq_comm]
    split <;> simp
  intro u _ hu
  rw [pick_rune,ite_eq_right,mul_zero]
  rintro ⟨_,rfl⟩
  exact hu (Nat.mul_div_cancel_left _ hp).symm

end Aster71.Biv
end
end

/- AsterRayBox71 -/
section
/-! Rectangular truncation on rays whose first coordinate is positive. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def Agree (w : ℕ) (A B : Series) := ∀ n ≤ w,∀ m,pick n m A=pick n m B

theorem Agree.mul {A B C D : Series} (h : Agree w A B) (g : Agree w C D) :
    Agree w (A*C) (B*D) := by
  intro n hn m
  rw [pick_agree (fun a ha b _ => h a (ha.trans hn) b),mul_comm B,mul_comm B D]
  exact pick_agree (fun a ha b _ => g a (ha.trans hn) b) B

theorem Agree.self (w : ℕ) (A : Series) : Agree w A A := by
  intro _ _ _
  rfl

def partialGeo (w i j : ℕ) := ∑ u ∈ range (w+1),rune (i*u) (j*u)

theorem agree_geo (hi : 0 < i) (w j : ℕ) : Agree w (geo i j) (partialGeo w i j) := by
  intro n hn m
  have hp : Past i j n m (w+1) :=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [geo,picked hp,one_mul,partialGeo,map_sum]

abbrev Cell := ℕ × ℕ × ℕ × ℕ
def high (x : Cell) (i j k l : ℕ) := i*x.1+j*x.2.1+k*x.2.2.1+l*x.2.2.2

def cube (w : ℕ) : Finset Cell :=
  let A := range (w+1)
  A ×ˢ A ×ˢ A ×ˢ A

def face (w a i j k l : ℕ) := (cube w).filter fun x => a+high x i j k l=w

variable {k : ℕ}

theorem mem_face (hi : 0< i) (hj : 0<j) (hk : 0<k) (hl : 0<l) {x : Cell} :
    x ∈ face w a i j k l ↔ a+high x i j k l=w := by
  simp only [face,mem_filter,cube,mem_product,mem_range,high]
  have h₁ := Nat.le_mul_of_pos_left x.1 hi
  have h₂ := Nat.le_mul_of_pos_left x.2.1 hj
  have h₃ := Nat.le_mul_of_pos_left x.2.2.1 hk
  have h₄ := Nat.le_mul_of_pos_left x.2.2.2 hl
  omega

def beam (i j k l a r s t u b : ℕ) (A : Series) :=
  geo i r * geo j s * geo k t * geo l u * rune a b * A

theorem pick_beam (hi : 0< i) (hj : 0<j) (hk : 0<k) (hl : 0<l)
    (w m a b r s t u : ℕ) (A : Series) :
    pick w m (beam i j k l a r s t u b A) =
      ∑ x ∈ cube w,pick w m (rune (high x i j k l+a) (high x r s t u+b)*A) := by
  have hh := (((((agree_geo hi w r).mul (agree_geo hj w s)).mul
    (agree_geo hk w t)).mul (agree_geo hl w u)).mul (Agree.self w (rune a b))).mul
      (Agree.self w A)
  rw [beam,hh w le_rfl]
  have rev (a b c d : Series) : a*b*c*d=d*c*b*a := by ring
  rw [rev (partialGeo w i r) (partialGeo w j s) (partialGeo w k t) (partialGeo w l u)]
  simp only [partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,rune_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  apply congrArg (pick w m)
  apply congrArg (· * A)
  apply congrArg₂ rune <;> ac_rfl

end Aster71.Biv
end
end

/- AsterRayFace71 -/
section
/-! Coefficient extraction along a bounded face at the specified width. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def Thin (A : Series) := ∀ n m,n ≠ 0 → pick n m A = 0

theorem Thin.rune0 (j : ℕ) : Thin (rune 0 j) := by
  intro n m hn
  rw [pick_rune,ite_eq_right (by omega)]

theorem Thin.geo0 (j : ℕ) : Thin (geo 0 j) := by
  intro n m hn
  rw [geo,strand,pick_build]
  refine sum_eq_zero fun t _ => ?_
  rw [Nat.zero_mul,rune0 _ n m hn,mul_zero]

theorem Thin.mul {A B : Series} (h : Thin A) (g : Thin B) : Thin (A*B) := by
  intro n m hn
  rw [pick_prod]
  refine sum_eq_zero fun p hp => sum_eq_zero fun q _ => ?_
  by_cases he : p.1 = 0
  · have hh := mem_antidiagonal.mp hp
    rw [g _ _ (by omega),mul_zero]
  rw [h _ _ he,zero_mul]

theorem Thin.pow {A : Series} (h : Thin A) (t : ℕ) : Thin (A^t) := by
  induction t with
  | zero => rw [pow_zero,←rune_zero]; exact rune0 _
  | succ t ih => rw [pow_succ]; exact ih.mul h

def grab (m : ℕ) (A : Series) (u : ℕ) := pick 0 m (rune 0 u * A)

theorem Thin.read {A : Series} (h : Thin A) (w m i j : ℕ) :
    pick w m (rune i j * A) = if i=w then grab m A j else 0 := by
  rw [grab,pick_mul,pick_mul]
  split_ifs <;> first | rfl | omega | rw [h _ _ (by omega)] | simp_all

variable {k : ℕ}

theorem pick_face (hi : 0< i) (hj : 0<j) (hk : 0<k) (hl : 0<l)
    (w m a b r s t u : ℕ) {A : Series} (h : Thin A) :
    pick w m (beam i j k l a r s t u b A) =
      ∑ x ∈ face w a i j k l,grab m A (b+high x r s t u) := by
  rw [pick_beam hi hj hk hl,face,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [h.read,add_comm (high x i j k l),add_comm (high x r s t u)]

end Aster71.Biv
end
end

/- AsterTent71 -/
section
/-! Represent a descending arithmetic sum by two translates. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def unitFee := rune 0 1*geo 0 1^2
def tent (s : ℕ) := geo 0 s * unitFee

theorem thin_tent (s : ℕ) : Thin (tent s) :=
  (Thin.geo0 _).mul ((Thin.rune0 _).mul ((Thin.geo0 _).pow _))

theorem unit_fee (m : ℕ) : pick 0 m unitFee = (m:ℤ) := by
  rw [unitFee,pick_mul]
  split
  · rw [pick_pure (d:=1) (by decide)]
    simp only [Nat.sub_self,Nat.mod_one,and_self,ite_true,Nat.div_one,rise,Nat.choose_one_right]
    omega
  omega

theorem grab_unit (m u : ℕ) : grab m unitFee u = ((m-u:ℕ):ℤ) := by
  rw [grab,pick_mul]
  split
  · exact unit_fee _
  omega

theorem grab_tent (m u s : ℕ) : grab m (tent s) u = pick 0 (m-u) (tent s) := by
  rw [grab,pick_mul]
  split
  · rfl
  rw [show m-u=0 by omega]
  unfold tent unitFee
  rw [mul_left_comm,pick_mul,ite_eq_right (by decide)]

theorem tent_step (hs : 0<s) (m u : ℕ) :
    grab m (tent s) u = ((m-u:ℕ):ℤ) + grab m (tent s) (u+s) := by
  have he : rune 0 u * tent s = rune 0 u * unitFee + rune 0 (u+s)*tent s := by
    rw [show rune 0 (u+s)=rune 0 u*rune 0 s by rw [rune_mul],tent]
    have h := geo_inv (show 0<0+s by omega)
    calc
      _ = rune 0 u * (geo 0 s * (1-rune 0 s))*unitFee+
          rune 0 u*rune 0 s*(geo 0 s*unitFee) := by ring
      _ = _ := by rw [h,mul_one]
  rw [←grab_unit,grab,grab,grab,he,map_add]

theorem tent_sum (hs : 0<s) (m u n : ℕ) :
    ∑ a ∈ range n,((m-(u+s*a):ℕ):ℤ) =
      grab m (tent s) u - grab m (tent s) (u+s*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,←Nat.add_assoc,tent_step hs m (u+s*n)]
    ring

end Aster71.Biv
end
end

/- AsterWedges71 -/
section
/-! Split the width plane into three disjoint regions indexed by the active minimum. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def sheets (w : ℕ) := face w 0 1 2 3 1

theorem sheet_mem : (b,c,d,s) ∈ sheets w ↔ b+2*c+3*d+s=w := by
  rw [sheets,mem_face (by decide) (by decide) (by decide) (by decide)]
  simp [high]

def discount (x : Cell) :=
  let b := x.1
  let c := x.2.1
  let s := x.2.2.2
  min (3*s) (min (s+b+c) ((6*s+3*b)/4))

def lag (x : Cell) := x.2.1+2*x.2.2.1+x.2.2.2+discount x

def wedgeA (w : ℕ) := (sheets w).filter fun x => 2*x.2.2.2 ≤ x.1
def wedgeB (w : ℕ) := (sheets w).filter fun x => x.1+4*x.2.1 < 2*x.2.2.2
def wedgeC (w : ℕ) := (sheets w).filter fun x => x.1 < 2*x.2.2.2 ∧ 2*x.2.2.2 ≤ x.1+4*x.2.1

def tagB (x : Cell) := (2*x.2.2.2-x.1-4*x.2.1-1)/2%3
def tagC (x : Cell) := (2*x.2.2.2-x.1-1)%4
def edgeB (w t r : ℕ) := ((wedgeB w).filter fun x => x.1%2=t).filter fun x => tagB x=r
def edgeC (w t : ℕ) := (wedgeC w).filter fun x => tagC x=t

theorem tag_split (A : Finset Cell) (f : Cell → ℤ) (tag : Cell → ℕ)
    (h : ∀ x,tag x < n) :
    ∑ x ∈ A,f x = ∑ i ∈ range n,∑ x ∈ A.filter (fun x => tag x=i),f x := by
  simp only [sum_filter]
  rw [sum_comm (s:=range n)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (h x))]

theorem split_sheet (w : ℕ) (F : Cell → ℤ) :
    ∑ x ∈ sheets w,F x = (∑ x ∈ wedgeA w,F x) +
      (∑ t ∈ range 2,∑ r ∈ range 3,∑ x ∈ edgeB w t r,F x) +
      ∑ t ∈ range 4,∑ x ∈ edgeC w t,F x := by
  have hb : ∑ x ∈ wedgeB w,F x =
      ∑ t ∈ range 2,∑ r ∈ range 3,∑ x ∈ edgeB w t r,F x := by
    rw [tag_split (wedgeB w) F (fun x => x.1%2) (show ∀ x : Cell,x.1%2<2 by intros;omega)]
    refine sum_congr rfl fun t _ => ?_
    exact tag_split _ _ tagB (show ∀ x,tagB x<3 by intro x;unfold tagB;omega)
  have hc : ∑ x ∈ wedgeC w,F x = ∑ t ∈ range 4,∑ x ∈ edgeC w t,F x :=
    tag_split _ _ tagC (show ∀ x,tagC x<4 by intro x;unfold tagC;omega)
  rw [←hb,←hc,wedgeA,wedgeB,wedgeC,sum_filter,sum_filter,sum_filter,←sum_add_distrib,
    ←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> first | omega | simp

end Aster71.Biv
end
end

/- AsterFirstWedges71 -/
section
/-! Explicit coordinates on the first two regions. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def outA (x : Cell) : Cell := (x.1+2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)
def inA (x : Cell) : Cell := (x.1-2*x.2.2.2,x.2.1,x.2.2.1,x.2.2.2)

theorem sum_A (w : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ wedgeA w,F (discount x) (lag x) =
      ∑ x ∈ face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4) := by
  symm
  refine sum_nbij' outA inA ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outA,inA,wedgeA,lag,discount,mem_filter,sheet_mem,
      mem_face (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 3) (by decide : 0 < 3),
      high,Prod.mk.injEq,and_true,true_and] at *
    first | omega | apply congrArg₂ F <;> omega

def outB (t r : ℕ) (x : Cell) : Cell :=
  (2*x.2.2.2+t,x.2.1,x.2.2.1,2*x.2.1+3*x.1+r+1+x.2.2.2)
def inB (x : Cell) : Cell :=
  ((2*x.2.2.2-x.1-4*x.2.1-1)/2/3,x.2.1,x.2.2.1,x.1/2)

theorem sum_B (ht : t < 2) (hr : r < 3) (w : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ edgeB w t r,F (discount x) (lag x) =
      ∑ x ∈ face w (1+t+r) 3 4 3 3,
        F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4) := by
  symm
  refine sum_nbij' (outB t r) inB ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outB,inB,edgeB,wedgeB,tagB,lag,discount,mem_filter,sheet_mem,
      mem_face (by decide : 0 < 3) (by decide : 0 < 4) (by decide : 0 < 3) (by decide : 0 < 3),
      high,Prod.mk.injEq,and_true,true_and] at *
    first | omega | apply congrArg₂ F <;> omega

end Aster71.Biv
end
end

/- AsterLastWedge71 -/
section
/-! Coordinates on the middle region including its upper boundary. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def zeroC (t : ℕ) := (t+1)%2
def slackC (t : ℕ) := t/2+1
def widthC (t : ℕ) := zeroC t+2+slackC t
def cutC (t : ℕ) := (6*slackC t+3*zeroC t)/4
def offC (t : ℕ) := 1+slackC t+cutC t

def outC (t : ℕ) (x : Cell) : Cell :=
  (2*x.2.2.2+zeroC t,x.2.1+1+x.1,x.2.2.1,2*x.2.1+slackC t+x.2.2.2)
def inC (x : Cell) : Cell :=
  let j := (2*x.2.2.2-x.1-1)/4
  (x.2.1-j-1,j,x.2.2.1,x.1/2)

theorem sum_C (ht : t < 4) (w : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ edgeC w t,F (discount x) (lag x) =
      ∑ x ∈ face w (widthC t) 2 4 3 3,
        F (cutC t+high x 0 3 0 3) (offC t+high x 1 6 2 4) := by
  symm
  refine sum_nbij' (outC t) inC ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨i,c,d,s⟩ h
    simp only [outC,inC,edgeC,wedgeC,tagC,offC,cutC,widthC,slackC,zeroC,lag,discount,
      mem_filter,sheet_mem,
      mem_face (by decide : 0 < 2) (by decide : 0 < 4) (by decide : 0 < 3) (by decide : 0 < 3),
      high,Prod.mk.injEq,true_and] at *
    first | omega | apply congrArg₂ F <;> omega

theorem sum_sheet (w : ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ x ∈ sheets w,F (discount x) (lag x) =
      (∑ x ∈ face w 0 1 2 3 3,F (high x 0 0 0 3) (high x 0 1 2 4)) +
      (∑ t ∈ range 2,∑ r ∈ range 3,∑ x ∈ face w (1+t+r) 3 4 3 3,
        F (1+t+r+high x 3 3 0 3) (2+t+2*r+high x 6 6 2 4)) +
      ∑ t ∈ range 4,∑ x ∈ face w (widthC t) 2 4 3 3,
        F (cutC t+high x 0 3 0 3) (offC t+high x 1 6 2 4) := by
  rw [split_sheet,sum_A]
  refine congrArg₂ Int.add (congrArg₂ Int.add rfl ?_) ?_
  · refine sum_congr rfl fun t ht => sum_congr rfl fun r hr => ?_
    exact sum_B (mem_range.mp ht) (mem_range.mp hr) _ _
  exact sum_congr rfl fun _ ht => sum_C (mem_range.mp ht) _ _

end Aster71.Biv
end
end

/- AsterDiscount71 -/
section
/-! Separate the local fee into an infinite first part and a tail independent of the active slope. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def third (l : ℕ) := (l+2)/3
def bonus (m l : ℕ) :=
  grab m (tent 1) (l+third l) - grab m (tent 4) (4*third l)

theorem fee_row (hl : third l ≤ n) (m : ℕ) :
    ∑ a ∈ range n,((m-(a+min (3*a) l):ℕ):ℤ) =
      grab m (tent 4) 0 + bonus m l - grab m (tent 1) (l+n) := by
  have hs (f : ℕ → ℤ) : ∑ a ∈ range n,f a =
      (∑ a ∈ range (third l),f a) + ∑ a ∈ range (n-third l),f (third l+a) := by
    rw [←sum_range_add,Nat.add_sub_of_le hl]
  rw [hs]
  have ha : ∑ a ∈ range (third l),((m-(a+min (3*a) l):ℕ):ℤ) =
      grab m (tent 4) 0 - grab m (tent 4) (4*third l) := by
    simpa only [zero_add] using
      (show ∑ a ∈ range (third l),((m-(a+min (3*a) l):ℕ):ℤ) =
        grab m (tent 4) 0 - grab m (tent 4) (0+4*third l) by
          rw [←tent_sum (by decide)]
          refine sum_congr rfl fun a h => ?_
          rw [mem_range,third] at h
          omega)
  have hb : ∑ a ∈ range (n-third l),
      ((m-(third l+a+min (3*(third l+a)) l):ℕ):ℤ) =
      grab m (tent 1) (l+third l) - grab m (tent 1) (l+n) := by
    rw [show l+n=l+third l+1*(n-third l) by omega,←tent_sum (by decide)]
    refine sum_congr rfl fun a _ => ?_
    unfold third
    omega
  rw [ha,hb,bonus]
  ring

def charge (m a : ℕ) (x : Cell) :=
  ∑ i ∈ range (a+1-(x.1+x.2.1+x.2.2.1)),((m-(i+min (3*i) (discount x)):ℕ):ℤ)

theorem charge_eq (ha : w ≤ a) {x : Cell} (hx : x ∈ sheets w) (m : ℕ) :
    charge m a x = grab m (tent 4) 0+bonus m (discount x)-
      grab (w+m-a) (tent 1) (1+lag x) := by
  rcases x with ⟨b,c,d,s⟩
  rw [sheet_mem] at hx
  rw [charge,fee_row,grab_tent (u:=1+lag _),grab_tent (s:=1)]
  · simp only [lag]
    rw [show m-(discount (b,c,d,s)+(a+1-(b+c+d))) =
      w+m-a-(1+(c+2*d+s+discount (b,c,d,s))) by omega]
  simp only [third,discount]
  omega

end Aster71.Biv
end
end

/- AsterMainSeries71 -/
section
/-! The first part of the local rank has this fixed rational generating series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def packet (i j a r s b : ℕ) :=
  beam i j 3 3 a (4*r) (4*s) 0 4 (b+third b) (tent 1) -
    beam i j 3 3 a (4*r) (4*s) 0 4 (4*third b) (tent 4)

def mainCap :=
  beam 1 2 3 1 0 0 0 0 0 0 (tent 4) + packet 1 2 0 0 0 0 +
    (∑ t ∈ range 2,∑ r ∈ range 3,packet 3 4 (1+t+r) 1 1 (1+t+r)) +
    ∑ t ∈ range 4,packet 2 4 (widthC t) 0 1 (cutC t)

theorem pick_base (w m : ℕ) :
    pick w m (beam 1 2 3 1 0 0 0 0 0 0 (tent 4)) =
      ∑ _ ∈ sheets w,grab m (tent 4) 0 := by
  rw [pick_face (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _ (thin_tent _)]
  simp [sheets,high]

theorem pick_packet (hi : 0< i) (hj : 0<j) (w m a r s b : ℕ) :
    pick w m (packet i j a r s b) =
      ∑ x ∈ face w a i j 3 3,bonus m (b+high x (3*r) (3*s) 0 3) := by
  rw [packet,map_sub,pick_face hi hj (by decide) (by decide) _ _ _ _ _ _ _ _ (thin_tent _),
    pick_face hi hj (by decide) (by decide) _ _ _ _ _ _ _ _ (thin_tent _),←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold bonus
  refine congrArg₂ Int.sub (congrArg _ ?_) (congrArg _ ?_)
  all_goals simp only [third,high,Nat.mul_assoc];omega

theorem pick_main (w m : ℕ) :
    pick w m mainCap = ∑ x ∈ sheets w,(grab m (tent 4) 0+bonus m (discount x)) := by
  rw [mainCap,map_add,map_add,map_add,pick_base,sum_add_distrib,
    sum_sheet w (fun l _ => bonus m l)]
  simp only [map_sum,pick_packet (by decide : 0<1) (by decide : 0<2),
    pick_packet (by decide : 0<3) (by decide : 0<4),pick_packet (by decide : 0<2) (by decide : 0<4),
    Nat.mul_zero,Nat.mul_one,zero_add,add_assoc]

end Aster71.Biv
end
end

/- AsterTailSeries71 -/
section
/-! The complementary tail and the final two-coefficient formula. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def tailCap :=
  beam 1 2 3 3 0 0 1 2 4 1 (tent 1) +
    (∑ t ∈ range 2,∑ r ∈ range 3,beam 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (tent 1)) +
    ∑ t ∈ range 4,beam 2 4 3 3 (widthC t) 1 6 2 4 (1+offC t) (tent 1)

theorem pick_tail (w m : ℕ) :
    pick w m tailCap = ∑ x ∈ sheets w,grab m (tent 1) (1+lag x) := by
  rw [tailCap,map_add,map_add,sum_sheet w (fun _ l => grab m (tent 1) (1+l))]
  have h (i j : ℕ) (hi : 0< i) (hj : 0<j) (a r s b : ℕ) :=
    pick_face hi hj (by decide : 0<3) (by decide : 0<3) w m a b r s 2 4 (thin_tent 1)
  simp only [map_sum,h 1 2 (by decide) (by decide),h 3 4 (by decide) (by decide),
    h 2 4 (by decide) (by decide),add_assoc]

theorem fee_eq (ha : w ≤ a) (m : ℕ) :
    ∑ x ∈ sheets w,charge m a x = pick w m mainCap - pick w (w+m-a) tailCap := by
  rw [pick_main,pick_tail,←sum_sub_distrib]
  exact sum_congr rfl fun x hx => charge_eq ha hx m

end Aster71.Biv
end
end

/- AsterLot71 -/
section
/-! Numerators certified relative to a common denominator. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Lot (D : List Ray) (A : Series) where
  num : Stamp
  valid : num.val=A*(denominator D).val

namespace Lot
variable {D : List Ray} {A B : Series}

def add (x : Lot D A) (y : Lot D B) : Lot D (A+B) :=
  ⟨x.num.add y.num,by rw [Stamp.val_add,x.valid,y.valid,add_mul]⟩
def sub (x : Lot D A) (y : Lot D B) : Lot D (A-B) :=
  ⟨x.num.sub y.num,by rw [Stamp.val_sub,x.valid,y.valid,sub_mul]⟩

def collate {f : ℕ → Series} (F : ∀ i,Lot D (f i)) (n : ℕ) : Lot D (∑ i ∈ range n,f i) :=
  match n with
  | 0 => ⟨Stamp.zero,by rw [Stamp.val_zero,sum_range_zero,zero_mul]⟩
  | n+1 =>
    let G := (collate F n).add (F n)
    ⟨G.num,by rw [sum_range_succ];exact G.valid⟩

def beams {i j k l r s t u v : ℕ} (a b : ℕ)
    (h : cover D [(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]=true) :
    Lot D (beam i j k l a r s t u b (tent v)) := by
  let T : List Ray := [(i,r),(j,s),(k,t),(l,u),(0,v),(0,1),(0,1)]
  refine ⟨(Stamp.lone a (b+1)).mul (denominator (leftover D T)),?_⟩
  rw [Stamp.val_mul,Stamp.val_lone,←cover_eq (T:=T) h,
    show rune a (b+1)=rune a b*rune 0 1 by simp only [rune_mul,Nat.add_zero]]
  simp only [T,basket,beam,tent,unitFee]
  ring

end Lot
end Aster71.Biv
end
end

/- AsterCapLots71 -/
section
/-! Certified numerators of the two parts of the rank. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def dMain : List Ray :=
  [(1,0),(1,0),(2,0),(3,0),(0,4),(0,1),(0,1),(0,1),(3,4),(3,4),(4,4)]

def dTail : List Ray :=
  [(3,2),(3,4),(0,1),(0,1),(0,1),(2,1),(1,0),(4,6),(3,6)]

def lotMain : Lot dMain mainCap :=
  let a : Lot dMain (beam 1 2 3 1 0 0 0 0 0 0 (tent 4)) := Lot.beams _ _ (by decide)
  let b : Lot dMain (packet 1 2 0 0 0 0) :=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  let c (t r : ℕ) : Lot dMain (packet 3 4 (1+t+r) 1 1 (1+t+r)) :=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  let d (t : ℕ) : Lot dMain (packet 2 4 (widthC t) 0 1 (cutC t)) :=
    (Lot.beams _ _ (by decide)).sub (Lot.beams _ _ (by decide))
  ((a.add b).add (Lot.collate (fun t => Lot.collate (c t) 3) 2)).add (Lot.collate d 4)

def lotTail : Lot dTail tailCap :=
  let a : Lot dTail (beam 1 2 3 3 0 0 1 2 4 1 (tent 1)) := Lot.beams _ _ (by decide)
  let b (t r : ℕ) : Lot dTail (beam 3 4 3 3 (1+t+r) 6 6 2 4 (1+(2+t+2*r)) (tent 1)) :=
    Lot.beams _ _ (by decide)
  let c (t : ℕ) : Lot dTail (beam 2 4 3 3 (widthC t) 1 6 2 4 (1+offC t) (tent 1)) :=
    Lot.beams _ _ (by decide)
  (a.add (Lot.collate (fun t => Lot.collate (b t) 3) 2)).add (Lot.collate c 4)

end Aster71.Biv
end
end

/- AsterRayDirection71 -/
section
/-! Choose which coordinate is evaluated before extracting a residue class. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable (δ : Bool)
def pt (i j : ℕ) : Ray := if δ then (j,i) else (i,j)
def fetch (n m : ℕ) := pick (pt δ n m).1 (pt δ n m).2
def move (i j : ℕ) := rune (pt δ i j).1 (pt δ i j).2
def arc (i j : ℕ) := geo (pt δ i j).1 (pt δ i j).2
def token (i j : ℕ) := Stamp.lone (pt δ i j).1 (pt δ i j).2

@[simp] theorem token_val (i j : ℕ) : (token δ i j).val=move δ i j := rfl

theorem fetch_move (n m i j : ℕ) (A : Series) :
    fetch δ n m (move δ i j * A) =
      if i ≤ n ∧ j ≤ m then fetch δ (n-i) (m-j) A else 0 := by
  cases δ <;> simp only [fetch,pt,move,Bool.false_eq_true,ite_false,ite_true,pick_mul,and_comm]

theorem arc_inv (h : 0< i+j) : arc δ i j * (1-move δ i j)=1 :=
  geo_inv (by cases δ <;> simp [pt] <;> omega)

theorem pick_left (hp : 0 < p) (n m d : ℕ) :
    pick m n (geo p 0 ^ (d+1)) =
      if n=0 ∧ m%p=0 then rise d (m/p) else 0 := by
  have ht : Past p 0 m n (m+1) := Or.inl
    (lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ hp))
  rw [geo_pow (by omega),picked ht,sum_eq_single_of_mem (m/p) (mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [pick_rune,zero_mul]
    have he : p*(m/p)=m ↔ m%p=0 := by
      have hm := Nat.mod_add_div m p
      omega
    simp only [he,show 0=n ↔ n=0 from eq_comm,and_comm]
    split <;> simp
  intro u _ hu
  rw [pick_rune,ite_eq_right,mul_zero]
  rintro ⟨rfl,_⟩
  exact hu (Nat.mul_div_cancel_left _ hp).symm

theorem fetch_arc (hp : 0<p) (n m d : ℕ) :
    fetch δ n m (arc δ 0 p^(d+1)) =
      if n=0 ∧ m%p=0 then rise d (m/p) else 0 := by
  cases δ
  · exact pick_pure hp _ _ _
  exact pick_left hp _ _ _

theorem fetch_int (n m : ℕ) (c : ℤ) (A : Series) :
    fetch δ n m (c*A) = c*fetch δ n m A := pick_int _ _ _ _

theorem arc_extract (hi : 0< i) (j d n m : ℕ) (A : Series) :
    fetch δ n m (arc δ i j ^ (d+1)*A) =
      ∑ u ∈ range (n+1),rise d u * fetch δ n m (move δ (i*u) (j*u) * A) := by
  have hh := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left (n+1) hi)
  cases δ
  · change pick n m (geo i j ^ (d+1)*A)=_
    rw [geo_pow (by omega)]
    exact pick_strand (Or.inl hh) _ _
  change pick m n (geo j i ^ (d+1)*A)=_
  rw [geo_pow (by omega)]
  exact pick_strand (Or.inr hh) _ _

end Aster71.Biv
end
end

/- AsterRayNote71 -/
section
/-! Integer coefficients as pairs of naturals and a short convolution kernel. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

abbrev Note := ℕ × ℕ
def tone (c : Note) : ℤ := (c.1:ℤ)-c.2
def quiet : Note := (0,0)
def blend (a b : Note) : Note := (a.1+b.1,a.2+b.2)
def invert (a : Note) : Note := (a.2,a.1)
def amplify (n : ℕ) (a : Note) : Note := (n*a.1,n*a.2)

@[simp] theorem tone_zero : tone quiet=0 := rfl
@[simp] theorem tone_blend (a b : Note) : tone (blend a b)=tone a+tone b := by
  simp only [tone,blend,Nat.cast_add]
  ring
@[simp] theorem tone_invert (a : Note) : tone (invert a)= -tone a := by
  simp only [tone,invert]
  ring
@[simp] theorem tone_amplify (n : ℕ) (a : Note) : tone (amplify n a)=n*tone a := by
  simp only [tone,amplify,Nat.cast_mul]
  ring

/- These six orders recur throughout the finite volume tests. -/
def chooseFast (d n : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | 1 => n+1
  | 2 => (n+1)*(n+2)/2
  | 3 => (n+1)*(n+2)*(n+3)/6
  | 4 => (n+1)*(n+2)*(n+3)*(n+4)/24
  | 5 => (n+1)*(n+2)*(n+3)*(n+4)*(n+5)/120
  | _ => (n+1).ascFactorial d/d.factorial

theorem chooseFast_eq (d n : ℕ) :
    chooseFast d n = (n+1).ascFactorial d/d.factorial := by
  by_cases h : d ≤ 5
  · interval_cases d <;> norm_num [chooseFast, Nat.ascFactorial, Nat.factorial] <;> ring_nf
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 6≤d by omega)
    rfl

theorem rise_fast (d n : ℕ) : (chooseFast d n:ℤ) = rise d n := by
  rw [chooseFast_eq]
  exact congrArg Nat.cast (Nat.choose_eq_asc_factorial_div_factorial n d).symm

def linePoly (δ : Bool) (p : ℕ) : List Note → Stamp
  | [] => Stamp.zero
  | x::xs => (Stamp.raw 0 0 x.1 x.2).add ((token δ 0 p).mul (linePoly δ p xs))

def tune (d : ℕ) : List Note → ℕ → Note
  | [],_ => quiet
  | x::xs,n => blend (amplify (chooseFast d n) x) (if n=0 then quiet else tune d xs (n-1))

theorem line_cons (δ : Bool) (p : ℕ) (x : Note) (xs : List Note) :
    (linePoly δ p (x::xs)).val = (tone x:Series) + move δ 0 p*(linePoly δ p xs).val := by
  simp [linePoly,tone]

end Aster71.Biv
end
end

/- AsterTune71 -/
section
/-! Extract a coefficient from one residue class of a power of a geometric series. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem fetch_line (δ : Bool) (hp : 0<p) (d n m : ℕ) (xs : List Note) :
    fetch δ n m ((linePoly δ p xs).val * arc δ 0 p ^ (d+1)) =
      if n=0 ∧ m%p=0 then tone (tune d xs (m/p)) else 0 := by
  induction xs generalizing m with
  | nil =>
    simp only [linePoly,Stamp.val_zero,zero_mul,map_zero,tune,tone_zero,ite_self]
  | cons x xs ih =>
    rw [line_cons,add_mul,mul_assoc,map_add,fetch_int,fetch_arc _ hp,fetch_move]
    by_cases hm : p ≤ m
    · rw [ite_eq_left (show 0 ≤ n ∧ p ≤ m from ⟨Nat.zero_le _,hm⟩),Nat.sub_zero,ih]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_sub_cancel_left,Nat.add_mod_left,Nat.add_div_left _ hp]
      split
      · rw [tune,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,tone_blend,tone_amplify,rise_fast]
        ring
      ring
    rw [ite_eq_right (show ¬(0≤n ∧ p≤m) by omega),Nat.div_eq_of_lt (by omega)]
    split
    · rw [tune,ite_eq_left rfl,tone_blend,tone_zero,tone_amplify,rise_fast]
      ring
    ring

def ridge (δ : Bool) (p : ℕ) : List (List Note) → Stamp
  | [] => Stamp.zero
  | x::xs => (linePoly δ p x).add ((token δ 0 1).mul (ridge δ p xs))

/- On the frequent row lengths, read both coordinates at once.
   Writing n as q plus the row length guarantees that every recursive
   call on a nonempty row has positive index. All other inputs follow
   the original recursion, including the truncation at index zero. -/
def shortTune (k : ℕ) (xs : List Note) (n : ℕ) : Note :=
  match k, xs, n with
  | 3, [a,b,c], q+3 =>
      (((q+4)*(q+5)*(q+6)/6) * a.1 + (((q+3)*(q+4)*(q+5)/6) * b.1 + (((q+2)*(q+3)*(q+4)/6) * c.1 + (0))),
       ((q+4)*(q+5)*(q+6)/6) * a.2 + (((q+3)*(q+4)*(q+5)/6) * b.2 + (((q+2)*(q+3)*(q+4)/6) * c.2 + (0))))
  | 4, [a,b,c,d], q+4 =>
      (((q+5)*(q+6)*(q+7)*(q+8)/24) * a.1 + (((q+4)*(q+5)*(q+6)*(q+7)/24) * b.1 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * c.1 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * d.1 + (0)))),
       ((q+5)*(q+6)*(q+7)*(q+8)/24) * a.2 + (((q+4)*(q+5)*(q+6)*(q+7)/24) * b.2 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * c.2 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * d.2 + (0)))))
  | 5, [a,b,c,d], q+4 =>
      (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * a.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * b.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * c.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * d.1 + (0)))),
       ((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * a.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * b.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * c.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * d.2 + (0)))))
  | 5, [a,b,c,d,e], q+5 =>
      (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * a.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * b.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * c.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * d.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * e.1 + (0))))),
       ((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * a.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * b.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * c.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * d.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * e.2 + (0))))))
  | 5, [a,b,c,d,e,f], q+6 =>
      (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * a.1 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * b.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * c.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * d.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * e.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * f.1 + (0)))))),
       ((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * a.2 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * b.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * c.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * d.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * e.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * f.2 + (0)))))))
  | 5, [a,b,c,d,e,f,g], q+7 =>
      (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * a.1 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * b.1 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * c.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * d.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * e.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * f.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * g.1 + (0))))))),
       ((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * a.2 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * b.2 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * c.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * d.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * e.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * f.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * g.2 + (0))))))))
  | 4, [a,b,c], q+3 =>
      (((q+4)*(q+5)*(q+6)*(q+7)/24) * a.1 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * b.1 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * c.1 + (0))),
       ((q+4)*(q+5)*(q+6)*(q+7)/24) * a.2 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * b.2 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * c.2 + (0))))
  | 4, [a,b,c,d,e], q+5 =>
      (((q+6)*(q+7)*(q+8)*(q+9)/24) * a.1 + (((q+5)*(q+6)*(q+7)*(q+8)/24) * b.1 + (((q+4)*(q+5)*(q+6)*(q+7)/24) * c.1 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * d.1 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * e.1 + (0))))),
       ((q+6)*(q+7)*(q+8)*(q+9)/24) * a.2 + (((q+5)*(q+6)*(q+7)*(q+8)/24) * b.2 + (((q+4)*(q+5)*(q+6)*(q+7)/24) * c.2 + (((q+3)*(q+4)*(q+5)*(q+6)/24) * d.2 + (((q+2)*(q+3)*(q+4)*(q+5)/24) * e.2 + (0))))))
  | 5, [a,b,c,d,e,f,g,h], q+8 =>
      (((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120) * a.1 + (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * b.1 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * c.1 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * d.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * e.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * f.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * g.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * h.1 + (0)))))))),
       ((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120) * a.2 + (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * b.2 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * c.2 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * d.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * e.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * f.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * g.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * h.2 + (0)))))))))
  | 5, [a,b,c,d,e,f,g,h,i], q+9 =>
      (((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120) * a.1 + (((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120) * b.1 + (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * c.1 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * d.1 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * e.1 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * f.1 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * g.1 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * h.1 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * i.1 + (0))))))))),
       ((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120) * a.2 + (((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120) * b.2 + (((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120) * c.2 + (((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120) * d.2 + (((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120) * e.2 + (((q+5)*(q+6)*(q+7)*(q+8)*(q+9)/120) * f.2 + (((q+4)*(q+5)*(q+6)*(q+7)*(q+8)/120) * g.2 + (((q+3)*(q+4)*(q+5)*(q+6)*(q+7)/120) * h.2 + (((q+2)*(q+3)*(q+4)*(q+5)*(q+6)/120) * i.2 + (0))))))))))
  | _, _, _ => tune k xs n

set_option maxHeartbeats 10000000 in
theorem shortTune_eq (d n : ℕ) (xs : List Note) :
    shortTune d xs n = tune d xs n := by
  unfold shortTune
  split <;> rfl

def toneAt (d n : ℕ) : List (List Note) → ℕ → Note
  | [],_ => quiet
  | x::_,0 => shortTune d x n
  | _::xs,t+1 => toneAt d n xs t

theorem toneAt_end (d n : ℕ) {xs : List (List Note)} (h : xs.length ≤ t) :
    toneAt d n xs t=quiet := by
  induction xs generalizing t with
  | nil => rw [toneAt]
  | cons x xs ih =>
    rw [List.length_cons] at h
    cases t with
    | zero => omega
    | succ t => rw [toneAt,ih (by omega)]

end Aster71.Biv
end
end

/- AsterRayRidge71 -/
section
/-! Select one residue bucket before evaluating the convolution. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {k : ℕ}

theorem fetch_ridge_aux (δ : Bool) (hp : 0<p) (d n : ℕ) {xs : List (List Note)}
    (hx : xs.length ≤ p) (k : ℕ) (hr : r<p) :
    fetch δ n (r+p*k) ((ridge δ p xs).val * arc δ 0 p ^ (d+1)) =
      if n=0 then tone (toneAt d k xs r) else 0 := by
  induction xs generalizing r k with
  | nil =>
    simp only [ridge,Stamp.val_zero,zero_mul,map_zero,toneAt,tone_zero,ite_self]
  | cons x xs ih =>
    rw [List.length_cons] at hx
    rw [ridge,Stamp.val_add,Stamp.val_mul,token_val,add_mul,mul_assoc,map_add,fetch_line δ hp,
      fetch_move,Nat.sub_zero,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    have hl : xs.length ≤ p := by omega
    cases r with
    | zero =>
      rw [toneAt,shortTune_eq]
      simp only [and_true,zero_add]
      cases k with
      | zero =>
        simp
      | succ k =>
        have hh : 1 ≤ p*(k+1) := by rw [Nat.mul_succ];omega
        rw [ite_eq_left (show 0≤n ∧ 1≤p*(k+1) from ⟨Nat.zero_le _,hh⟩),
          show p*(k+1)-1=p-1+p*k by rw [Nat.mul_succ];omega,
          ih hl k (show p-1<p by omega),toneAt_end _ _ (show xs.length≤p-1 by omega),
          tone_zero,ite_self,add_zero]
    | succ r =>
      rw [ite_eq_right (show ¬(n=0 ∧ r+1=0) by omega),zero_add,
        ite_eq_left (show 0≤n ∧ 1≤r+1+p*k by omega),
        show r+1+p*k-1=r+p*k by omega,ih hl k (by omega),toneAt]

theorem fetch_ridge (δ : Bool) (hp : 0<p) (d n m : ℕ) {xs : List (List Note)}
    (hx : xs.length ≤ p) :
    fetch δ n m ((ridge δ p xs).val * arc δ 0 p ^ (d+1)) =
      if n=0 then tone (toneAt d (m/p) xs (m%p)) else 0 := by
  have hh := fetch_ridge_aux δ hp d n hx (m/p) (Nat.mod_lt m hp)
  rw [Nat.mod_add_div] at hh
  exact hh

end Aster71.Biv
end
end

end
end UnitArc007

section UnitArc008
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterRayPhase71 -/
section
/-! Extract along the remaining ray and a fixed origin. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {k : ℕ}

theorem fetch_both (δ : Bool) (hl : 0<l) (hp : 0<p) (d k n m c : ℕ)
    {xs : List (List Note)} (hx : xs.length ≤ p) :
    fetch δ n m (arc δ l c ^ (d+1) * ((ridge δ p xs).val * arc δ 0 p ^ (k+1))) =
      if n%l=0 ∧ c*(n/l)≤m then
        tone (amplify (chooseFast d (n/l))
          (toneAt k ((m-c*(n/l))/p) xs ((m-c*(n/l))%p))) else 0 := by
  rw [arc_extract δ hl,sum_eq_single_of_mem (n/l)
    (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
  · rw [fetch_move,fetch_ridge δ hp _ _ _ hx,tone_amplify,rise_fast]
    have hh := Nat.mod_add_div n l
    split_ifs <;> first | omega | rfl | rw [mul_zero]
  intro u _ hu
  have he : l*u≠n := by
    rintro rfl
    exact hu (Nat.mul_div_cancel_left _ hl).symm
  rw [fetch_move,fetch_ridge δ hp _ _ _ hx]
  split_ifs <;> first | omega | rw [mul_zero]

structure Channel where
  slope : ℕ
  order : ℕ
  period : ℕ
  power : ℕ
  table : List (List Note)

namespace Channel
def valid (x : Channel) := 0<x.period ∧ x.table.length ≤ x.period

def value (δ : Bool) (l : ℕ) (x : Channel) :=
  arc δ l x.slope^(x.order+1) *
    ((ridge δ x.period x.table).val * arc δ 0 x.period^(x.power+1))

def calcAt (n m : ℕ) (x : Channel) :=
  let s := x.slope*n
  let b := m-s
  if s≤m then amplify (chooseFast x.order n)
    (toneAt x.power (b/x.period) x.table (b%x.period)) else quiet

theorem tap (δ : Bool) (hl : 0<l) (n m : ℕ) {x : Channel} (hx : x.valid) :
    fetch δ n m (value δ l x) =
      if n%l=0 then tone (calcAt (n/l) m x) else 0 := by
  rw [value,fetch_both δ hl hx.1 _ _ _ _ _ hx.2]
  unfold calcAt
  dsimp only
  split_ifs <;> first | rfl | omega

end Channel
end Aster71.Biv
end
end

/- AsterRayCollection71 -/
section
/-! Group the rational summands by the residue of the first argument. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def openChannels (δ : Bool) (l : ℕ) : List Channel → Series
  | [] => 0
  | x::xs => x.value δ l+openChannels δ l xs

def applyChannels (n m : ℕ) : List Channel → Note
  | [] => quiet
  | x::xs => blend (x.calcAt n m) (applyChannels n m xs)

def clean (xs : List Channel) : Bool :=
  xs.all fun x => decide (0<x.period) && decide (x.table.length≤x.period)

theorem fetch_channels (δ : Bool) (hl : 0<l) (n m : ℕ) {xs : List Channel}
    (h : clean xs=true) :
    fetch δ n m (openChannels δ l xs) =
      if n%l=0 then tone (applyChannels (n/l) m xs) else 0 := by
  induction xs with
  | nil => simp only [openChannels,map_zero,applyChannels,tone_zero,ite_self]
  | cons x xs ih =>
    simp only [clean,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [openChannels,map_add,Channel.tap δ hl _ _ h.1,ih h.2,applyChannels,tone_blend]
    split <;> simp

theorem fetch_shift (δ : Bool) (hl : 0<l) (hr : r<l) (n m : ℕ) {xs : List Channel}
    (h : clean xs=true) :
    fetch δ n m (move δ r 0 * openChannels δ l xs) =
      if n%l=r then tone (applyChannels (n/l) m xs) else 0 := by
  rw [fetch_move,Nat.sub_zero,fetch_channels δ hl _ _ h]
  by_cases he : n%l=r
  · subst r
    have hz : n-n%l=l*(n/l) := by have := Nat.mod_add_div n l;omega
    rw [ite_eq_left (And.intro (Nat.mod_le n l) (Nat.zero_le m)),hz,Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ hl,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right he]
  split
  · rename_i hh
    apply ite_eq_right
    intro hh'
    have heq : r+l*((n-r)/l)=n := by have := Nat.mod_add_div (n-r) l;omega
    apply he
    conv_lhs => rw [←heq]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  rfl

abbrev Network := ℕ → List Channel

def flow (δ : Bool) (l : ℕ) (T : Network) :=
  ∑ r ∈ range l,move δ r 0 * openChannels δ l (T r)

def report (l : ℕ) (T : Network) (n m : ℕ) :=
  applyChannels (n/l) m (T (n%l))

theorem fetch_flow (δ : Bool) (hl : 0<l) (n m : ℕ) {T : Network}
    (h : ∀ r<l,clean (T r)=true) :
    fetch δ n m (flow δ l T) = tone (report l T n m) := by
  rw [flow,map_sum,report,sum_eq_single_of_mem (n%l) (mem_range.mpr (Nat.mod_lt n hl))]
  · rw [fetch_shift δ hl (Nat.mod_lt n hl) _ _ (h _ (Nat.mod_lt n hl)),ite_eq_left rfl]
  intro r hr he
  rw [fetch_shift δ hl (mem_range.mp hr) _ _ (h _ (mem_range.mp hr)),ite_eq_right (Ne.symm he)]

end Aster71.Biv
end
end

/- AsterRayRatio71 -/
section
/-! Raise a geometric factor to a common period before clearing denominators. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ : Bool}

def axis (δ : Bool) (i j : ℕ) := Stamp.one.sub (token δ i j)

theorem axis_val (δ : Bool) (i j : ℕ) : (axis δ i j).val=1-move δ i j := by
  rw [axis,Stamp.val_sub,Stamp.val_one,token_val]

theorem move_pow (δ : Bool) (i j n : ℕ) :
    move δ i j ^ n = move δ (i*n) (j*n) := by
  cases δ <;> exact rune_pow _ _ _

def ratio (δ : Bool) (p : ℕ) : ℕ → Stamp
  | 0 => Stamp.one
  | n+1 => Stamp.one.add ((token δ 0 p).mul (ratio δ p n))

theorem ratio_eq (δ : Bool) (p n : ℕ) :
    (ratio δ p n).val * (1-move δ 0 p) = 1-move δ 0 p^(n+1) := by
  induction n with
  | zero => rw [ratio,Stamp.val_one,one_mul,pow_one]
  | succ n ih =>
    rw [ratio,Stamp.val_add,Stamp.val_one,Stamp.val_mul,token_val,add_mul,
      mul_assoc,ih,pow_succ _ (n+1)]
    ring

theorem grow (δ : Bool) (hp : 0<p) (hq : p*(n+1)=q) :
    arc δ 0 p * (axis δ 0 q).val = (ratio δ p n).val := by
  have hh := ratio_eq δ p n
  rw [move_pow,Nat.zero_mul,hq] at hh
  rw [axis_val,←hh,mul_left_comm,arc_inv δ (by omega),mul_one]

def promote (δ : Bool) (q p j : ℕ) :=
  ((ratio δ p (q/p-1)).pow (j+1)).mul ((axis δ 0 q).pow (5-j))

theorem grow_pow (δ : Bool) (hp : 0<p) (hq : p*(q/p-1+1)=q) (hj : j≤5) :
    arc δ 0 p ^ (j+1) * (axis δ 0 q).val^6 = (promote δ q p j).val := by
  rw [promote,Stamp.val_mul,Stamp.val_pow,Stamp.val_pow,←grow δ hp hq,mul_pow,
    mul_assoc,←pow_add,show j+1+(5-j)=6 by omega]

def repeatPoint (δ : Bool) (l c n : ℕ) := List.replicate n (pt δ l c)

theorem basket_rep (δ : Bool) (l c n : ℕ) :
    basket (repeatPoint δ l c n) = arc δ l c ^ n := by
  induction n with
  | zero => rw [repeatPoint,List.replicate_zero,basket,pow_zero]
  | succ n ih =>
    rw [pow_succ',←ih,repeatPoint,List.replicate_succ,basket]
    rfl

end Aster71.Biv
end
end

/- AsterRayFrame71 -/
section
/-! A common denominator for all partial fractions in the given table. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Frame where
  rev : Bool
  period : ℕ
  base : ℕ
  rays : List Ray

namespace Frame

def divisor (F : Frame) :=
  ((axis F.rev 0 F.base).pow 6).mul (denominator F.rays)

def points (F : Frame) (x : Channel) :=
  repeatPoint F.rev F.period x.slope (x.order+1)

def numerator (F : Frame) (x : Channel) :=
  ((ridge F.rev x.period x.table).mul (promote F.rev F.base x.period x.power)).mul
    (denominator (leftover F.rays (F.points x)))

def okay (F : Frame) (x : Channel) : Bool :=
  (0<x.period && x.table.length≤x.period) &&
    (x.period*(F.base/x.period-1+1)==F.base && x.power≤5) && cover F.rays (F.points x)

theorem cleared (F : Frame) {x : Channel} (h : F.okay x=true) :
    (F.numerator x).val=x.value F.rev F.period * F.divisor.val := by
  simp only [okay,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [numerator,Stamp.val_mul,Stamp.val_mul,←cover_eq h.2,points,basket_rep,divisor,
    Stamp.val_mul,Stamp.val_pow,←grow_pow F.rev h.1.1.1 h.1.2.1 h.1.2.2,Channel.value]
  ring

theorem all_clean (F : Frame) {xs : List Channel} (h : xs.all F.okay=true) : clean xs=true := by
  simp only [clean,List.all_eq_true] at *
  intro x hx
  have hh := h x hx
  simp only [okay,Bool.and_eq_true] at hh ⊢
  exact hh.1.1

theorem all_cleared (F : Frame) {xs : List Channel} (h : xs.all F.okay=true) :
    (Stamp.total F.numerator xs).val=openChannels F.rev F.period xs * F.divisor.val := by
  induction xs with
  | nil => rw [Stamp.total,Stamp.val_zero,openChannels,zero_mul]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [Stamp.total,Stamp.val_add,F.cleared h.1,ih h.2,openChannels,add_mul]

def expand (F : Frame) (T : Network) : ℕ → Stamp
  | 0 => Stamp.zero
  | n+1 => (expand F T n).add ((token F.rev n 0).mul (Stamp.total F.numerator (T n)))

theorem expand_eq (F : Frame) {T : Network} (h : ∀ r<n,(T r).all F.okay=true) :
    (F.expand T n).val =
      (∑ r ∈ range n,move F.rev r 0 * openChannels F.rev F.period (T r))*F.divisor.val := by
  induction n with
  | zero => rw [expand,Stamp.val_zero,sum_range_zero,zero_mul]
  | succ n ih =>
    rw [expand,Stamp.val_add,Stamp.val_mul,token_val,F.all_cleared (h n (by omega)),
      ih (fun r hr => h r (by omega)),sum_range_succ,add_mul,mul_assoc]

end Frame
end Aster71.Biv
end
end

/- AsterRayVerify71 -/
section
/-! Turn two small closed numerical checks into a uniform evaluation theorem. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

namespace Frame

variable {F : Frame} {A : Series} {D : List Ray}

def valid (F : Frame) (T : Network) (D : List Ray) : Bool :=
  (0<F.period && 0<F.base) &&
    (D.all (fun p => decide (0<p.1+p.2)) && F.rays.all (fun p => decide (0<p.1+p.2))) &&
    (List.range F.period).all (fun r => (T r).all F.okay)

def passes (F : Frame) (T : Network) (L : Lot D A) : Bool :=
  (((F.expand T F.period).mul (denominator D)).sub (L.num.mul F.divisor)).sigil.good

theorem divisor_inv (hq : 0<F.base) (hd : F.rays.all (fun p => decide (0<p.1+p.2))=true) :
    (arc F.rev 0 F.base^6 * basket F.rays) * F.divisor.val=1 := by
  rw [divisor,Stamp.val_mul,Stamp.val_pow,axis_val,mul_mul_mul_comm,basket_inv hd,mul_one,
    ←mul_pow,arc_inv _ (by omega),one_pow]

theorem cancel_aux {X₀ Y₀ P Q : Series} (h : P*Q=1) (he : X₀*Q=Y₀*Q) : X₀=Y₀ := by
  calc
    _ = X₀*(P*Q) := by rw [h,mul_one]
    _ = Y₀*(P*Q) := by rw [mul_left_comm,he,mul_left_comm]
    _ = _ := by rw [h,mul_one]

theorem read {T : Network} {L : Lot D A} (h : F.valid T D=true) (he : F.passes T L=true)
    (n m : ℕ) :
    fetch F.rev n m A=tone (report F.period T n m) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hq⟩,hd,hf⟩,ha⟩ := h
  have hv : ∀ r<F.period,(T r).all F.okay=true :=
    fun _ hr => List.all_eq_true.mp ha _ (List.mem_range.mpr hr)
  have hp := Stamp.eq (x:=(F.expand T F.period).mul (denominator D))
    (y:=L.num.mul F.divisor) he
  rw [Stamp.val_mul,F.expand_eq hv,Stamp.val_mul,L.valid,mul_right_comm A] at hp
  have hh : flow F.rev F.period T=A :=
    cancel_aux (divisor_inv hq hf) (cancel_aux (basket_inv hd) hp)
  rw [←hh,fetch_flow F.rev hl n m (fun _ hr => F.all_clean (hv _ hr))]

end Frame

def mainGrid : Frame := ⟨true,4,6,[(0,4),(0,4),(0,4),(3,4),(3,4),(4,4)]⟩
def tailGrid : Frame := ⟨false,6,20,[(6,0),(6,3),(6,4),(6,8),(6,9),(6,12)]⟩

end Aster71.Biv
end
end

/- AsterRayWeighted71 -/
section
/-! A separable weighted sum on all width sheets. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def partialStrand (w i : ℕ) (v : ℕ → ℤ) :=
  ∑ t ∈ range (w+1),(v t:Series)*rune (i*t) 0

theorem agree_strand (hi : 0< i) (w : ℕ) (v : ℕ → ℤ) :
    Agree w (strand i 0 v) (partialStrand w i v) := by
  intro n hn m
  have hp : Past i 0 n m (w+1) :=
    Or.inl (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left (w+1) hi))
  simp only [picked hp,partialStrand,map_sum,pick_int,Nat.zero_mul]

def weighted (f g h : ℕ → ℤ) :=
  geo 1 0 * strand 3 0 h * strand 2 0 g * strand 1 0 f

theorem pick_weighted (w : ℕ) (f g h : ℕ → ℤ) :
    pick w 0 (weighted f g h) =
      ∑ x ∈ sheets w,f x.1*g x.2.1*h x.2.2.1 := by
  have he := (((agree_geo (by decide : 0<1) w 0).mul
    (agree_strand (by decide : 0<3) w h)).mul (agree_strand (by decide : 0<2) w g)).mul
      (agree_strand (by decide : 0<1) w f)
  rw [weighted,he w le_rfl,sheets,face,sum_filter]
  simp only [partialStrand,partialGeo,sum_mul,mul_sum,map_sum,cube,sum_product,high,zero_mul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun s _ => ?_
  have hh (a b c d : Series) (e f g : ℤ) :
      d*((g:Series)*c)*((f:Series)*b)*((e:Series)*a)=((e*f*g:ℤ):Series)*(a*b*c*d) := by
    rw [Int.cast_mul,Int.cast_mul]
    ring
  rw [hh,pick_int,rune_mul,rune_mul,rune_mul,pick_rune]
  simp

def weight (a : ℕ) (v : ℕ) := (v:ℤ)^a
def mixed (a b c : ℕ) := weighted (weight a) (weight b) (weight c)

theorem pick_mixed (w a b c : ℕ) :
    pick w 0 (mixed a b c) =
      ∑ x ∈ sheets w,(x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c := pick_weighted _ _ _ _

end Aster71.Biv
end
end

/- AsterEulerRec71 -/
section
/-! First differences give denominator recurrences for the first three moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def orderSum (i d : ℕ) := strand i 0 (weight d)

theorem order_zero (i : ℕ) : orderSum i 0=geo i 0 := by
  rw [orderSum,geo,show weight 0=fun _ => 1 by ext;simp [weight]]

theorem increment (hi : 0< i) (v w : ℕ → ℤ) (h : ∀ t,v (t+1)=v t+w t) :
    strand i 0 v * (1-rune i 0) = (v 0:Series)+rune i 0 * strand i 0 w := by
  have hv := strand_step (show 0< i+0 by omega) v
  simp only [h,strand_plus] at hv
  rw [mul_sub,mul_one,sub_eq_iff_eq_add]
  exact hv.trans (by ring)

theorem order_one (hi : 0< i) :
    orderSum i 1 * (1-rune i 0) = rune i 0 * orderSum i 0 := by
  rw [orderSum,increment hi _ (weight 0) (by intro t;simp [weight]),orderSum]
  simp [weight]

theorem order_two (hi : 0< i) :
    orderSum i 2 * (1-rune i 0) = rune i 0 * (2 * orderSum i 1+orderSum i 0) := by
  have he (t : ℕ) : weight 2 (t+1)=weight 2 t+(2*weight 1 t+weight 0 t) := by
    simp [weight]
    ring
  rw [orderSum,increment hi _ _ he,strand_plus,strand_scale,orderSum,orderSum]
  simp [weight]

theorem order_three (hi : 0< i) :
    orderSum i 3 * (1-rune i 0) =
      rune i 0 * (3 * orderSum i 2+3*orderSum i 1+orderSum i 0) := by
  have he (t : ℕ) :
      weight 3 (t+1)=weight 3 t+(3*weight 2 t+3*weight 1 t+weight 0 t) := by
    simp [weight]
    ring
  rw [orderSum,increment hi _ _ he,strand_plus,strand_plus,strand_scale,strand_scale,
    orderSum,orderSum,orderSum]
  simp [weight]

end Aster71.Biv
end
end

/- AsterEulerNum71 -/
section
/-! Explicit polynomial numerators for one-variable power sums. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def euler (i : ℕ) : ℕ → Stamp
  | 0 => Stamp.one
  | 1 => Stamp.lone i 0
  | 2 => (Stamp.lone i 0).add ((Stamp.lone i 0).pow 2)
  | _ =>
    let x := Stamp.lone i 0
    (x.add ((Stamp.raw 0 0 4 0).mul (x.pow 2))).add (x.pow 3)

theorem euler_zero (hi : 0< i) : orderSum i 0 * (1-rune i 0)=1 := by
  rw [order_zero,geo_inv (by omega)]

theorem euler_one (hi : 0< i) :
    orderSum i 1 * (1-rune i 0)^2 = rune i 0 := by
  rw [sq,←mul_assoc,order_one hi,mul_assoc,euler_zero hi,mul_one]

theorem euler_two (hi : 0< i) :
    orderSum i 2 * (1-rune i 0)^3 = rune i 0 + rune i 0^2 := by
  rw [pow_succ',←mul_assoc,order_two hi,mul_assoc,add_mul,mul_assoc (2:Series),
    euler_one hi,show orderSum i 0*(1-rune i 0)^2 = 1-rune i 0 by
      rw [sq,←mul_assoc,euler_zero hi,one_mul]]
  ring

theorem euler_three (hi : 0< i) :
    orderSum i 3 * (1-rune i 0)^4 = rune i 0 + 4*rune i 0^2 + rune i 0^3 := by
  rw [pow_succ',←mul_assoc,order_three hi,mul_assoc,add_mul,add_mul,
    mul_assoc (3:Series),euler_two hi,mul_assoc (3:Series),
    show orderSum i 1*(1-rune i 0)^3=rune i 0*(1-rune i 0) by
      rw [pow_succ,←mul_assoc,euler_one hi],
    show orderSum i 0*(1-rune i 0)^3=(1-rune i 0)^2 by
      rw [pow_succ',←mul_assoc,euler_zero hi,one_mul]]
  ring

theorem euler_eq (hi : 0< i) (ha : a≤3) :
    orderSum i a * (1-rune i 0)^(a+1)=(euler i a).val := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl
  · rw [pow_one,euler_zero hi,euler,Stamp.val_one]
  · exact euler_one hi
  · rw [euler,Stamp.val_add,Stamp.val_lone,Stamp.val_pow,Stamp.val_lone];exact euler_two hi
  simp only [euler,Stamp.val_add,Stamp.val_mul,Stamp.val_raw,Stamp.val_lone,Stamp.val_pow,
    Nat.cast_ofNat,Nat.cast_zero,sub_zero,rune_zero,mul_one]
  exact euler_three hi

end Aster71.Biv
end
end

/- AsterEulerMix71 -/
section
/-! Uniform normalization for all mixed moments through degree three. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def kernelM (d : ℕ) :=
  (((Stamp.diff 1 0).pow (d+1)).mul ((Stamp.diff 2 0).pow (d+1))).mul
    (((Stamp.diff 3 0).pow (d+1)).mul (Stamp.diff 1 0))

def inverseM (d : ℕ) :=
  (geo 1 0^(d+1)*geo 2 0^(d+1)) * (geo 3 0^(d+1)*geo 1 0)

theorem inverseM_eq (d : ℕ) : inverseM d * (kernelM d).val = 1 := by
  have he (i : ℕ) (h : 0< i) : geo i 0^(d+1)*(1-rune i 0)^(d+1)=1 := by
    rw [←mul_pow,geo_inv (by omega),one_pow]
  simp only [inverseM,kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (geo 1 0^_),mul_mul_mul_comm (geo 3 0^_),
    he 1 (by decide),he 2 (by decide),he 3 (by decide),geo_inv (by decide),mul_one,mul_one]

def chunk (i a d : ℕ) := (euler i a).mul ((Stamp.diff i 0).pow (d-a))

theorem chunk_eq (hi : 0< i) (ha : a≤d) (hd : d≤3) :
    (chunk i a d).val=orderSum i a*(1-rune i 0)^(d+1) := by
  rw [chunk,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff,←euler_eq hi (ha.trans hd),
    mul_assoc,←pow_add,show a+1+(d-a)=d+1 by omega]

def mixNum (d a b c : ℕ) :=
  ((chunk 1 a d).mul (chunk 2 b d)).mul (chunk 3 c d)

theorem mix_num (hd : d≤3) (ha : a≤d) (hb : b≤d) (hc : c≤d) :
    (mixNum d a b c).val=mixed a b c*(kernelM d).val := by
  rw [mixNum,Stamp.val_mul,Stamp.val_mul,chunk_eq (by decide) ha hd,chunk_eq (by decide) hb hd,
    chunk_eq (by decide) hc hd]
  change _ = geo 1 0 * orderSum 3 c * orderSum 2 b * orderSum 1 a * _
  simp only [kernelM,Stamp.val_mul,Stamp.val_pow,Stamp.val_diff]
  have hh : geo 1 0*(1-rune 1 0)=1 := geo_inv (by decide)
  calc
    _ = (geo 1 0*(1-rune 1 0))*((orderSum 1 a*(1-rune 1 0)^(d+1))*
          (orderSum 2 b*(1-rune 2 0)^(d+1))*(orderSum 3 c*(1-rune 3 0)^(d+1))) := by
            rw [hh,one_mul]
    _ = _ := by ring

end Aster71.Biv
end
end

/- AsterPowerBundle71 -/
section
/-! Integral multinomial expansions for the first three moments. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

structure Moment (d : ℕ) where
  val : Series
  num : Stamp
  valid : num.val=val*(kernelM d).val

def Moment.add (x y : Moment d) : Moment d :=
  ⟨x.val+y.val,x.num.add y.num,by rw [Stamp.val_add,x.valid,y.valid,add_mul]⟩

theorem pick_add_mom (x y : Moment d) (w : ℕ) :
    pick w 0 (x.add y).val = pick w 0 x.val + pick w 0 y.val := map_add _ _ _

def dot (d a b c n : ℕ) (h : d≤3 ∧ a≤d ∧ b≤d ∧ c≤d) : Moment d :=
  ⟨(n:Series)*mixed a b c,(Stamp.raw 0 0 n 0).mul (mixNum d a b c),by
    rw [Stamp.val_mul,Stamp.val_raw,mix_num h.1 h.2.1 h.2.2.1 h.2.2.2,
      Nat.cast_zero,sub_zero,rune_zero,mul_one,mul_assoc]⟩

theorem pick_dot (w d a b c n : ℕ) (h : d≤3 ∧ a≤d ∧ b≤d ∧ c≤d) :
    pick w 0 (dot d a b c n h).val =
      ∑ x ∈ sheets w,(n:ℤ)*((x.1:ℤ)^a*(x.2.1:ℤ)^b*(x.2.2.1:ℤ)^c) := by
  have hh := pick_int w 0 (n:ℤ) (mixed a b c)
  rw [Int.cast_natCast,pick_mixed,mul_sum] at hh
  exact hh

def moment : (d : ℕ) → Moment d
  | 0 => (dot 0 0 0 0 1 (by decide))
  | 1 => (((dot 1 1 0 0 1 (by decide)).add
      (dot 1 0 1 0 1 (by decide))).add
      (dot 1 0 0 1 1 (by decide)))
  | 2 => ((((((dot 2 2 0 0 1 (by decide)).add
      (dot 2 1 1 0 2 (by decide))).add
      (dot 2 1 0 1 2 (by decide))).add
      (dot 2 0 2 0 1 (by decide))).add
      (dot 2 0 1 1 2 (by decide))).add
      (dot 2 0 0 2 1 (by decide)))
  | 3 => ((((((((((dot 3 3 0 0 1 (by decide)).add
      (dot 3 2 1 0 3 (by decide))).add
      (dot 3 2 0 1 3 (by decide))).add
      (dot 3 1 2 0 3 (by decide))).add
      (dot 3 1 1 1 6 (by decide))).add
      (dot 3 1 0 2 3 (by decide))).add
      (dot 3 0 3 0 1 (by decide))).add
      (dot 3 0 2 1 3 (by decide))).add
      (dot 3 0 1 2 3 (by decide))).add
      (dot 3 0 0 3 1 (by decide)))
  | _ => ⟨0,Stamp.zero,by rw [Stamp.val_zero,zero_mul]⟩

def prefixDegree (x : Cell) := x.1+x.2.1+x.2.2.1

theorem pick_moment (hd : d≤3) (w : ℕ) :
    pick w 0 (moment d).val = ∑ x ∈ sheets w,(prefixDegree x:ℤ)^d := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl
  all_goals
    simp only [moment,pick_add_mom,pick_dot,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [prefixDegree,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

end Aster71.Biv
end
end

/- AsterPowerTable71 -/
section
/-! The four width moments via constant-size residue calculations. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def powerTable : ℕ → List (List Note)
  | 0 => [
      [(1,0),(19,0),(16,0)],
      [(2,0),(23,0),(11,0)],
      [(4,0),(25,0),(7,0)],
      [(7,0),(25,0),(4,0)],
      [(11,0),(23,0),(2,0)],
      [(16,0),(19,0),(1,0)]]
  | 1 => [
      [(0,0),(65,0),(245,0),(86,0)],
      [(1,0),(97,0),(244,0),(54,0)],
      [(4,0),(134,0),(227,0),(31,0)],
      [(10,0),(173,0),(197,0),(16,0)],
      [(21,0),(208,0),(160,0),(7,0)],
      [(38,0),(236,0),(119,0),(3,0)]]
  | 2 => [
      [(0,0),(231,0),(2408,0),(2993,0),(488,0)],
      [(1,0),(410,0),(2857,0),(2574,0),(278,0)],
      [(6,0),(672,0),(3203,0),(2096,0),(143,0)],
      [(20,0),(1019,0),(3410,0),(1605,0),(66,0)],
      [(53,0),(1443,0),(3442,0),(1157,0),(25,0)],
      [(116,0),(1922,0),(3299,0),(774,0),(9,0)]]
  | 3 => [
      [(0,0),(935,0),(21805,0),(63501,0),(35053,0),(2906,0)],
      [(1,0),(1919,0),(29469,0),(64505,0),(26812,0),(1494,0)],
      [(10,0),(3612,0),(37805,0),(62609,0),(19479,0),(685,0)],
      [(46,0),(6249,0),(46193,0),(58073,0),(13359,0),(280,0)],
      [(153,0),(10090,0),(53777,0),(51465,0),(8624,0),(91,0)],
      [(404,0),(15262,0),(59829,0),(43477,0),(5201,0),(27,0)]]
  | _ => []

def rightM (d : ℕ) := ridge true 6 (powerTable d)
def passesM (d : ℕ) :=
  (((rightM d).mul (kernelM d)).sub
    ((moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1)))).sigil.good

theorem checkedM (hd : d≤3) : passesM d=true ∧ (powerTable d).length ≤ 6 := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

theorem moment_formula (hd : d≤3) :
    (rightM d).val * geo 6 0^(d+3+1) = (moment d).val := by
  have he := Stamp.eq (x:=(rightM d).mul (kernelM d))
    (y:=(moment d).num.mul ((Stamp.diff 6 0).pow (d+3+1))) (checkedM hd).1
  rw [Stamp.val_mul,Stamp.val_mul,(moment d).valid,Stamp.val_pow,Stamp.val_diff,
    mul_right_comm (moment d).val] at he
  have hh := Frame.cancel_aux (inverseM_eq d) he
  rw [hh,mul_assoc,←mul_pow,mul_comm (1-rune 6 0),geo_inv (by decide),one_pow,mul_one]

def unsigned (x : Note) := x.1-x.2

theorem unsigned_eq {x : Note} (h : tone x=(n:ℤ)) : unsigned x=n := by
  unfold unsigned
  unfold tone at h
  omega

def momentN (d w : ℕ) := unsigned (toneAt (d+3) (w/6) (powerTable d) (w%6))

theorem moment_eq (hd : d≤3) (w : ℕ) :
    (∑ x ∈ sheets w,prefixDegree x ^ d) = momentN d w := by
  symm
  apply unsigned_eq
  have hg := fetch_ridge true (by decide : 0<6) (d+3) 0 w (checkedM hd).2
  rw [ite_eq_left rfl] at hg
  change pick w 0 ((rightM d).val*geo 6 0^(d+3+1))=_ at hg
  rw [moment_formula hd,pick_moment hd] at hg
  rw [←hg,Nat.cast_sum]
  simp only [Nat.cast_pow]

end Aster71.Biv
end
end

/- AsterRayMainNet71 -/
section
/-! Partial fraction certificate for the main series. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def mainLane0 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,22),(0,656),(0,914),(8,0)],
    [(0,48),(0,850),(0,712),(26,0)],
    [(0,104),(0,998),(0,512),(30,0)],
    [(0,194),(0,1088),(0,326),(24,0)],
    [(0,326),(0,1096),(0,178),(16,0)],
    [(0,504),(0,1010),(0,80),(10,0)]]⟩,
  ⟨0,0,6,5,[
    [(6,0),(567,0),(2558,0),(1589,0),(104,0)],
    [(17,0),(855,0),(2698,0),(1205,0),(49,0)],
    [(46,0),(1198,0),(2699,0),(862,0),(19,0)],
    [(101,0),(1580,0),(2561,0),(576,0),(6,0)],
    [(199,0),(1959,0),(2308,0),(357,0),(1,0)],
    [(352,0),(2303,0),(1964,0),(205,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,20),(0,44),(0,8)],
    [(0,2),(0,34),(0,34),(0,2)],
    [(0,8),(0,44),(0,20)]]⟩,
  ⟨3,0,3,5,[
    [(0,0),(4,0),(0,37),(0,52),(0,5)],
    [(1,0),(0,1),(0,56),(0,33),(0,1)],
    [(3,0),(0,16),(0,61),(0,16)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,1),(0,4),(0,3)],
    [(0,0),(0,3),(0,4),(0,1)]]⟩]

def mainLane1 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,18),(0,584),(0,926),(0,56)],
    [(0,40),(0,766),(0,760),(0,18)],
    [(0,88),(0,914),(0,584),(2,0)],
    [(0,166),(0,1016),(0,410),(8,0)],
    [(0,282),(0,1048),(0,262),(8,0)],
    [(0,440),(0,998),(0,152),(6,0)]]⟩,
  ⟨0,0,6,5,[
    [(3,0),(451,0),(2441,0),(1787,0),(142,0)],
    [(10,0),(702,0),(2650,0),(1392,0),(70,0)],
    [(30,0),(1017,0),(2723,0),(1025,0),(29,0)],
    [(70,0),(1384,0),(2654,0),(706,0),(10,0)],
    [(145,0),(1769,0),(2455,0),(453,0),(2,0)],
    [(266,0),(2144,0),(2144,0),(270,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,8),(0,50),(0,14)],
    [(0,0),(0,22),(0,46),(0,4)],
    [(0,2),(0,38),(0,32)]]⟩,
  ⟨3,0,6,5,[
    [(0,0),(0,32),(0,744),(0,1616),(0,480),(0,8)],
    [(0,0),(0,67),(0,977),(0,1519),(0,315),(0,2)],
    [(0,0),(0,128),(0,1208),(0,1352),(0,192)],
    [(0,1),(0,225),(0,1403),(0,1147),(0,104)],
    [(0,4),(0,360),(0,1552),(0,912),(0,52)],
    [(0,12),(0,537),(0,1625),(0,683),(0,23)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,0),(0,2),(0,6)],
    [(0,0),(0,0),(0,6),(0,2)]]⟩]

def mainLane2 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,14),(0,512),(0,938),(0,120)],
    [(0,32),(0,682),(0,808),(0,62)],
    [(0,72),(0,830),(0,656),(0,26)],
    [(0,138),(0,944),(0,494),(0,8)],
    [(0,238),(0,1000),(0,346)],
    [(0,376),(0,986),(0,224),(2,0)]]⟩,
  ⟨0,0,6,5,[
    [(1,0),(352,0),(2303,0),(1972,0),(196,0)],
    [(5,0),(568,0),(2569,0),(1580,0),(102,0)],
    [(18,0),(853,0),(2708,0),(1199,0),(46,0)],
    [(46,0),(1199,0),(2708,0),(853,0),(18,0)],
    [(102,0),(1580,0),(2569,0),(568,0),(5,0)],
    [(196,0),(1972,0),(2303,0),(352,0),(1,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,2),(0,44),(0,26)],
    [(0,0),(0,10),(0,52),(0,10)],
    [(0,0),(0,26),(0,44),(0,2)]]⟩,
  ⟨3,0,3,5,[
    [(0,0),(0,1),(0,25),(0,52),(0,12)],
    [(0,0),(0,4),(0,41),(0,41),(0,4)],
    [(0,0),(0,12),(0,52),(0,25),(0,1)]]⟩,
  ⟨4,0,6,5,[
    [(0,0),(0,6),(0,336),(0,1107),(0,480),(0,15)],
    [(0,0),(0,15),(0,480),(0,1107),(0,336),(0,6)],
    [(0,0),(0,37),(0,635),(0,1050),(0,221),(0,1)],
    [(0,0),(0,72),(0,801),(0,936),(0,135)],
    [(0,0),(0,135),(0,936),(0,801),(0,72)],
    [(0,1),(0,221),(0,1050),(0,635),(0,37)]]⟩]

def mainLane3 : List Channel := [
  ⟨0,2,6,3,[
    [(16,0),(304,0),(256,0)],
    [(32,0),(368,0),(176,0)],
    [(64,0),(400,0),(112,0)],
    [(112,0),(400,0),(64,0)],
    [(176,0),(368,0),(32,0)],
    [(256,0),(304,0),(16,0)]]⟩,
  ⟨0,1,6,4,[
    [(0,10),(0,440),(0,950),(0,184)],
    [(0,24),(0,598),(0,856),(0,106)],
    [(0,56),(0,746),(0,728),(0,54)],
    [(0,110),(0,872),(0,578),(0,24)],
    [(0,194),(0,952),(0,430),(0,8)],
    [(0,312),(0,974),(0,296),(0,2)]]⟩,
  ⟨0,0,6,5,[
    [(0,0),(270,0),(2144,0),(2144,0),(266,0)],
    [(2,0),(453,0),(2455,0),(1769,0),(145,0)],
    [(10,0),(706,0),(2654,0),(1384,0),(70,0)],
    [(29,0),(1025,0),(2723,0),(1017,0),(30,0)],
    [(70,0),(1392,0),(2650,0),(702,0),(10,0)],
    [(142,0),(1787,0),(2441,0),(451,0),(3,0)]]⟩,
  ⟨3,1,3,4,[
    [(0,0),(0,0),(0,32),(0,38),(0,2)],
    [(0,0),(0,4),(0,46),(0,22)],
    [(0,0),(0,14),(0,50),(0,8)]]⟩,
  ⟨3,0,6,5,[
    [(0,0),(0,23),(0,683),(0,1625),(0,537),(0,12)],
    [(0,0),(0,52),(0,912),(0,1552),(0,360),(0,4)],
    [(0,0),(0,104),(0,1147),(0,1403),(0,225),(0,1)],
    [(0,0),(0,192),(0,1352),(0,1208),(0,128)],
    [(0,2),(0,315),(0,1519),(0,977),(0,67)],
    [(0,8),(0,480),(0,1616),(0,744),(0,32)]]⟩,
  ⟨4,0,2,5,[
    [(0,0),(0,0),(0,0),(0,2),(0,6)],
    [(0,0),(0,0),(0,0),(0,6),(0,2)]]⟩]

def mainNet : Network
  | 0 => mainLane0
  | 1 => mainLane1
  | 2 => mainLane2
  | 3 => mainLane3
  | _ => []

theorem main_valid : mainGrid.valid mainNet dMain=true := by decide +kernel
theorem main_passed : mainGrid.passes mainNet lotMain=true := by decide +kernel

end Aster71.Biv
end
end

/- AsterRayTailNet71 -/
section
/-! Partial fraction certificate for the tail series. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

def tailLane0 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
    [(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
    [(0,338),(0,9023),(0,22203),(0,8173),(0,263)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
    [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
    [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
    [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
    [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
    [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
    [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
    [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
    [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
    [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
    [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
    [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
    [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
    [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
    [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
    [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
    [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
    [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)],
    [(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
    [(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
    [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
    [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
    [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
    [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
    [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
    [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
    [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
    [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
    [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
    [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
    [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
    [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
    [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
    [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
    [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)],
    [(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
    [(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
    [(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
    [(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
    [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
    [(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(37,0),(4012,0),(20142,0),(14532,0),(1277,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane1 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
    [(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
    [(0,263),(0,8173),(0,22203),(0,9023),(0,338)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
    [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
    [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
    [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
    [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
    [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
    [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
    [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
    [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
    [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
    [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
    [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
    [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
    [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
    [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
    [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
    [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
    [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)],
    [(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
    [(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
    [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
    [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
    [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
    [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
    [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
    [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
    [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
    [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
    [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
    [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
    [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
    [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
    [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
    [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
    [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)],
    [(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
    [(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
    [(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
    [(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
    [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
    [(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailLane2 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)],
    [(0,197),(0,7372),(0,22102),(0,9892),(0,437)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
    [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
    [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
    [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
    [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
    [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
    [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
    [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
    [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
    [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
    [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
    [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
    [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
    [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
    [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
    [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
    [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
    [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)],
    [(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
    [(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
    [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
    [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
    [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
    [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
    [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
    [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
    [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
    [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
    [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
    [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
    [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
    [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
    [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
    [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
    [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)],
    [(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
    [(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
    [(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
    [(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)],
    [(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane3 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)],
    [(0,149),(0,6604),(0,21894),(0,10804),(0,549)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(4151,0),(136236,0),(395186,0),(176316,0),(8111,0)],
    [(0,0),(5401,0),(150731,0),(396701,0),(160801,0),(6366,0)],
    [(0,0),(6934,0),(165864,0),(396404,0),(145864,0),(4934,0)],
    [(0,0),(8797,0),(181537,0),(394307,0),(131587,0),(3772,0)],
    [(0,0),(11039,0),(197644,0),(390434,0),(118044,0),(2839,0)],
    [(1,0),(13711,0),(214061,0),(384841,0),(105286,0),(2100,0)],
    [(3,0),(16871,0),(230646,0),(377606,0),(93351,0),(1523,0)],
    [(9,0),(20569,0),(247259,0),(368819,0),(82264,0),(1080,0)],
    [(21,0),(24862,0),(263742,0),(358592,0),(72037,0),(746,0)],
    [(44,0),(29799,0),(279939,0),(347049,0),(62669,0),(500,0)],
    [(83,0),(35431,0),(295686,0),(334326,0),(54151,0),(323,0)],
    [(146,0),(41801,0),(310821,0),(320571,0),(46461,0),(200,0)],
    [(242,0),(48949,0),(325184,0),(305934,0),(39574,0),(117,0)],
    [(383,0),(56907,0),(338617,0),(290577,0),(33452,0),(64,0)],
    [(582,0),(65704,0),(350964,0),(274664,0),(28054,0),(32,0)],
    [(857,0),(75351,0),(362091,0),(258351,0),(23336,0),(14,0)],
    [(1226,0),(85861,0),(371856,0),(241806,0),(19246,0),(5,0)],
    [(1713,0),(97224,0),(380149,0),(225179,0),(15734,0),(1,0)],
    [(2342,0),(109432,0),(386852,0),(208632,0),(12742,0)],
    [(3144,0),(122449,0),(391889,0),(192299,0),(10219,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,1080),(0,82264),(0,368819),(0,247259),(0,20569),(0,9)],
    [(0,0),(0,1523),(0,93351),(0,377606),(0,230646),(0,16871),(0,3)],
    [(0,0),(0,2100),(0,105286),(0,384841),(0,214061),(0,13711),(0,1)],
    [(0,0),(0,2839),(0,118044),(0,390434),(0,197644),(0,11039)],
    [(0,0),(0,3772),(0,131587),(0,394307),(0,181537),(0,8797)],
    [(0,0),(0,4934),(0,145864),(0,396404),(0,165864),(0,6934)],
    [(0,0),(0,6366),(0,160801),(0,396701),(0,150731),(0,5401)],
    [(0,0),(0,8111),(0,176316),(0,395186),(0,136236),(0,4151)],
    [(0,0),(0,10219),(0,192299),(0,391889),(0,122449),(0,3144)],
    [(0,0),(0,12742),(0,208632),(0,386852),(0,109432),(0,2342)],
    [(0,1),(0,15734),(0,225179),(0,380149),(0,97224),(0,1713)],
    [(0,5),(0,19246),(0,241806),(0,371856),(0,85861),(0,1226)],
    [(0,14),(0,23336),(0,258351),(0,362091),(0,75351),(0,857)],
    [(0,32),(0,28054),(0,274664),(0,350964),(0,65704),(0,582)],
    [(0,64),(0,33452),(0,290577),(0,338617),(0,56907),(0,383)],
    [(0,117),(0,39574),(0,305934),(0,325184),(0,48949),(0,242)],
    [(0,200),(0,46461),(0,320571),(0,310821),(0,41801),(0,146)],
    [(0,323),(0,54151),(0,334326),(0,295686),(0,35431),(0,83)],
    [(0,500),(0,62669),(0,347049),(0,279939),(0,29799),(0,44)],
    [(0,746),(0,72037),(0,358592),(0,263742),(0,24862),(0,21)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)],
    [(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailLane4 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,197),(0,7372),(0,22102),(0,9892),(0,437)],
    [(0,0),(0,338),(0,9023),(0,22203),(0,8173),(0,263)],
    [(0,0),(0,549),(0,10804),(0,21894),(0,6604),(0,149)],
    [(0,0),(0,853),(0,12663),(0,21193),(0,5213),(0,78)],
    [(0,0),(0,1277),(0,14532),(0,20142),(0,4012),(0,37)],
    [(0,2),(0,1842),(0,16347),(0,18787),(0,3007),(0,15)],
    [(0,8),(0,2573),(0,18028),(0,17198),(0,2188),(0,5)],
    [(0,23),(0,3484),(0,19509),(0,15439),(0,1544),(0,1)],
    [(0,53),(0,4588),(0,20718),(0,13588),(0,1053)],
    [(0,107),(0,5887),(0,21597),(0,11717),(0,692)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(3446,0),(126976,0),(393196,0),(186896,0),(9486,0)],
    [(0,0),(4529,0),(141009,0),(395899,0),(171059,0),(7504,0)],
    [(0,0),(5867,0),(155732,0),(396802,0),(155732,0),(5867,0)],
    [(0,0),(7504,0),(171059,0),(395899,0),(141009,0),(4529,0)],
    [(0,0),(9486,0),(186896,0),(393196,0),(126976,0),(3446,0)],
    [(0,0),(11866,0),(203121,0),(388741,0),(113691,0),(2581,0)],
    [(1,0),(14694,0),(219614,0),(382584,0),(101209,0),(1898,0)],
    [(4,0),(18027,0),(236227,0),(374817,0),(89557,0),(1368,0)],
    [(11,0),(21919,0),(252814,0),(365534,0),(78759,0),(963,0)],
    [(26,0),(26421,0),(269221,0),(354851,0),(68821,0),(660,0)],
    [(53,0),(31586,0),(285286,0),(342896,0),(59741,0),(438,0)],
    [(99,0),(37459,0),(300849,0),(329809,0),(51504,0),(280,0)],
    [(171,0),(44087,0),(315742,0),(315742,0),(44087,0),(171,0)],
    [(280,0),(51504,0),(329809,0),(300849,0),(37459,0),(99,0)],
    [(438,0),(59741,0),(342896,0),(285286,0),(31586,0),(53,0)],
    [(660,0),(68821,0),(354851,0),(269221,0),(26421,0),(26,0)],
    [(963,0),(78759,0),(365534,0),(252814,0),(21919,0),(11,0)],
    [(1368,0),(89557,0),(374817,0),(236227,0),(18027,0),(4,0)],
    [(1898,0),(101209,0),(382584,0),(219614,0),(14694,0),(1,0)],
    [(2581,0),(113691,0),(388741,0),(203121,0),(11866,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,660),(0,68821),(0,354851),(0,269221),(0,26421),(0,26)],
    [(0,0),(0,963),(0,78759),(0,365534),(0,252814),(0,21919),(0,11)],
    [(0,0),(0,1368),(0,89557),(0,374817),(0,236227),(0,18027),(0,4)],
    [(0,0),(0,1898),(0,101209),(0,382584),(0,219614),(0,14694),(0,1)],
    [(0,0),(0,2581),(0,113691),(0,388741),(0,203121),(0,11866)],
    [(0,0),(0,3446),(0,126976),(0,393196),(0,186896),(0,9486)],
    [(0,0),(0,4529),(0,141009),(0,395899),(0,171059),(0,7504)],
    [(0,0),(0,5867),(0,155732),(0,396802),(0,155732),(0,5867)],
    [(0,0),(0,7504),(0,171059),(0,395899),(0,141009),(0,4529)],
    [(0,0),(0,9486),(0,186896),(0,393196),(0,126976),(0,3446)],
    [(0,0),(0,11866),(0,203121),(0,388741),(0,113691),(0,2581)],
    [(0,1),(0,14694),(0,219614),(0,382584),(0,101209),(0,1898)],
    [(0,4),(0,18027),(0,236227),(0,374817),(0,89557),(0,1368)],
    [(0,11),(0,21919),(0,252814),(0,365534),(0,78759),(0,963)],
    [(0,26),(0,26421),(0,269221),(0,354851),(0,68821),(0,660)],
    [(0,53),(0,31586),(0,285286),(0,342896),(0,59741),(0,438)],
    [(0,99),(0,37459),(0,300849),(0,329809),(0,51504),(0,280)],
    [(0,171),(0,44087),(0,315742),(0,315742),(0,44087),(0,171)],
    [(0,280),(0,51504),(0,329809),(0,300849),(0,37459),(0,99)],
    [(0,438),(0,59741),(0,342896),(0,285286),(0,31586),(0,53)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(692,0),(11717,0),(21597,0),(5887,0),(107,0)],
    [(0,0),(0,0),(1053,0),(13588,0),(20718,0),(4588,0),(53,0)],
    [(0,0),(1,0),(1544,0),(15439,0),(19509,0),(3484,0),(23,0)],
    [(0,0),(5,0),(2188,0),(17198,0),(18028,0),(2573,0),(8,0)],
    [(0,0),(15,0),(3007,0),(18787,0),(16347,0),(1842,0),(2,0)],
    [(0,0),(37,0),(4012,0),(20142,0),(14532,0),(1277,0)],
    [(0,0),(78,0),(5213,0),(21193,0),(12663,0),(853,0)],
    [(0,0),(149,0),(6604,0),(21894,0),(10804,0),(549,0)],
    [(0,0),(263,0),(8173,0),(22203,0),(9023,0),(338,0)],
    [(0,0),(437,0),(9892,0),(22102,0),(7372,0),(197,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)],
    [(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)]]⟩]

def tailLane5 : List Channel := [
  ⟨0,0,4,5,[
    [(0,0),(11,0),(75,0),(41,0),(1,0)],
    [(0,0),(24,0),(80,0),(24,0)],
    [(1,0),(41,0),(75,0),(11,0)],
    [(4,0),(60,0),(60,0),(4,0)]]⟩,
  ⟨3,0,10,5,[
    [(0,0),(0,149),(0,6604),(0,21894),(0,10804),(0,549)],
    [(0,0),(0,263),(0,8173),(0,22203),(0,9023),(0,338)],
    [(0,0),(0,437),(0,9892),(0,22102),(0,7372),(0,197)],
    [(0,0),(0,692),(0,11717),(0,21597),(0,5887),(0,107)],
    [(0,0),(0,1053),(0,13588),(0,20718),(0,4588),(0,53)],
    [(0,1),(0,1544),(0,15439),(0,19509),(0,3484),(0,23)],
    [(0,5),(0,2188),(0,17198),(0,18028),(0,2573),(0,8)],
    [(0,15),(0,3007),(0,18787),(0,16347),(0,1842),(0,2)],
    [(0,37),(0,4012),(0,20142),(0,14532),(0,1277)],
    [(0,78),(0,5213),(0,21193),(0,12663),(0,853)]]⟩,
  ⟨4,0,20,5,[
    [(0,0),(2839,0),(118044,0),(390434,0),(197644,0),(11039,0)],
    [(0,0),(3772,0),(131587,0),(394307,0),(181537,0),(8797,0)],
    [(0,0),(4934,0),(145864,0),(396404,0),(165864,0),(6934,0)],
    [(0,0),(6366,0),(160801,0),(396701,0),(150731,0),(5401,0)],
    [(0,0),(8111,0),(176316,0),(395186,0),(136236,0),(4151,0)],
    [(0,0),(10219,0),(192299,0),(391889,0),(122449,0),(3144,0)],
    [(0,0),(12742,0),(208632,0),(386852,0),(109432,0),(2342,0)],
    [(1,0),(15734,0),(225179,0),(380149,0),(97224,0),(1713,0)],
    [(5,0),(19246,0),(241806,0),(371856,0),(85861,0),(1226,0)],
    [(14,0),(23336,0),(258351,0),(362091,0),(75351,0),(857,0)],
    [(32,0),(28054,0),(274664,0),(350964,0),(65704,0),(582,0)],
    [(64,0),(33452,0),(290577,0),(338617,0),(56907,0),(383,0)],
    [(117,0),(39574,0),(305934,0),(325184,0),(48949,0),(242,0)],
    [(200,0),(46461,0),(320571,0),(310821,0),(41801,0),(146,0)],
    [(323,0),(54151,0),(334326,0),(295686,0),(35431,0),(83,0)],
    [(500,0),(62669,0),(347049,0),(279939,0),(29799,0),(44,0)],
    [(746,0),(72037,0),(358592,0),(263742,0),(24862,0),(21,0)],
    [(1080,0),(82264,0),(368819,0),(247259,0),(20569,0),(9,0)],
    [(1523,0),(93351,0),(377606,0),(230646,0),(16871,0),(3,0)],
    [(2100,0),(105286,0),(384841,0),(214061,0),(13711,0),(1,0)]]⟩,
  ⟨8,0,20,5,[
    [(0,0),(0,383),(0,56907),(0,338617),(0,290577),(0,33452),(0,64)],
    [(0,0),(0,582),(0,65704),(0,350964),(0,274664),(0,28054),(0,32)],
    [(0,0),(0,857),(0,75351),(0,362091),(0,258351),(0,23336),(0,14)],
    [(0,0),(0,1226),(0,85861),(0,371856),(0,241806),(0,19246),(0,5)],
    [(0,0),(0,1713),(0,97224),(0,380149),(0,225179),(0,15734),(0,1)],
    [(0,0),(0,2342),(0,109432),(0,386852),(0,208632),(0,12742)],
    [(0,0),(0,3144),(0,122449),(0,391889),(0,192299),(0,10219)],
    [(0,0),(0,4151),(0,136236),(0,395186),(0,176316),(0,8111)],
    [(0,0),(0,5401),(0,150731),(0,396701),(0,160801),(0,6366)],
    [(0,0),(0,6934),(0,165864),(0,396404),(0,145864),(0,4934)],
    [(0,0),(0,8797),(0,181537),(0,394307),(0,131587),(0,3772)],
    [(0,0),(0,11039),(0,197644),(0,390434),(0,118044),(0,2839)],
    [(0,1),(0,13711),(0,214061),(0,384841),(0,105286),(0,2100)],
    [(0,3),(0,16871),(0,230646),(0,377606),(0,93351),(0,1523)],
    [(0,9),(0,20569),(0,247259),(0,368819),(0,82264),(0,1080)],
    [(0,21),(0,24862),(0,263742),(0,358592),(0,72037),(0,746)],
    [(0,44),(0,29799),(0,279939),(0,347049),(0,62669),(0,500)],
    [(0,83),(0,35431),(0,295686),(0,334326),(0,54151),(0,323)],
    [(0,146),(0,41801),(0,310821),(0,320571),(0,46461),(0,200)],
    [(0,242),(0,48949),(0,325184),(0,305934),(0,39574),(0,117)]]⟩,
  ⟨9,0,10,5,[
    [(0,0),(0,0),(338,0),(9023,0),(22203,0),(8173,0),(263,0)],
    [(0,0),(0,0),(549,0),(10804,0),(21894,0),(6604,0),(149,0)],
    [(0,0),(0,0),(853,0),(12663,0),(21193,0),(5213,0),(78,0)],
    [(0,0),(0,0),(1277,0),(14532,0),(20142,0),(4012,0),(37,0)],
    [(0,0),(2,0),(1842,0),(16347,0),(18787,0),(3007,0),(15,0)],
    [(0,0),(8,0),(2573,0),(18028,0),(17198,0),(2188,0),(5,0)],
    [(0,0),(23,0),(3484,0),(19509,0),(15439,0),(1544,0),(1,0)],
    [(0,0),(53,0),(4588,0),(20718,0),(13588,0),(1053,0)],
    [(0,0),(107,0),(5887,0),(21597,0),(11717,0),(692,0)],
    [(0,0),(197,0),(7372,0),(22102,0),(9892,0),(437,0)]]⟩,
  ⟨12,0,4,5,[
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,4),(0,60),(0,60),(0,4)],
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,11),(0,75),(0,41),(0,1)],
    [(0,0),(0,0),(0,0),(0,0),(0,0),(0,24),(0,80),(0,24)],
    [(0,0),(0,0),(0,0),(0,0),(0,1),(0,41),(0,75),(0,11)]]⟩]

def tailNet : Network
  | 0 => tailLane0
  | 1 => tailLane1
  | 2 => tailLane2
  | 3 => tailLane3
  | 4 => tailLane4
  | 5 => tailLane5
  | _ => []

theorem tail_valid : tailGrid.valid tailNet dTail=true := by decide +kernel
theorem tail_passed : tailGrid.passes tailNet lotTail=true := by decide +kernel

end Aster71.Biv
end
end

/- AsterSlots71 -/
section
/-! Allocate the available third-derivative factors among the seven elementary identities. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

structure Fits (a b c s e k : ℕ) : Prop where
  gain : k ≤ 3*a
  third : k ≤ 2*a+e
  slack : k ≤ 3*s
  pair : k ≤ 2*s+e
  space : k ≤ s+b+c
  stock : k ≤ s+b+e
  light : 4*k ≤ 6*s+3*b
  tight : 3*k ≤ 4*s+2*b+e

structure Reserve (a b c s k j n l u : ℕ) : Prop where
  value : k = 3*j+2*n+l
  used : j+n+l ≤ a
  need : u ≤ k
  saving : k ≤ s+u
  singles : u ≤ 2*j+n
  plain : u ≤ b+c
  doubles : u ≤ b+j
  joint : 2*u ≤ 2*j+b+n

theorem slots (h : Fits a b c s e k) :
    ∃ j n l u, j ≤ e ∧ Reserve a b c s k j n l u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  let j := max (max (k-2*a) (k-2*s)) (max (k-s-b) (3*k-4*s-2*b))
  have hj : j ≤ e := by unfold j;omega
  have hg : 3*j ≤ k := by unfold j;omega
  have ha : k ≤ 2*a+j := by unfold j;omega
  have hs : k ≤ 2*s+j := by unfold j;omega
  have hb : k ≤ s+b+j := by unfold j;omega
  have hc : 3*k ≤ 4*s+2*b+j := by unfold j;omega
  let n := (k-3*j)/2
  let l := k-3*j-2*n
  let u := k-s
  refine ⟨j,n,l,u,hj,?_⟩
  constructor <;> simp only [u,l,n] <;> omega

theorem distribute (h : Reserve a b c s k j n l u) :
    ∃ r x y h z,r ≤ n ∧ x+y+h+z=j ∧ r+2*x+y ≤ b ∧ h ≤ c ∧ r+2*x+y+h=u := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄⟩ := h
  let r := min (min n b) u
  let v := u-r
  have hr : r ≤ n ∧ r ≤ b ∧ r ≤ u := by unfold r;omega
  have hv : v ≤ 2*j := by unfold v r;omega
  have hs : v ≤ b-r+c := by unfold v;omega
  let x := v-j
  have hx : 2*x ≤ b-r := by unfold x v r;omega
  let d := min c (v-2*x)
  let y := v-2*x-d
  let z := j-x-d-y
  refine ⟨r,x,y,d,z,hr.1,?_⟩
  have he : r+v=u := by unfold v;omega
  simp only [z,y,d]
  have hx' : x = v-j := rfl
  omega

end Aster71.Tickets
end
end

end
end UnitArc008

section UnitRayMain
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000
noncomputable section
namespace Aster71.Biv
private theorem rf_dvd3 (a : ℕ) : 6 ∣ a * (a + 1) * (a + 2) := by
  have h : 6 ∣ a.ascFactorial 3 := Nat.factorial_dvd_ascFactorial a 3
  rwa [show a.ascFactorial 3 = a * (a + 1) * (a + 2) by simp [Nat.ascFactorial]; ring] at h

private theorem rf_dvd4 (a : ℕ) : 24 ∣ a * (a + 1) * (a + 2) * (a + 3) := by
  have h : 24 ∣ a.ascFactorial 4 := Nat.factorial_dvd_ascFactorial a 4
  rwa [show a.ascFactorial 4 = a * (a + 1) * (a + 2) * (a + 3) by simp [Nat.ascFactorial]; ring] at h

private theorem rf_dvd5 (a : ℕ) : 120 ∣ a * (a + 1) * (a + 2) * (a + 3) * (a + 4) := by
  have h : 120 ∣ a.ascFactorial 5 := Nat.factorial_dvd_ascFactorial a 5
  rwa [show a.ascFactorial 5 = a * (a + 1) * (a + 2) * (a + 3) * (a + 4) by simp [Nat.ascFactorial]; ring] at h

private theorem rf_step {D a c rest : ℕ} (h : D ∣ a) :
    D * (a / D * c + rest) = a * c + D * rest := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' h]

private theorem rf_finish {g rD num rhs : ℕ} (hg : 0 < g) (hr : 0 < rD)
    (h : g * rD * rhs = g * num) : Nat.div num rD = rhs := by
  have h1 : rD * rhs = num := Nat.eq_of_mul_eq_mul_left hg (by rwa [← Nat.mul_assoc])
  change num / rD = rhs
  rw [← h1, Nat.mul_div_cancel_left _ hr]

private theorem rf_finish1 {g num rhs : ℕ} (hg : 0 < g)
    (h : g * rhs = g * num) : num = rhs :=
  (Nat.eq_of_mul_eq_mul_left hg h).symm

private theorem rf_ble_B (q : ℕ) : Nat.ble 6 (q + 6) = true :=
  Nat.ble_eq.mpr (by omega)

private theorem rf_sub_B (q : ℕ) : Nat.sub (q + 6) 6 = q := by
  change (q + 6) - 6 = q; omega

private theorem rf_add_def (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem rf_mul_def (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem rf_sub_def (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem rf_div_def (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem rf_mod_def (a b : ℕ) : Nat.mod a b = a % b := rfl

private theorem rf_s3_2 (q c rest : ℕ) : 6 * ((q + 2) * (q + 3) * (q + 4) / 6 * c + rest) = (q + 2) * (q + 3) * (q + 4) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 2))
private theorem rf_s3_3 (q c rest : ℕ) : 6 * ((q + 3) * (q + 4) * (q + 5) / 6 * c + rest) = (q + 3) * (q + 4) * (q + 5) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 3))
private theorem rf_s3_4 (q c rest : ℕ) : 6 * ((q + 4) * (q + 5) * (q + 6) / 6 * c + rest) = (q + 4) * (q + 5) * (q + 6) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 4))
private theorem rf_s3_5 (q c rest : ℕ) : 6 * ((q + 5) * (q + 6) * (q + 7) / 6 * c + rest) = (q + 5) * (q + 6) * (q + 7) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 5))
private theorem rf_s3_6 (q c rest : ℕ) : 6 * ((q + 6) * (q + 7) * (q + 8) / 6 * c + rest) = (q + 6) * (q + 7) * (q + 8) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 6))
private theorem rf_s3_7 (q c rest : ℕ) : 6 * ((q + 7) * (q + 8) * (q + 9) / 6 * c + rest) = (q + 7) * (q + 8) * (q + 9) * c + 6 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd3 (q + 7))
private theorem rf_u3 (c0 c1 c2 c3 c4 c5 g rD a0 a1 a2 a3 q : ℕ)
    (hg : 0 < g) (hr : 0 < rD) (hD : g * rD = 6)
    (h0 : 504 * c0 + 336 * c1 + 210 * c2 + 120 * c3 + 60 * c4 + 24 * c5 = g * a0)
    (h1 : 191 * c0 + 146 * c1 + 107 * c2 + 74 * c3 + 47 * c4 + 26 * c5 = g * a1)
    (h2 : 24 * c0 + 21 * c1 + 18 * c2 + 15 * c3 + 12 * c4 + 9 * c5 = g * a2)
    (h3 : c0 + c1 + c2 + c3 + c4 + c5 = g * a3)
    : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (a3) q)) q)) q)) rD = (chooseFast 3 (q + 6) * c0 + (chooseFast 3 (q + 5) * c1 + (chooseFast 3 (q + 4) * c2 + (chooseFast 3 (q + 3) * c3 + (chooseFast 3 (q + 2) * c4 + (chooseFast 3 (q + 1) * c5 + 0)))))) := by
  apply rf_finish hg hr
  rw [hD]
  dsimp only [chooseFast]
  simp only [rf_s3_2, rf_s3_3, rf_s3_4, rf_s3_5, rf_s3_6, rf_s3_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (504 * c0 + 336 * c1 + 210 * c2 + 120 * c3 + 60 * c4 + 24 * c5) + (191 * c0 + 146 * c1 + 107 * c2 + 74 * c3 + 47 * c4 + 26 * c5) * q + (24 * c0 + 21 * c1 + 18 * c2 + 15 * c3 + 12 * c4 + 9 * c5) * q ^ 2 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 3 := by ring
       _ = (g * a0) + (g * a1) * q + (g * a2) * q ^ 2 + (g * a3) * q ^ 3 := by rw [h0, h1, h2, h3]
       _ = _ := by ring

private theorem rf_u3_1 (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 q : ℕ)
    (h0 : 504 * c0 + 336 * c1 + 210 * c2 + 120 * c3 + 60 * c4 + 24 * c5 = 6 * a0)
    (h1 : 191 * c0 + 146 * c1 + 107 * c2 + 74 * c3 + 47 * c4 + 26 * c5 = 6 * a1)
    (h2 : 24 * c0 + 21 * c1 + 18 * c2 + 15 * c3 + 12 * c4 + 9 * c5 = 6 * a2)
    (h3 : c0 + c1 + c2 + c3 + c4 + c5 = 6 * a3)
    : Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (a3) q)) q)) q) = (chooseFast 3 (q + 6) * c0 + (chooseFast 3 (q + 5) * c1 + (chooseFast 3 (q + 4) * c2 + (chooseFast 3 (q + 3) * c3 + (chooseFast 3 (q + 2) * c4 + (chooseFast 3 (q + 1) * c5 + 0)))))) := by
  apply rf_finish1 (g := 6) (Nat.succ_pos 5)
  dsimp only [chooseFast]
  simp only [rf_s3_2, rf_s3_3, rf_s3_4, rf_s3_5, rf_s3_6, rf_s3_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (504 * c0 + 336 * c1 + 210 * c2 + 120 * c3 + 60 * c4 + 24 * c5) + (191 * c0 + 146 * c1 + 107 * c2 + 74 * c3 + 47 * c4 + 26 * c5) * q + (24 * c0 + 21 * c1 + 18 * c2 + 15 * c3 + 12 * c4 + 9 * c5) * q ^ 2 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 3 := by ring
       _ = (6 * a0) + (6 * a1) * q + (6 * a2) * q ^ 2 + (6 * a3) * q ^ 3 := by rw [h0, h1, h2, h3]
       _ = _ := by ring

private theorem rf_s4_2 (q c rest : ℕ) : 24 * ((q + 2) * (q + 3) * (q + 4) * (q + 5) / 24 * c + rest) = (q + 2) * (q + 3) * (q + 4) * (q + 5) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 2))
private theorem rf_s4_3 (q c rest : ℕ) : 24 * ((q + 3) * (q + 4) * (q + 5) * (q + 6) / 24 * c + rest) = (q + 3) * (q + 4) * (q + 5) * (q + 6) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 3))
private theorem rf_s4_4 (q c rest : ℕ) : 24 * ((q + 4) * (q + 5) * (q + 6) * (q + 7) / 24 * c + rest) = (q + 4) * (q + 5) * (q + 6) * (q + 7) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 4))
private theorem rf_s4_5 (q c rest : ℕ) : 24 * ((q + 5) * (q + 6) * (q + 7) * (q + 8) / 24 * c + rest) = (q + 5) * (q + 6) * (q + 7) * (q + 8) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 5))
private theorem rf_s4_6 (q c rest : ℕ) : 24 * ((q + 6) * (q + 7) * (q + 8) * (q + 9) / 24 * c + rest) = (q + 6) * (q + 7) * (q + 8) * (q + 9) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 6))
private theorem rf_s4_7 (q c rest : ℕ) : 24 * ((q + 7) * (q + 8) * (q + 9) * (q + 10) / 24 * c + rest) = (q + 7) * (q + 8) * (q + 9) * (q + 10) * c + 24 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd4 (q + 7))
private theorem rf_u4 (c0 c1 c2 c3 c4 c5 g rD a0 a1 a2 a3 a4 q : ℕ)
    (hg : 0 < g) (hr : 0 < rD) (hD : g * rD = 24)
    (h0 : 5040 * c0 + 3024 * c1 + 1680 * c2 + 840 * c3 + 360 * c4 + 120 * c5 = g * a0)
    (h1 : 2414 * c0 + 1650 * c1 + 1066 * c2 + 638 * c3 + 342 * c4 + 154 * c5 = g * a1)
    (h2 : 431 * c0 + 335 * c1 + 251 * c2 + 179 * c3 + 119 * c4 + 71 * c5 = g * a2)
    (h3 : 34 * c0 + 30 * c1 + 26 * c2 + 22 * c3 + 18 * c4 + 14 * c5 = g * a3)
    (h4 : c0 + c1 + c2 + c3 + c4 + c5 = g * a4)
    : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (a4) q)) q)) q)) q)) rD = (chooseFast 4 (q + 6) * c0 + (chooseFast 4 (q + 5) * c1 + (chooseFast 4 (q + 4) * c2 + (chooseFast 4 (q + 3) * c3 + (chooseFast 4 (q + 2) * c4 + (chooseFast 4 (q + 1) * c5 + 0)))))) := by
  apply rf_finish hg hr
  rw [hD]
  dsimp only [chooseFast]
  simp only [rf_s4_2, rf_s4_3, rf_s4_4, rf_s4_5, rf_s4_6, rf_s4_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (5040 * c0 + 3024 * c1 + 1680 * c2 + 840 * c3 + 360 * c4 + 120 * c5) + (2414 * c0 + 1650 * c1 + 1066 * c2 + 638 * c3 + 342 * c4 + 154 * c5) * q + (431 * c0 + 335 * c1 + 251 * c2 + 179 * c3 + 119 * c4 + 71 * c5) * q ^ 2 + (34 * c0 + 30 * c1 + 26 * c2 + 22 * c3 + 18 * c4 + 14 * c5) * q ^ 3 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 4 := by ring
       _ = (g * a0) + (g * a1) * q + (g * a2) * q ^ 2 + (g * a3) * q ^ 3 + (g * a4) * q ^ 4 := by rw [h0, h1, h2, h3, h4]
       _ = _ := by ring

private theorem rf_u4_1 (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 q : ℕ)
    (h0 : 5040 * c0 + 3024 * c1 + 1680 * c2 + 840 * c3 + 360 * c4 + 120 * c5 = 24 * a0)
    (h1 : 2414 * c0 + 1650 * c1 + 1066 * c2 + 638 * c3 + 342 * c4 + 154 * c5 = 24 * a1)
    (h2 : 431 * c0 + 335 * c1 + 251 * c2 + 179 * c3 + 119 * c4 + 71 * c5 = 24 * a2)
    (h3 : 34 * c0 + 30 * c1 + 26 * c2 + 22 * c3 + 18 * c4 + 14 * c5 = 24 * a3)
    (h4 : c0 + c1 + c2 + c3 + c4 + c5 = 24 * a4)
    : Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (a4) q)) q)) q)) q) = (chooseFast 4 (q + 6) * c0 + (chooseFast 4 (q + 5) * c1 + (chooseFast 4 (q + 4) * c2 + (chooseFast 4 (q + 3) * c3 + (chooseFast 4 (q + 2) * c4 + (chooseFast 4 (q + 1) * c5 + 0)))))) := by
  apply rf_finish1 (g := 24) (Nat.succ_pos 23)
  dsimp only [chooseFast]
  simp only [rf_s4_2, rf_s4_3, rf_s4_4, rf_s4_5, rf_s4_6, rf_s4_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (5040 * c0 + 3024 * c1 + 1680 * c2 + 840 * c3 + 360 * c4 + 120 * c5) + (2414 * c0 + 1650 * c1 + 1066 * c2 + 638 * c3 + 342 * c4 + 154 * c5) * q + (431 * c0 + 335 * c1 + 251 * c2 + 179 * c3 + 119 * c4 + 71 * c5) * q ^ 2 + (34 * c0 + 30 * c1 + 26 * c2 + 22 * c3 + 18 * c4 + 14 * c5) * q ^ 3 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 4 := by ring
       _ = (24 * a0) + (24 * a1) * q + (24 * a2) * q ^ 2 + (24 * a3) * q ^ 3 + (24 * a4) * q ^ 4 := by rw [h0, h1, h2, h3, h4]
       _ = _ := by ring

private theorem rf_s5_2 (q c rest : ℕ) : 120 * ((q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) / 120 * c + rest) = (q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 2))
private theorem rf_s5_3 (q c rest : ℕ) : 120 * ((q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7) / 120 * c + rest) = (q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 3))
private theorem rf_s5_4 (q c rest : ℕ) : 120 * ((q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8) / 120 * c + rest) = (q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 4))
private theorem rf_s5_5 (q c rest : ℕ) : 120 * ((q + 5) * (q + 6) * (q + 7) * (q + 8) * (q + 9) / 120 * c + rest) = (q + 5) * (q + 6) * (q + 7) * (q + 8) * (q + 9) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 5))
private theorem rf_s5_6 (q c rest : ℕ) : 120 * ((q + 6) * (q + 7) * (q + 8) * (q + 9) * (q + 10) / 120 * c + rest) = (q + 6) * (q + 7) * (q + 8) * (q + 9) * (q + 10) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 6))
private theorem rf_s5_7 (q c rest : ℕ) : 120 * ((q + 7) * (q + 8) * (q + 9) * (q + 10) * (q + 11) / 120 * c + rest) = (q + 7) * (q + 8) * (q + 9) * (q + 10) * (q + 11) * c + 120 * rest := rf_step (by simpa only [Nat.add_assoc] using rf_dvd5 (q + 7))
private theorem rf_u5 (c0 c1 c2 c3 c4 c5 g rD a0 a1 a2 a3 a4 a5 q : ℕ)
    (hg : 0 < g) (hr : 0 < rD) (hD : g * rD = 120)
    (h0 : 55440 * c0 + 30240 * c1 + 15120 * c2 + 6720 * c3 + 2520 * c4 + 720 * c5 = g * a0)
    (h1 : 31594 * c0 + 19524 * c1 + 11274 * c2 + 5944 * c3 + 2754 * c4 + 1044 * c5 = g * a1)
    (h2 : 7155 * c0 + 5000 * c1 + 3325 * c2 + 2070 * c3 + 1175 * c4 + 580 * c5 = g * a2)
    (h3 : 805 * c0 + 635 * c1 + 485 * c2 + 355 * c3 + 245 * c4 + 155 * c5 = g * a3)
    (h4 : 45 * c0 + 40 * c1 + 35 * c2 + 30 * c3 + 25 * c4 + 20 * c5 = g * a4)
    (h5 : c0 + c1 + c2 + c3 + c4 + c5 = g * a5)
    : Nat.div (Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q)) rD = (chooseFast 5 (q + 6) * c0 + (chooseFast 5 (q + 5) * c1 + (chooseFast 5 (q + 4) * c2 + (chooseFast 5 (q + 3) * c3 + (chooseFast 5 (q + 2) * c4 + (chooseFast 5 (q + 1) * c5 + 0)))))) := by
  apply rf_finish hg hr
  rw [hD]
  dsimp only [chooseFast]
  simp only [rf_s5_2, rf_s5_3, rf_s5_4, rf_s5_5, rf_s5_6, rf_s5_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (55440 * c0 + 30240 * c1 + 15120 * c2 + 6720 * c3 + 2520 * c4 + 720 * c5) + (31594 * c0 + 19524 * c1 + 11274 * c2 + 5944 * c3 + 2754 * c4 + 1044 * c5) * q + (7155 * c0 + 5000 * c1 + 3325 * c2 + 2070 * c3 + 1175 * c4 + 580 * c5) * q ^ 2 + (805 * c0 + 635 * c1 + 485 * c2 + 355 * c3 + 245 * c4 + 155 * c5) * q ^ 3 + (45 * c0 + 40 * c1 + 35 * c2 + 30 * c3 + 25 * c4 + 20 * c5) * q ^ 4 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 5 := by ring
       _ = (g * a0) + (g * a1) * q + (g * a2) * q ^ 2 + (g * a3) * q ^ 3 + (g * a4) * q ^ 4 + (g * a5) * q ^ 5 := by rw [h0, h1, h2, h3, h4, h5]
       _ = _ := by ring

private theorem rf_u5_1 (c0 c1 c2 c3 c4 c5 a0 a1 a2 a3 a4 a5 q : ℕ)
    (h0 : 55440 * c0 + 30240 * c1 + 15120 * c2 + 6720 * c3 + 2520 * c4 + 720 * c5 = 120 * a0)
    (h1 : 31594 * c0 + 19524 * c1 + 11274 * c2 + 5944 * c3 + 2754 * c4 + 1044 * c5 = 120 * a1)
    (h2 : 7155 * c0 + 5000 * c1 + 3325 * c2 + 2070 * c3 + 1175 * c4 + 580 * c5 = 120 * a2)
    (h3 : 805 * c0 + 635 * c1 + 485 * c2 + 355 * c3 + 245 * c4 + 155 * c5 = 120 * a3)
    (h4 : 45 * c0 + 40 * c1 + 35 * c2 + 30 * c3 + 25 * c4 + 20 * c5 = 120 * a4)
    (h5 : c0 + c1 + c2 + c3 + c4 + c5 = 120 * a5)
    : Nat.add a0 (Nat.mul (Nat.add a1 (Nat.mul (Nat.add a2 (Nat.mul (Nat.add a3 (Nat.mul (Nat.add a4 (Nat.mul (a5) q)) q)) q)) q)) q) = (chooseFast 5 (q + 6) * c0 + (chooseFast 5 (q + 5) * c1 + (chooseFast 5 (q + 4) * c2 + (chooseFast 5 (q + 3) * c3 + (chooseFast 5 (q + 2) * c4 + (chooseFast 5 (q + 1) * c5 + 0)))))) := by
  apply rf_finish1 (g := 120) (Nat.succ_pos 119)
  dsimp only [chooseFast]
  simp only [rf_s5_2, rf_s5_3, rf_s5_4, rf_s5_5, rf_s5_6, rf_s5_7]
  simp only [Nat.mul_zero, Nat.add_zero, rf_add_def, rf_mul_def]
  calc _ = (55440 * c0 + 30240 * c1 + 15120 * c2 + 6720 * c3 + 2520 * c4 + 720 * c5) + (31594 * c0 + 19524 * c1 + 11274 * c2 + 5944 * c3 + 2754 * c4 + 1044 * c5) * q + (7155 * c0 + 5000 * c1 + 3325 * c2 + 2070 * c3 + 1175 * c4 + 580 * c5) * q ^ 2 + (805 * c0 + 635 * c1 + 485 * c2 + 355 * c3 + 245 * c4 + 155 * c5) * q ^ 3 + (45 * c0 + 40 * c1 + 35 * c2 + 30 * c3 + 25 * c4 + 20 * c5) * q ^ 4 + (c0 + c1 + c2 + c3 + c4 + c5) * q ^ 5 := by ring
       _ = (120 * a0) + (120 * a1) * q + (120 * a2) * q ^ 2 + (120 * a3) * q ^ 3 + (120 * a4) * q ^ 4 + (120 * a5) * q ^ 5 := by rw [h0, h1, h2, h3, h4, h5]
       _ = _ := by ring


private def tabMain0x0F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 27328 (Nat.mul (Nat.add 12472 (Nat.mul (Nat.add 1896 (Nat.mul (96) q)) q)) q)
    | 1 => Nat.add 29456 (Nat.mul (Nat.add 13112 (Nat.mul (Nat.add 1944 (Nat.mul (96) q)) q)) q)
    | 2 => Nat.add 31696 (Nat.mul (Nat.add 13768 (Nat.mul (Nat.add 1992 (Nat.mul (96) q)) q)) q)
    | 3 => Nat.add 34048 (Nat.mul (Nat.add 14440 (Nat.mul (Nat.add 2040 (Nat.mul (96) q)) q)) q)
    | 4 => Nat.add 36512 (Nat.mul (Nat.add 15128 (Nat.mul (Nat.add 2088 (Nat.mul (96) q)) q)) q)
    | 5 => Nat.add 39088 (Nat.mul (Nat.add 15832 (Nat.mul (Nat.add 2136 (Nat.mul (96) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 16 | 1 => 368 | 2 => 1632 | 3 => 4384 | 4 => 9200 | 5 => 16656 | _ => 0
    | 1 => match n with | 0 => 32 | 1 => 496 | 2 => 1968 | 3 => 5024 | 4 => 10240 | 5 => 18192 | _ => 0
    | 2 => match n with | 0 => 64 | 1 => 656 | 2 => 2352 | 3 => 5728 | 4 => 11360 | 5 => 19824 | _ => 0
    | 3 => match n with | 0 => 112 | 1 => 848 | 2 => 2784 | 3 => 6496 | 4 => 12560 | 5 => 21552 | _ => 0
    | 4 => match n with | 0 => 176 | 1 => 1072 | 2 => 3264 | 3 => 7328 | 4 => 13840 | 5 => 23376 | _ => 0
    | 5 => match n with | 0 => 256 | 1 => 1328 | 2 => 3792 | 3 => 8224 | 4 => 15200 | 5 => 25296 | _ => 0
    | _ => 0

private theorem tabMain0x0F_eq (n i : ℕ) : (tabMain0x0F n i, 0) = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain0x0F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u3_1 16 304 256 0 0 0 27328 12472 1896 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 32 368 176 0 0 0 29456 13112 1944 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 64 400 112 0 0 0 31696 13768 1992 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 112 400 64 0 0 0 34048 14440 2040 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 176 368 32 0 0 0 36512 15128 2088 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 256 304 16 0 0 0 39088 15832 2136 96 q rfl rfl rfl rfl) rfl
    · rfl

private def tabMain0x1F (n i : ℕ) : Note :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 3, Nat.div (Nat.add 453768 (Nat.mul (Nat.add 263729 (Nat.mul (Nat.add 57332 (Nat.mul (Nat.add 5524 (Nat.mul (199) q)) q)) q)) q)) 3)
    | 1 => (Nat.div (Nat.add 10920 (Nat.mul (Nat.add 8294 (Nat.mul (Nat.add 2327 (Nat.mul (Nat.add 286 (Nat.mul (13) q)) q)) q)) q)) 12, Nat.div (Nat.add 2004240 (Nat.mul (Nat.add 1138682 (Nat.mul (Nat.add 242075 (Nat.mul (Nat.add 22822 (Nat.mul (805) q)) q)) q)) q)) 12)
    | 2 => (Nat.div (Nat.add 4200 (Nat.mul (Nat.add 3190 (Nat.mul (Nat.add 895 (Nat.mul (Nat.add 110 (Nat.mul (5) q)) q)) q)) q)) 4, Nat.div (Nat.add 733712 (Nat.mul (Nat.add 407258 (Nat.mul (Nat.add 84611 (Nat.mul (Nat.add 7798 (Nat.mul (269) q)) q)) q)) q)) 4)
    | 3 => (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q), Nat.add 200648 (Nat.mul (Nat.add 108793 (Nat.mul (Nat.add 22080 (Nat.mul (Nat.add 1988 (Nat.mul (67) q)) q)) q)) q))
    | 4 => (Nat.div (Nat.add 1680 (Nat.mul (Nat.add 1276 (Nat.mul (Nat.add 358 (Nat.mul (Nat.add 44 (Nat.mul (2) q)) q)) q)) q)) 3, Nat.div (Nat.add 657048 (Nat.mul (Nat.add 348139 (Nat.mul (Nat.add 69043 (Nat.mul (Nat.add 6074 (Nat.mul (200) q)) q)) q)) q)) 3)
    | 5 => (Nat.div (Nat.add 4200 (Nat.mul (Nat.add 3190 (Nat.mul (Nat.add 895 (Nat.mul (Nat.add 110 (Nat.mul (5) q)) q)) q)) q)) 12, Nat.div (Nat.add 2864400 (Nat.mul (Nat.add 1484218 (Nat.mul (Nat.add 287827 (Nat.mul (Nat.add 24758 (Nat.mul (797) q)) q)) q)) q)) 12)
    | _ => (0, 0)
  | false =>
    match i with
    | 0 => match n with | 0 => (0, 22) | 1 => (0, 766) | 2 => (0, 4524) | 3 => (8, 15180) | 4 => (40, 38210) | 5 => (120, 80682) | _ => (0, 0)
    | 1 => match n with | 0 => (0, 48) | 1 => (0, 1090) | 2 => (0, 5682) | 3 => (26, 17990) | 4 => (130, 43790) | 5 => (390, 90468) | _ => (0, 0)
    | 2 => match n with | 0 => (0, 104) | 1 => (0, 1518) | 2 => (0, 7062) | 3 => (30, 21170) | 4 => (150, 49890) | 5 => (450, 100884) | _ => (0, 0)
    | 3 => match n with | 0 => (0, 194) | 1 => (0, 2058) | 2 => (0, 8676) | 3 => (24, 24740) | 4 => (120, 56550) | 5 => (360, 112014) | _ => (0, 0)
    | 4 => match n with | 0 => (0, 326) | 1 => (0, 2726) | 2 => (0, 10548) | 3 => (16, 28740) | 4 => (80, 63850) | 5 => (240, 124026) | _ => (0, 0)
    | 5 => match n with | 0 => (0, 504) | 1 => (0, 3530) | 2 => (0, 12690) | 3 => (10, 33190) | 4 => (50, 71830) | 5 => (150, 137004) | _ => (0, 0)
    | _ => (0, 0)

private theorem tabMain0x1F_eq (n i : ℕ) : tabMain0x1F n i = toneAt 4 n [[(0, 22), (0, 656), (0, 914), (8, 0)], [(0, 48), (0, 850), (0, 712), (26, 0)], [(0, 104), (0, 998), (0, 512), (30, 0)], [(0, 194), (0, 1088), (0, 326), (24, 0)], [(0, 326), (0, 1096), (0, 178), (16, 0)], [(0, 504), (0, 1010), (0, 80), (10, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain0x1F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u4 0 0 0 8 0 0 8 3 840 638 179 22 1 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl) (rf_u4 22 656 914 0 0 0 8 3 453768 263729 57332 5524 199 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 26 0 0 2 12 10920 8294 2327 286 13 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl) (rf_u4 48 850 712 0 0 0 2 12 2004240 1138682 242075 22822 805 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 30 0 0 6 4 4200 3190 895 110 5 q (Nat.succ_pos 5) (Nat.succ_pos 3) rfl rfl rfl rfl rfl rfl) (rf_u4 104 998 512 0 0 0 6 4 733712 407258 84611 7798 269 q (Nat.succ_pos 5) (Nat.succ_pos 3) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4_1 0 0 0 24 0 0 840 638 179 22 1 q rfl rfl rfl rfl rfl) (rf_u4_1 194 1088 326 0 0 0 200648 108793 22080 1988 67 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 16 0 0 8 3 1680 1276 358 44 2 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl) (rf_u4 326 1096 178 0 0 0 8 3 657048 348139 69043 6074 200 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 10 0 0 2 12 4200 3190 895 110 5 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl) (rf_u4 504 1010 80 0 0 0 2 12 2864400 1484218 287827 24758 797 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain0x2F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 33547920 (Nat.mul (Nat.add 24914998 (Nat.mul (Nat.add 7397355 (Nat.mul (Nat.add 1097540 (Nat.mul (Nat.add 81375 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 37906260 (Nat.mul (Nat.add 27472418 (Nat.mul (Nat.add 7959705 (Nat.mul (Nat.add 1152460 (Nat.mul (Nat.add 83385 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 2 => Nat.div (Nat.add 42713580 (Nat.mul (Nat.add 30223828 (Nat.mul (Nat.add 8549985 (Nat.mul (Nat.add 1208720 (Nat.mul (Nat.add 85395 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 3 => Nat.div (Nat.add 47993400 (Nat.mul (Nat.add 33175948 (Nat.mul (Nat.add 9168675 (Nat.mul (Nat.add 1266320 (Nat.mul (Nat.add 87405 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 4 => Nat.div (Nat.add 53785620 (Nat.mul (Nat.add 36339938 (Nat.mul (Nat.add 9816555 (Nat.mul (Nat.add 1325260 (Nat.mul (Nat.add 89415 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 5 => Nat.div (Nat.add 60115440 (Nat.mul (Nat.add 39722758 (Nat.mul (Nat.add 10494105 (Nat.mul (Nat.add 1385540 (Nat.mul (Nat.add 91425 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 6 | 1 => 603 | 2 => 6086 | 3 => 29180 | 4 => 95864 | 5 => 250195 | _ => 0
    | 1 => match n with | 0 => 17 | 1 => 957 | 2 => 8185 | 3 => 36300 | 4 => 113959 | 5 => 288701 | _ => 0
    | 2 => match n with | 0 => 46 | 1 => 1474 | 2 => 10853 | 3 => 44790 | 4 => 134754 | 5 => 331900 | _ => 0
    | 3 => match n with | 0 => 101 | 1 => 2186 | 2 => 14162 | 3 => 54778 | 4 => 158449 | 5 => 380080 | _ => 0
    | 4 => match n with | 0 => 199 | 1 => 3153 | 2 => 18241 | 3 => 66488 | 4 => 185389 | 5 => 433733 | _ => 0
    | 5 => match n with | 0 => 352 | 1 => 4415 | 2 => 23174 | 3 => 80064 | 4 => 215794 | 5 => 493171 | _ => 0
    | _ => 0

private theorem tabMain0x2F_eq (n i : ℕ) : (tabMain0x2F n i, 0) = toneAt 5 n [[(6, 0), (567, 0), (2558, 0), (1589, 0), (104, 0)], [(17, 0), (855, 0), (2698, 0), (1205, 0), (49, 0)], [(46, 0), (1198, 0), (2699, 0), (862, 0), (19, 0)], [(101, 0), (1580, 0), (2561, 0), (576, 0), (6, 0)], [(199, 0), (1959, 0), (2308, 0), (357, 0), (1, 0)], [(352, 0), (2303, 0), (1964, 0), (205, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain0x2F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 6 567 2558 1589 104 0 2 60 33547920 24914998 7397355 1097540 81375 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 17 855 2698 1205 49 0 2 60 37906260 27472418 7959705 1152460 83385 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 46 1198 2699 862 19 0 2 60 42713580 30223828 8549985 1208720 85395 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 101 1580 2561 576 6 0 2 60 47993400 33175948 9168675 1266320 87405 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 199 1959 2308 357 1 0 2 60 53785620 36339938 9816555 1325260 89415 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 352 2303 1964 205 0 0 2 60 60115440 39722758 10494105 1385540 91425 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabMain0x3F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 5880 (Nat.mul (Nat.add 3542 (Nat.mul (Nat.add 799 (Nat.mul (Nat.add 80 (Nat.mul (3) q)) q)) q)) q)
    | 1 => Nat.add 7154 (Nat.mul (Nat.add 4102 (Nat.mul (Nat.add 881 (Nat.mul (Nat.add 84 (Nat.mul (3) q)) q)) q)) q)
    | 2 => Nat.add 8624 (Nat.mul (Nat.add 4718 (Nat.mul (Nat.add 967 (Nat.mul (Nat.add 88 (Nat.mul (3) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 20 | 2 => 144 | 3 => 528 | 4 => 1400 | 5 => 3060 | _ => 0
    | 1 => match n with | 0 => 2 | 1 => 44 | 2 => 234 | 3 => 752 | 4 => 1850 | 5 => 3852 | _ => 0
    | 2 => match n with | 0 => 8 | 1 => 84 | 2 => 360 | 3 => 1040 | 4 => 2400 | 5 => 4788 | _ => 0
    | _ => 0

private theorem tabMain0x3F_eq (n i : ℕ) : (0, tabMain0x3F n i) = toneAt 4 n [[(0, 0), (0, 20), (0, 44), (0, 8)], [(0, 2), (0, 34), (0, 34), (0, 2)], [(0, 8), (0, 44), (0, 20)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain0x3F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u4_1 0 20 44 8 0 0 5880 3542 799 80 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 2 34 34 2 0 0 7154 4102 881 84 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 8 44 20 0 0 0 8624 4718 967 88 3 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain0x4F (n i : ℕ) : Note :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => (Nat.div (Nat.add 30240 (Nat.mul (Nat.add 19524 (Nat.mul (Nat.add 5000 (Nat.mul (Nat.add 635 (Nat.mul (Nat.add 40 (Nat.mul (1) q)) q)) q)) q)) q)) 30, Nat.div (Nat.add 460740 (Nat.mul (Nat.add 369998 (Nat.mul (Nat.add 118270 (Nat.mul (Nat.add 18815 (Nat.mul (Nat.add 1490 (Nat.mul (47) q)) q)) q)) q)) q)) 60)
    | 1 => (Nat.div (Nat.add 55440 (Nat.mul (Nat.add 31594 (Nat.mul (Nat.add 7155 (Nat.mul (Nat.add 805 (Nat.mul (Nat.add 45 (Nat.mul (1) q)) q)) q)) q)) q)) 120, Nat.div (Nat.add 1101240 (Nat.mul (Nat.add 849774 (Nat.mul (Nat.add 260685 (Nat.mul (Nat.add 39755 (Nat.mul (Nat.add 3015 (Nat.mul (91) q)) q)) q)) q)) q)) 120)
    | 2 => (Nat.div (Nat.add 55440 (Nat.mul (Nat.add 31594 (Nat.mul (Nat.add 7155 (Nat.mul (Nat.add 805 (Nat.mul (Nat.add 45 (Nat.mul (1) q)) q)) q)) q)) q)) 40, Nat.div (Nat.add 1513680 (Nat.mul (Nat.add 1095202 (Nat.mul (Nat.add 315945 (Nat.mul (Nat.add 45425 (Nat.mul (Nat.add 3255 (Nat.mul (93) q)) q)) q)) q)) q)) 120)
    | _ => (0, 0)
  | false =>
    match i with
    | 0 => match n with | 0 => (0, 0) | 1 => (4, 0) | 2 => (24, 37) | 3 => (84, 274) | 4 => (224, 1094) | 5 => (504, 3194) | _ => (0, 0)
    | 1 => match n with | 0 => (1, 0) | 1 => (6, 1) | 2 => (21, 62) | 3 => (56, 390) | 4 => (126, 1431) | 5 => (252, 3961) | _ => (0, 0)
    | 2 => match n with | 0 => (3, 0) | 1 => (18, 16) | 2 => (63, 157) | 3 => (168, 718) | 4 => (378, 2273) | 5 => (756, 5768) | _ => (0, 0)
    | _ => (0, 0)

private theorem tabMain0x4F_eq (n i : ℕ) : tabMain0x4F n i = toneAt 5 n [[(0, 0), (4, 0), (0, 37), (0, 52), (0, 5)], [(1, 0), (0, 1), (0, 56), (0, 33), (0, 1)], [(3, 0), (0, 16), (0, 61), (0, 16)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain0x4F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext (rf_u5 0 4 0 0 0 0 4 30 30240 19524 5000 635 40 1 q (Nat.succ_pos 3) (Nat.succ_pos 29) rfl rfl rfl rfl rfl rfl rfl) (rf_u5 0 0 37 52 5 0 2 60 460740 369998 118270 18815 1490 47 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u5 1 0 0 0 0 0 1 120 55440 31594 7155 805 45 1 q (Nat.succ_pos 0) (Nat.succ_pos 119) rfl rfl rfl rfl rfl rfl rfl) (rf_u5 0 1 56 33 1 0 1 120 1101240 849774 260685 39755 3015 91 q (Nat.succ_pos 0) (Nat.succ_pos 119) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u5 3 0 0 0 0 0 3 40 55440 31594 7155 805 45 1 q (Nat.succ_pos 2) (Nat.succ_pos 39) rfl rfl rfl rfl rfl rfl rfl) (rf_u5 0 16 61 16 0 0 1 120 1513680 1095202 315945 45425 3255 93 q (Nat.succ_pos 0) (Nat.succ_pos 119) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain0x5F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 55440 (Nat.mul (Nat.add 41226 (Nat.mul (Nat.add 12255 (Nat.mul (Nat.add 1820 (Nat.mul (Nat.add 135 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 78960 (Nat.mul (Nat.add 54806 (Nat.mul (Nat.add 15185 (Nat.mul (Nat.add 2100 (Nat.mul (Nat.add 145 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 1 | 2 => 10 | 3 => 48 | 4 => 158 | 5 => 413 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 3 | 2 => 22 | 3 => 88 | 4 => 258 | 5 => 623 | _ => 0
    | _ => 0

private theorem tabMain0x5F_eq (n i : ℕ) : (0, tabMain0x5F n i) = toneAt 5 n [[(0, 0), (0, 1), (0, 4), (0, 3)], [(0, 0), (0, 3), (0, 4), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · dsimp only [tabMain0x5F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|i
    · exact Prod.ext rfl (rf_u5 0 1 4 3 0 0 2 60 55440 41226 12255 1820 135 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 3 4 1 0 0 2 60 78960 54806 15185 2100 145 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalMain0 (n m : ℕ) : Note :=
  let c1 := Nat.add n 1
  let c2 := Nat.div (Nat.mul c1 (Nat.add n 2)) 2
  let q6 := Nat.div m 6
  let r6 := Nat.mod m 6
  let v0 := Nat.mul c2 (tabMain0x0F q6 r6)
  let v2 := tabMain0x2F q6 r6
  let t1 := tabMain0x1F q6 r6
  let pA := Nat.add (Nat.add v0 (Nat.mul c1 t1.1)) v2
  let nA := Nat.mul c1 t1.2
  match Nat.ble (Nat.mul 3 n) m with
  | false => (pA, nA)
  | true =>
    let d3 := Nat.sub m (Nat.mul 3 n)
    let q3 := Nat.div d3 3
    let r3 := Nat.mod d3 3
    let n3 := Nat.mul c1 (tabMain0x3F q3 r3)
    let t4 := tabMain0x4F q3 r3
    let pB := Nat.add pA t4.1
    let nB := Nat.add (Nat.add nA n3) t4.2
    match Nat.ble (Nat.mul 4 n) m with
    | false => (pB, nB)
    | true =>
      let d4 := Nat.sub m (Nat.mul 4 n)
      let n5 := tabMain0x5F (Nat.div d4 2) (Nat.mod d4 2)
      (pB, Nat.add nB n5)

theorem evalMain0_eq (n m : ℕ) : evalMain0 n m = applyChannels n m mainLane0 := by
  have h0 := tabMain0x0F_eq (m / 6) (m % 6)
  have h1 := tabMain0x1F_eq (m / 6) (m % 6)
  have h2 := tabMain0x2F_eq (m / 6) (m % 6)
  have h3 := tabMain0x3F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h4 := tabMain0x4F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h5 := tabMain0x5F_eq ((m - 4 * n) / 2) ((m - 4 * n) % 2)
  dsimp only [evalMain0, applyChannels, mainLane0, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
    try (refine Prod.ext ?_ ?_ <;> ring)
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      simp [hle1, hle2, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)

private def tabMain1x0F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 27328 (Nat.mul (Nat.add 12472 (Nat.mul (Nat.add 1896 (Nat.mul (96) q)) q)) q)
    | 1 => Nat.add 29456 (Nat.mul (Nat.add 13112 (Nat.mul (Nat.add 1944 (Nat.mul (96) q)) q)) q)
    | 2 => Nat.add 31696 (Nat.mul (Nat.add 13768 (Nat.mul (Nat.add 1992 (Nat.mul (96) q)) q)) q)
    | 3 => Nat.add 34048 (Nat.mul (Nat.add 14440 (Nat.mul (Nat.add 2040 (Nat.mul (96) q)) q)) q)
    | 4 => Nat.add 36512 (Nat.mul (Nat.add 15128 (Nat.mul (Nat.add 2088 (Nat.mul (96) q)) q)) q)
    | 5 => Nat.add 39088 (Nat.mul (Nat.add 15832 (Nat.mul (Nat.add 2136 (Nat.mul (96) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 16 | 1 => 368 | 2 => 1632 | 3 => 4384 | 4 => 9200 | 5 => 16656 | _ => 0
    | 1 => match n with | 0 => 32 | 1 => 496 | 2 => 1968 | 3 => 5024 | 4 => 10240 | 5 => 18192 | _ => 0
    | 2 => match n with | 0 => 64 | 1 => 656 | 2 => 2352 | 3 => 5728 | 4 => 11360 | 5 => 19824 | _ => 0
    | 3 => match n with | 0 => 112 | 1 => 848 | 2 => 2784 | 3 => 6496 | 4 => 12560 | 5 => 21552 | _ => 0
    | 4 => match n with | 0 => 176 | 1 => 1072 | 2 => 3264 | 3 => 7328 | 4 => 13840 | 5 => 23376 | _ => 0
    | 5 => match n with | 0 => 256 | 1 => 1328 | 2 => 3792 | 3 => 8224 | 4 => 15200 | 5 => 25296 | _ => 0
    | _ => 0

private theorem tabMain1x0F_eq (n i : ℕ) : (tabMain1x0F n i, 0) = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain1x0F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u3_1 16 304 256 0 0 0 27328 12472 1896 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 32 368 176 0 0 0 29456 13112 1944 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 64 400 112 0 0 0 31696 13768 1992 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 112 400 64 0 0 0 34048 14440 2040 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 176 368 32 0 0 0 36512 15128 2088 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 256 304 16 0 0 0 39088 15832 2136 96 q rfl rfl rfl rfl) rfl
    · rfl

private def tabMain1x1F (n i : ℕ) : Note :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => (0, Nat.add 144144 (Nat.mul (Nat.add 84579 (Nat.mul (Nat.add 18577 (Nat.mul (Nat.add 1810 (Nat.mul (66) q)) q)) q)) q))
    | 1 => (0, Nat.add 158746 (Nat.mul (Nat.add 90921 (Nat.mul (Nat.add 19493 (Nat.mul (Nat.add 1854 (Nat.mul (66) q)) q)) q)) q))
    | 2 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 12, Nat.div (Nat.add 2094288 (Nat.mul (Nat.add 1171538 (Nat.mul (Nat.add 245351 (Nat.mul (Nat.add 22798 (Nat.mul (793) q)) q)) q)) q)) 12)
    | 3 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 3, Nat.div (Nat.add 574728 (Nat.mul (Nat.add 314273 (Nat.mul (Nat.add 64352 (Nat.mul (Nat.add 5848 (Nat.mul (199) q)) q)) q)) q)) 3)
    | 4 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 3, Nat.div (Nat.add 628824 (Nat.mul (Nat.add 336155 (Nat.mul (Nat.add 67298 (Nat.mul (Nat.add 5980 (Nat.mul (199) q)) q)) q)) q)) 3)
    | 5 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 4, Nat.div (Nat.add 915152 (Nat.mul (Nat.add 478482 (Nat.mul (Nat.add 93687 (Nat.mul (Nat.add 8142 (Nat.mul (265) q)) q)) q)) q)) 4)
    | _ => (0, 0)
  | false =>
    match i with
    | 0 => match n with | 0 => (0, 18) | 1 => (0, 674) | 2 => (0, 4116) | 3 => (0, 14076) | 4 => (0, 35870) | 5 => (0, 76398) | _ => (0, 0)
    | 1 => match n with | 0 => (0, 40) | 1 => (0, 966) | 2 => (0, 5190) | 3 => (0, 16708) | 4 => (0, 41100) | 5 => (0, 85530) | _ => (0, 0)
    | 2 => match n with | 0 => (0, 88) | 1 => (0, 1354) | 2 => (0, 6474) | 3 => (2, 19710) | 4 => (10, 46910) | 5 => (30, 95508) | _ => (0, 0)
    | 3 => match n with | 0 => (0, 166) | 1 => (0, 1846) | 2 => (0, 7980) | 3 => (8, 23100) | 4 => (40, 53330) | 5 => (120, 106386) | _ => (0, 0)
    | 4 => match n with | 0 => (0, 282) | 1 => (0, 2458) | 2 => (0, 9732) | 3 => (8, 26900) | 4 => (40, 60350) | 5 => (120, 118062) | _ => (0, 0)
    | 5 => match n with | 0 => (0, 440) | 1 => (0, 3198) | 2 => (0, 11742) | 3 => (6, 31130) | 4 => (30, 68010) | 5 => (90, 130620) | _ => (0, 0)
    | _ => (0, 0)

private theorem tabMain1x1F_eq (n i : ℕ) : tabMain1x1F n i = toneAt 4 n [[(0, 18), (0, 584), (0, 926), (0, 56)], [(0, 40), (0, 766), (0, 760), (0, 18)], [(0, 88), (0, 914), (0, 584), (2, 0)], [(0, 166), (0, 1016), (0, 410), (8, 0)], [(0, 282), (0, 1048), (0, 262), (8, 0)], [(0, 440), (0, 998), (0, 152), (6, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain1x1F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rfl) (rf_u4_1 18 584 926 56 0 0 144144 84579 18577 1810 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 40 766 760 18 0 0 158746 90921 19493 1854 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 2 0 0 2 12 840 638 179 22 1 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl) (rf_u4 88 914 584 0 0 0 2 12 2094288 1171538 245351 22798 793 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 8 0 0 8 3 840 638 179 22 1 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl) (rf_u4 166 1016 410 0 0 0 8 3 574728 314273 64352 5848 199 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 8 0 0 8 3 840 638 179 22 1 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl) (rf_u4 282 1048 262 0 0 0 8 3 628824 336155 67298 5980 199 q (Nat.succ_pos 7) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 6 0 0 6 4 840 638 179 22 1 q (Nat.succ_pos 5) (Nat.succ_pos 3) rfl rfl rfl rfl rfl rfl) (rf_u4 440 998 152 0 0 0 6 4 915152 478482 93687 8142 265 q (Nat.succ_pos 5) (Nat.succ_pos 3) rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain1x2F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 31539480 (Nat.mul (Nat.add 23716468 (Nat.mul (Nat.add 7129365 (Nat.mul (Nat.add 1070930 (Nat.mul (Nat.add 80385 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 35690760 (Nat.mul (Nat.add 26182358 (Nat.mul (Nat.add 7678245 (Nat.mul (Nat.add 1125190 (Nat.mul (Nat.add 82395 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 2 => Nat.div (Nat.add 40275060 (Nat.mul (Nat.add 28837648 (Nat.mul (Nat.add 8254725 (Nat.mul (Nat.add 1180790 (Nat.mul (Nat.add 84405 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 3 => Nat.div (Nat.add 45315480 (Nat.mul (Nat.add 31688998 (Nat.mul (Nat.add 8859285 (Nat.mul (Nat.add 1237730 (Nat.mul (Nat.add 86415 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 4 => Nat.div (Nat.add 50851080 (Nat.mul (Nat.add 34747448 (Nat.mul (Nat.add 9492705 (Nat.mul (Nat.add 1296010 (Nat.mul (Nat.add 88425 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 5 => Nat.div (Nat.add 56906640 (Nat.mul (Nat.add 38019898 (Nat.mul (Nat.add 10155465 (Nat.mul (Nat.add 1355630 (Nat.mul (Nat.add 90435 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 3 | 1 => 469 | 2 => 5210 | 3 => 26072 | 4 => 87759 | 5 => 232657 | _ => 0
    | 1 => match n with | 0 => 10 | 1 => 762 | 2 => 7072 | 3 => 32594 | 4 => 104644 | 5 => 269024 | _ => 0
    | 2 => match n with | 0 => 30 | 1 => 1197 | 2 => 9455 | 3 => 40400 | 4 => 124094 | 5 => 309889 | _ => 0
    | 3 => match n with | 0 => 70 | 1 => 1804 | 2 => 12428 | 3 => 49614 | 4 => 146304 | 5 => 355534 | _ => 0
    | 4 => match n with | 0 => 145 | 1 => 2639 | 2 => 16114 | 3 => 60452 | 4 => 171609 | 5 => 406439 | _ => 0
    | 5 => match n with | 0 => 266 | 1 => 3740 | 2 => 20594 | 3 => 73054 | 4 => 200224 | 5 => 462910 | _ => 0
    | _ => 0

private theorem tabMain1x2F_eq (n i : ℕ) : (tabMain1x2F n i, 0) = toneAt 5 n [[(3, 0), (451, 0), (2441, 0), (1787, 0), (142, 0)], [(10, 0), (702, 0), (2650, 0), (1392, 0), (70, 0)], [(30, 0), (1017, 0), (2723, 0), (1025, 0), (29, 0)], [(70, 0), (1384, 0), (2654, 0), (706, 0), (10, 0)], [(145, 0), (1769, 0), (2455, 0), (453, 0), (2, 0)], [(266, 0), (2144, 0), (2144, 0), (270, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain1x2F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 3 451 2441 1787 142 0 2 60 31539480 23716468 7129365 1070930 80385 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 10 702 2650 1392 70 0 2 60 35690760 26182358 7678245 1125190 82395 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 30 1017 2723 1025 29 0 2 60 40275060 28837648 8254725 1180790 84405 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 70 1384 2654 706 10 0 2 60 45315480 31688998 8859285 1237730 86415 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 145 1769 2455 453 2 0 2 60 50851080 34747448 9492705 1296010 88425 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 266 2144 2144 270 0 0 2 60 56906640 38019898 10155465 1355630 90435 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabMain1x3F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 4998 (Nat.mul (Nat.add 3143 (Nat.mul (Nat.add 739 (Nat.mul (Nat.add 77 (Nat.mul (3) q)) q)) q)) q)
    | 1 => Nat.add 6132 (Nat.mul (Nat.add 3662 (Nat.mul (Nat.add 818 (Nat.mul (Nat.add 81 (Nat.mul (3) q)) q)) q)) q)
    | 2 => Nat.add 7448 (Nat.mul (Nat.add 4235 (Nat.mul (Nat.add 901 (Nat.mul (Nat.add 85 (Nat.mul (3) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 8 | 2 => 90 | 3 => 384 | 4 => 1100 | 5 => 2520 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 22 | 2 => 156 | 3 => 564 | 4 => 1480 | 5 => 3210 | _ => 0
    | 2 => match n with | 0 => 2 | 1 => 48 | 2 => 252 | 3 => 800 | 4 => 1950 | 5 => 4032 | _ => 0
    | _ => 0

private theorem tabMain1x3F_eq (n i : ℕ) : (0, tabMain1x3F n i) = toneAt 4 n [[(0, 0), (0, 8), (0, 50), (0, 14)], [(0, 0), (0, 22), (0, 46), (0, 4)], [(0, 2), (0, 38), (0, 32)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain1x3F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u4_1 0 8 50 14 0 0 4998 3143 739 77 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 22 46 4 0 0 6132 3662 818 81 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 2 38 32 0 0 0 7448 4235 901 85 3 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain1x4F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 607296 (Nat.mul (Nat.add 498710 (Nat.mul (Nat.add 163689 (Nat.mul (Nat.add 26842 (Nat.mul (Nat.add 2199 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 1 => Nat.div (Nat.add 1390062 (Nat.mul (Nat.add 1111067 (Nat.mul (Nat.add 354957 (Nat.mul (Nat.add 56656 (Nat.mul (Nat.add 4518 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 2 => Nat.div (Nat.add 792624 (Nat.mul (Nat.add 617078 (Nat.mul (Nat.add 192021 (Nat.mul (Nat.add 29854 (Nat.mul (Nat.add 2319 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 3 => Nat.div (Nat.add 1802136 (Nat.mul (Nat.add 1367305 (Nat.mul (Nat.add 414681 (Nat.mul (Nat.add 62840 (Nat.mul (Nat.add 4758 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 4 => Nat.div (Nat.add 1020852 (Nat.mul (Nat.add 755410 (Nat.mul (Nat.add 223449 (Nat.mul (Nat.add 33026 (Nat.mul (Nat.add 2439 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 5 => Nat.div (Nat.add 2306094 (Nat.mul (Nat.add 1665343 (Nat.mul (Nat.add 480741 (Nat.mul (Nat.add 69344 (Nat.mul (Nat.add 4998 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 32 | 2 => 936 | 3 => 6752 | 4 => 27592 | 5 => 82520 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 67 | 2 => 1379 | 3 => 8788 | 4 => 33698 | 5 => 96945 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 128 | 2 => 1976 | 3 => 11288 | 4 => 40840 | 5 => 113320 | _ => 0
    | 3 => match n with | 0 => 1 | 1 => 231 | 2 => 2774 | 3 => 14346 | 4 => 49175 | 5 => 131881 | _ => 0
    | 4 => match n with | 0 => 4 | 1 => 384 | 2 => 3796 | 3 => 18008 | 4 => 58780 | 5 => 152744 | _ => 0
    | 5 => match n with | 0 => 12 | 1 => 609 | 2 => 5099 | 3 => 22382 | 4 => 69830 | 5 => 176167 | _ => 0
    | _ => 0

private theorem tabMain1x4F_eq (n i : ℕ) : (0, tabMain1x4F n i) = toneAt 5 n [[(0, 0), (0, 32), (0, 744), (0, 1616), (0, 480), (0, 8)], [(0, 0), (0, 67), (0, 977), (0, 1519), (0, 315), (0, 2)], [(0, 0), (0, 128), (0, 1208), (0, 1352), (0, 192)], [(0, 1), (0, 225), (0, 1403), (0, 1147), (0, 104)], [(0, 4), (0, 360), (0, 1552), (0, 912), (0, 52)], [(0, 12), (0, 537), (0, 1625), (0, 683), (0, 23)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain1x4F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 32 744 1616 480 8 40 3 607296 498710 163689 26842 2199 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 67 977 1519 315 2 20 6 1390062 1111067 354957 56656 4518 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 128 1208 1352 192 0 40 3 792624 617078 192021 29854 2319 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 225 1403 1147 104 0 20 6 1802136 1367305 414681 62840 4758 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 4 360 1552 912 52 0 40 3 1020852 755410 223449 33026 2439 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 12 537 1625 683 23 0 20 6 2306094 1665343 480741 69344 4998 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain1x5F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 35280 (Nat.mul (Nat.add 29106 (Nat.mul (Nat.add 9535 (Nat.mul (Nat.add 1550 (Nat.mul (Nat.add 125 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 52080 (Nat.mul (Nat.add 39766 (Nat.mul (Nat.add 12045 (Nat.mul (Nat.add 1810 (Nat.mul (Nat.add 135 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 18 | 4 => 78 | 5 => 238 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 6 | 3 => 38 | 4 => 138 | 5 => 378 | _ => 0
    | _ => 0

private theorem tabMain1x5F_eq (n i : ℕ) : (0, tabMain1x5F n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 2), (0, 6)], [(0, 0), (0, 0), (0, 6), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · dsimp only [tabMain1x5F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|i
    · exact Prod.ext rfl (rf_u5 0 0 2 6 0 0 2 60 35280 29106 9535 1550 125 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 6 2 0 0 2 60 52080 39766 12045 1810 135 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalMain1 (n m : ℕ) : Note :=
  let c1 := Nat.add n 1
  let c2 := Nat.div (Nat.mul c1 (Nat.add n 2)) 2
  let q6 := Nat.div m 6
  let r6 := Nat.mod m 6
  let v0 := Nat.mul c2 (tabMain1x0F q6 r6)
  let v2 := tabMain1x2F q6 r6
  let t1 := tabMain1x1F q6 r6
  let pA := Nat.add (Nat.add v0 (Nat.mul c1 t1.1)) v2
  let nA := Nat.mul c1 t1.2
  match Nat.ble (Nat.mul 3 n) m with
  | false => (pA, nA)
  | true =>
    let d3 := Nat.sub m (Nat.mul 3 n)
    let q3 := Nat.div d3 3
    let r3 := Nat.mod d3 3
    let n3 := Nat.mul c1 (tabMain1x3F q3 r3)
    let pB := pA
    let nB := Nat.add (Nat.add nA n3) (tabMain1x4F (Nat.div d3 6) (Nat.mod d3 6))
    match Nat.ble (Nat.mul 4 n) m with
    | false => (pB, nB)
    | true =>
      let d4 := Nat.sub m (Nat.mul 4 n)
      let n5 := tabMain1x5F (Nat.div d4 2) (Nat.mod d4 2)
      (pB, Nat.add nB n5)

theorem evalMain1_eq (n m : ℕ) : evalMain1 n m = applyChannels n m mainLane1 := by
  have h0 := tabMain1x0F_eq (m / 6) (m % 6)
  have h1 := tabMain1x1F_eq (m / 6) (m % 6)
  have h2 := tabMain1x2F_eq (m / 6) (m % 6)
  have h3 := tabMain1x3F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h4 := tabMain1x4F_eq ((m - 3 * n) / 6) ((m - 3 * n) % 6)
  have h5 := tabMain1x5F_eq ((m - 4 * n) / 2) ((m - 4 * n) % 2)
  dsimp only [evalMain1, applyChannels, mainLane1, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
    try (refine Prod.ext ?_ ?_ <;> ring)
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      simp [hle1, hle2, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)

private def tabMain2x0F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 27328 (Nat.mul (Nat.add 12472 (Nat.mul (Nat.add 1896 (Nat.mul (96) q)) q)) q)
    | 1 => Nat.add 29456 (Nat.mul (Nat.add 13112 (Nat.mul (Nat.add 1944 (Nat.mul (96) q)) q)) q)
    | 2 => Nat.add 31696 (Nat.mul (Nat.add 13768 (Nat.mul (Nat.add 1992 (Nat.mul (96) q)) q)) q)
    | 3 => Nat.add 34048 (Nat.mul (Nat.add 14440 (Nat.mul (Nat.add 2040 (Nat.mul (96) q)) q)) q)
    | 4 => Nat.add 36512 (Nat.mul (Nat.add 15128 (Nat.mul (Nat.add 2088 (Nat.mul (96) q)) q)) q)
    | 5 => Nat.add 39088 (Nat.mul (Nat.add 15832 (Nat.mul (Nat.add 2136 (Nat.mul (96) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 16 | 1 => 368 | 2 => 1632 | 3 => 4384 | 4 => 9200 | 5 => 16656 | _ => 0
    | 1 => match n with | 0 => 32 | 1 => 496 | 2 => 1968 | 3 => 5024 | 4 => 10240 | 5 => 18192 | _ => 0
    | 2 => match n with | 0 => 64 | 1 => 656 | 2 => 2352 | 3 => 5728 | 4 => 11360 | 5 => 19824 | _ => 0
    | 3 => match n with | 0 => 112 | 1 => 848 | 2 => 2784 | 3 => 6496 | 4 => 12560 | 5 => 21552 | _ => 0
    | 4 => match n with | 0 => 176 | 1 => 1072 | 2 => 3264 | 3 => 7328 | 4 => 13840 | 5 => 23376 | _ => 0
    | 5 => match n with | 0 => 256 | 1 => 1328 | 2 => 3792 | 3 => 8224 | 4 => 15200 | 5 => 25296 | _ => 0
    | _ => 0

private theorem tabMain2x0F_eq (n i : ℕ) : (tabMain2x0F n i, 0) = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain2x0F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u3_1 16 304 256 0 0 0 27328 12472 1896 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 32 368 176 0 0 0 29456 13112 1944 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 64 400 112 0 0 0 31696 13768 1992 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 112 400 64 0 0 0 34048 14440 2040 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 176 368 32 0 0 0 36512 15128 2088 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 256 304 16 0 0 0 39088 15832 2136 96 q rfl rfl rfl rfl) rfl
    · rfl

private def tabMain2x1F (n i : ℕ) : Note :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => (0, Nat.add 137312 (Nat.mul (Nat.add 81461 (Nat.mul (Nat.add 18103 (Nat.mul (Nat.add 1786 (Nat.mul (66) q)) q)) q)) q))
    | 1 => (0, Nat.add 151382 (Nat.mul (Nat.add 87643 (Nat.mul (Nat.add 19007 (Nat.mul (Nat.add 1830 (Nat.mul (66) q)) q)) q)) q))
    | 2 => (0, Nat.add 166530 (Nat.mul (Nat.add 94133 (Nat.mul (Nat.add 19933 (Nat.mul (Nat.add 1874 (Nat.mul (66) q)) q)) q)) q))
    | 3 => (0, Nat.add 182784 (Nat.mul (Nat.add 100935 (Nat.mul (Nat.add 20881 (Nat.mul (Nat.add 1918 (Nat.mul (66) q)) q)) q)) q))
    | 4 => (0, Nat.add 200200 (Nat.mul (Nat.add 108057 (Nat.mul (Nat.add 21851 (Nat.mul (Nat.add 1962 (Nat.mul (66) q)) q)) q)) q))
    | 5 => (Nat.div (Nat.add 840 (Nat.mul (Nat.add 638 (Nat.mul (Nat.add 179 (Nat.mul (Nat.add 22 (Nat.mul (1) q)) q)) q)) q)) 12, Nat.div (Nat.add 2626512 (Nat.mul (Nat.add 1386674 (Nat.mul (Nat.add 274295 (Nat.mul (Nat.add 24094 (Nat.mul (793) q)) q)) q)) q)) 12)
    | _ => (0, 0)
  | false =>
    match i with
    | 0 => match n with | 0 => (0, 14) | 1 => (0, 582) | 2 => (0, 3708) | 3 => (0, 12980) | 4 => (0, 33570) | 5 => (0, 72234) | _ => (0, 0)
    | 1 => match n with | 0 => (0, 32) | 1 => (0, 842) | 2 => (0, 4698) | 3 => (0, 15452) | 4 => (0, 38540) | 5 => (0, 80982) | _ => (0, 0)
    | 2 => match n with | 0 => (0, 72) | 1 => (0, 1190) | 2 => (0, 5886) | 3 => (0, 18276) | 4 => (0, 44060) | 5 => (0, 90522) | _ => (0, 0)
    | 3 => match n with | 0 => (0, 138) | 1 => (0, 1634) | 2 => (0, 7284) | 3 => (0, 21468) | 4 => (0, 50150) | 5 => (0, 100878) | _ => (0, 0)
    | 4 => match n with | 0 => (0, 238) | 1 => (0, 2190) | 2 => (0, 8916) | 3 => (0, 25060) | 4 => (0, 56850) | 5 => (0, 112098) | _ => (0, 0)
    | 5 => match n with | 0 => (0, 376) | 1 => (0, 2866) | 2 => (0, 10794) | 3 => (2, 29070) | 4 => (10, 64190) | 5 => (30, 124236) | _ => (0, 0)
    | _ => (0, 0)

private theorem tabMain2x1F_eq (n i : ℕ) : tabMain2x1F n i = toneAt 4 n [[(0, 14), (0, 512), (0, 938), (0, 120)], [(0, 32), (0, 682), (0, 808), (0, 62)], [(0, 72), (0, 830), (0, 656), (0, 26)], [(0, 138), (0, 944), (0, 494), (0, 8)], [(0, 238), (0, 1000), (0, 346)], [(0, 376), (0, 986), (0, 224), (2, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain2x1F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rfl) (rf_u4_1 14 512 938 120 0 0 137312 81461 18103 1786 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 32 682 808 62 0 0 151382 87643 19007 1830 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 72 830 656 26 0 0 166530 94133 19933 1874 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 138 944 494 8 0 0 182784 100935 20881 1918 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rfl) (rf_u4_1 238 1000 346 0 0 0 200200 108057 21851 1962 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext (rf_u4 0 0 0 2 0 0 2 12 840 638 179 22 1 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl) (rf_u4 376 986 224 0 0 0 2 12 2626512 1386674 274295 24094 793 q (Nat.succ_pos 1) (Nat.succ_pos 11) rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain2x2F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 29633520 (Nat.mul (Nat.add 22564708 (Nat.mul (Nat.add 6868485 (Nat.mul (Nat.add 1044680 (Nat.mul (Nat.add 79395 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 33585720 (Nat.mul (Nat.add 24941468 (Nat.mul (Nat.add 7404075 (Nat.mul (Nat.add 1098280 (Nat.mul (Nat.add 81405 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 2 => Nat.div (Nat.add 37955400 (Nat.mul (Nat.add 27503098 (Nat.mul (Nat.add 7966935 (Nat.mul (Nat.add 1153220 (Nat.mul (Nat.add 83415 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 3 => Nat.div (Nat.add 42765240 (Nat.mul (Nat.add 30256198 (Nat.mul (Nat.add 8557545 (Nat.mul (Nat.add 1209500 (Nat.mul (Nat.add 85425 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 4 => Nat.div (Nat.add 48053460 (Nat.mul (Nat.add 33211688 (Nat.mul (Nat.add 9176685 (Nat.mul (Nat.add 1267120 (Nat.mul (Nat.add 87435 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 5 => Nat.div (Nat.add 53844420 (Nat.mul (Nat.add 36376408 (Nat.mul (Nat.add 9824835 (Nat.mul (Nat.add 1326080 (Nat.mul (Nat.add 89445 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 1 | 1 => 358 | 2 => 4436 | 3 => 23238 | 4 => 80229 | 5 => 216160 | _ => 0
    | 1 => match n with | 0 => 5 | 1 => 598 | 2 => 6082 | 3 => 29202 | 4 => 95969 | 5 => 250484 | _ => 0
    | 2 => match n with | 0 => 18 | 1 => 961 | 2 => 8204 | 3 => 36368 | 4 => 114144 | 5 => 289117 | _ => 0
    | 3 => match n with | 0 => 46 | 1 => 1475 | 2 => 10868 | 3 => 44856 | 4 => 134944 | 5 => 332335 | _ => 0
    | 4 => match n with | 0 => 102 | 1 => 2192 | 2 => 14191 | 3 => 54874 | 4 => 158694 | 5 => 380606 | _ => 0
    | 5 => match n with | 0 => 196 | 1 => 3148 | 2 => 18251 | 3 => 66558 | 4 => 185604 | 5 => 434230 | _ => 0
    | _ => 0

private theorem tabMain2x2F_eq (n i : ℕ) : (tabMain2x2F n i, 0) = toneAt 5 n [[(1, 0), (352, 0), (2303, 0), (1972, 0), (196, 0)], [(5, 0), (568, 0), (2569, 0), (1580, 0), (102, 0)], [(18, 0), (853, 0), (2708, 0), (1199, 0), (46, 0)], [(46, 0), (1199, 0), (2708, 0), (853, 0), (18, 0)], [(102, 0), (1580, 0), (2569, 0), (568, 0), (5, 0)], [(196, 0), (1972, 0), (2303, 0), (352, 0), (1, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain2x2F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 1 352 2303 1972 196 0 2 60 29633520 22564708 6868485 1044680 79395 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 5 568 2569 1580 102 0 2 60 33585720 24941468 7404075 1098280 81405 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 18 853 2708 1199 46 0 2 60 37955400 27503098 7966935 1153220 83415 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 46 1199 2708 853 18 0 2 60 42765240 30256198 8557545 1209500 85425 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 102 1580 2569 568 5 0 2 60 48053460 33211688 9176685 1267120 87435 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 196 1972 2303 352 1 0 2 60 53844420 36376408 9824835 1326080 89445 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabMain2x3F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 4242 (Nat.mul (Nat.add 2783 (Nat.mul (Nat.add 682 (Nat.mul (Nat.add 74 (Nat.mul (3) q)) q)) q)) q)
    | 1 => Nat.add 5250 (Nat.mul (Nat.add 3263 (Nat.mul (Nat.add 758 (Nat.mul (Nat.add 78 (Nat.mul (3) q)) q)) q)) q)
    | 2 => Nat.add 6426 (Nat.mul (Nat.add 3795 (Nat.mul (Nat.add 838 (Nat.mul (Nat.add 82 (Nat.mul (3) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 2 | 2 => 54 | 3 => 276 | 4 => 860 | 5 => 2070 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 10 | 2 => 102 | 3 => 420 | 4 => 1180 | 5 => 2670 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 26 | 2 => 174 | 3 => 612 | 4 => 1580 | 5 => 3390 | _ => 0
    | _ => 0

private theorem tabMain2x3F_eq (n i : ℕ) : (0, tabMain2x3F n i) = toneAt 4 n [[(0, 0), (0, 2), (0, 44), (0, 26)], [(0, 0), (0, 10), (0, 52), (0, 10)], [(0, 0), (0, 26), (0, 44), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain2x3F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u4_1 0 2 44 26 0 0 4242 2783 682 74 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 10 52 10 0 0 5250 3263 758 78 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 26 44 2 0 0 6426 3795 838 82 3 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain2x4F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 157584 (Nat.mul (Nat.add 128702 (Nat.mul (Nat.add 41973 (Nat.mul (Nat.add 6832 (Nat.mul (Nat.add 555 (Nat.mul (18) q)) q)) q)) q)) q)) 24
    | 1 => Nat.div (Nat.add 205296 (Nat.mul (Nat.add 159010 (Nat.mul (Nat.add 49179 (Nat.mul (Nat.add 7592 (Nat.mul (Nat.add 585 (Nat.mul (18) q)) q)) q)) q)) q)) 24
    | 2 => Nat.div (Nat.add 263928 (Nat.mul (Nat.add 194378 (Nat.mul (Nat.add 57165 (Nat.mul (Nat.add 8392 (Nat.mul (Nat.add 615 (Nat.mul (18) q)) q)) q)) q)) q)) 24
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 1 | 2 => 31 | 3 => 223 | 4 => 905 | 5 => 2690 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 4 | 2 => 65 | 3 => 371 | 4 => 1335 | 5 => 3685 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 12 | 2 => 124 | 3 => 589 | 4 => 1915 | 5 => 4955 | _ => 0
    | _ => 0

private theorem tabMain2x4F_eq (n i : ℕ) : (0, tabMain2x4F n i) = toneAt 5 n [[(0, 0), (0, 1), (0, 25), (0, 52), (0, 12)], [(0, 0), (0, 4), (0, 41), (0, 41), (0, 4)], [(0, 0), (0, 12), (0, 52), (0, 25), (0, 1)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain2x4F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u5 0 1 25 52 12 0 5 24 157584 128702 41973 6832 555 18 q (Nat.succ_pos 4) (Nat.succ_pos 23) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 4 41 41 4 0 5 24 205296 159010 49179 7592 585 18 q (Nat.succ_pos 4) (Nat.succ_pos 23) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 12 52 25 1 0 5 24 263928 194378 57165 8392 615 18 q (Nat.succ_pos 4) (Nat.succ_pos 23) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain2x5F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 2320200 (Nat.mul (Nat.add 1970466 (Nat.mul (Nat.add 668565 (Nat.mul (Nat.add 113280 (Nat.mul (Nat.add 9585 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 1 => Nat.div (Nat.add 2666880 (Nat.mul (Nat.add 2202666 (Nat.mul (Nat.add 726795 (Nat.mul (Nat.add 119760 (Nat.mul (Nat.add 9855 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 2 => Nat.div (Nat.add 3055620 (Nat.mul (Nat.add 2455376 (Nat.mul (Nat.add 788355 (Nat.mul (Nat.add 126420 (Nat.mul (Nat.add 10125 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 3 => Nat.div (Nat.add 3486420 (Nat.mul (Nat.add 2728596 (Nat.mul (Nat.add 853245 (Nat.mul (Nat.add 133260 (Nat.mul (Nat.add 10395 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 4 => Nat.div (Nat.add 3966480 (Nat.mul (Nat.add 3024606 (Nat.mul (Nat.add 921645 (Nat.mul (Nat.add 140280 (Nat.mul (Nat.add 10665 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | 5 => Nat.div (Nat.add 4495820 (Nat.mul (Nat.add 3343406 (Nat.mul (Nat.add 993555 (Nat.mul (Nat.add 147480 (Nat.mul (Nat.add 10935 (Nat.mul (324) q)) q)) q)) q)) q)) 20
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 6 | 2 => 372 | 3 => 3249 | 4 => 14514 | 5 => 45714 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 15 | 2 => 570 | 3 => 4302 | 4 => 17898 | 5 => 54039 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 37 | 2 => 857 | 3 => 5637 | 4 => 21928 | 5 => 63599 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 72 | 2 => 1233 | 3 => 7254 | 4 => 26604 | 5 => 74394 | _ => 0
    | 4 => match n with | 0 => 0 | 1 => 135 | 2 => 1746 | 3 => 9252 | 4 => 32094 | 5 => 86679 | _ => 0
    | 5 => match n with | 0 => 1 | 1 => 227 | 2 => 2397 | 3 => 11632 | 4 => 38399 | 5 => 100455 | _ => 0
    | _ => 0

private theorem tabMain2x5F_eq (n i : ℕ) : (0, tabMain2x5F n i) = toneAt 5 n [[(0, 0), (0, 6), (0, 336), (0, 1107), (0, 480), (0, 15)], [(0, 0), (0, 15), (0, 480), (0, 1107), (0, 336), (0, 6)], [(0, 0), (0, 37), (0, 635), (0, 1050), (0, 221), (0, 1)], [(0, 0), (0, 72), (0, 801), (0, 936), (0, 135)], [(0, 0), (0, 135), (0, 936), (0, 801), (0, 72)], [(0, 1), (0, 221), (0, 1050), (0, 635), (0, 37)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain2x5F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 6 336 1107 480 15 6 20 2320200 1970466 668565 113280 9585 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 15 480 1107 336 6 6 20 2666880 2202666 726795 119760 9855 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 37 635 1050 221 1 6 20 3055620 2455376 788355 126420 10125 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 72 801 936 135 0 6 20 3486420 2728596 853245 133260 10395 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 135 936 801 72 0 6 20 3966480 3024606 921645 140280 10665 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 1 221 1050 635 37 0 6 20 4495820 3343406 993555 147480 10935 324 q (Nat.succ_pos 5) (Nat.succ_pos 19) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalMain2 (n m : ℕ) : Note :=
  let c1 := Nat.add n 1
  let c2 := Nat.div (Nat.mul c1 (Nat.add n 2)) 2
  let q6 := Nat.div m 6
  let r6 := Nat.mod m 6
  let v0 := Nat.mul c2 (tabMain2x0F q6 r6)
  let v2 := tabMain2x2F q6 r6
  let t1 := tabMain2x1F q6 r6
  let pA := Nat.add (Nat.add v0 (Nat.mul c1 t1.1)) v2
  let nA := Nat.mul c1 t1.2
  match Nat.ble (Nat.mul 3 n) m with
  | false => (pA, nA)
  | true =>
    let d3 := Nat.sub m (Nat.mul 3 n)
    let q3 := Nat.div d3 3
    let r3 := Nat.mod d3 3
    let n3 := Nat.mul c1 (tabMain2x3F q3 r3)
    let pB := pA
    let nB := Nat.add (Nat.add nA n3) (tabMain2x4F q3 r3)
    match Nat.ble (Nat.mul 4 n) m with
    | false => (pB, nB)
    | true =>
      let d4 := Nat.sub m (Nat.mul 4 n)
      let n5 := tabMain2x5F (Nat.div d4 6) (Nat.mod d4 6)
      (pB, Nat.add nB n5)

theorem evalMain2_eq (n m : ℕ) : evalMain2 n m = applyChannels n m mainLane2 := by
  have h0 := tabMain2x0F_eq (m / 6) (m % 6)
  have h1 := tabMain2x1F_eq (m / 6) (m % 6)
  have h2 := tabMain2x2F_eq (m / 6) (m % 6)
  have h3 := tabMain2x3F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h4 := tabMain2x4F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h5 := tabMain2x5F_eq ((m - 4 * n) / 6) ((m - 4 * n) % 6)
  dsimp only [evalMain2, applyChannels, mainLane2, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
    try (refine Prod.ext ?_ ?_ <;> ring)
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      simp [hle1, hle2, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)

private def tabMain3x0F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 27328 (Nat.mul (Nat.add 12472 (Nat.mul (Nat.add 1896 (Nat.mul (96) q)) q)) q)
    | 1 => Nat.add 29456 (Nat.mul (Nat.add 13112 (Nat.mul (Nat.add 1944 (Nat.mul (96) q)) q)) q)
    | 2 => Nat.add 31696 (Nat.mul (Nat.add 13768 (Nat.mul (Nat.add 1992 (Nat.mul (96) q)) q)) q)
    | 3 => Nat.add 34048 (Nat.mul (Nat.add 14440 (Nat.mul (Nat.add 2040 (Nat.mul (96) q)) q)) q)
    | 4 => Nat.add 36512 (Nat.mul (Nat.add 15128 (Nat.mul (Nat.add 2088 (Nat.mul (96) q)) q)) q)
    | 5 => Nat.add 39088 (Nat.mul (Nat.add 15832 (Nat.mul (Nat.add 2136 (Nat.mul (96) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 16 | 1 => 368 | 2 => 1632 | 3 => 4384 | 4 => 9200 | 5 => 16656 | _ => 0
    | 1 => match n with | 0 => 32 | 1 => 496 | 2 => 1968 | 3 => 5024 | 4 => 10240 | 5 => 18192 | _ => 0
    | 2 => match n with | 0 => 64 | 1 => 656 | 2 => 2352 | 3 => 5728 | 4 => 11360 | 5 => 19824 | _ => 0
    | 3 => match n with | 0 => 112 | 1 => 848 | 2 => 2784 | 3 => 6496 | 4 => 12560 | 5 => 21552 | _ => 0
    | 4 => match n with | 0 => 176 | 1 => 1072 | 2 => 3264 | 3 => 7328 | 4 => 13840 | 5 => 23376 | _ => 0
    | 5 => match n with | 0 => 256 | 1 => 1328 | 2 => 3792 | 3 => 8224 | 4 => 15200 | 5 => 25296 | _ => 0
    | _ => 0

private theorem tabMain3x0F_eq (n i : ℕ) : (tabMain3x0F n i, 0) = toneAt 3 n [[(16, 0), (304, 0), (256, 0)], [(32, 0), (368, 0), (176, 0)], [(64, 0), (400, 0), (112, 0)], [(112, 0), (400, 0), (64, 0)], [(176, 0), (368, 0), (32, 0)], [(256, 0), (304, 0), (16, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain3x0F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u3_1 16 304 256 0 0 0 27328 12472 1896 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 32 368 176 0 0 0 29456 13112 1944 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 64 400 112 0 0 0 31696 13768 1992 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 112 400 64 0 0 0 34048 14440 2040 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 176 368 32 0 0 0 36512 15128 2088 96 q rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u3_1 256 304 16 0 0 0 39088 15832 2136 96 q rfl rfl rfl rfl) rfl
    · rfl

private def tabMain3x1F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 130480 (Nat.mul (Nat.add 78343 (Nat.mul (Nat.add 17629 (Nat.mul (Nat.add 1762 (Nat.mul (66) q)) q)) q)) q)
    | 1 => Nat.add 144018 (Nat.mul (Nat.add 84365 (Nat.mul (Nat.add 18521 (Nat.mul (Nat.add 1806 (Nat.mul (66) q)) q)) q)) q)
    | 2 => Nat.add 158606 (Nat.mul (Nat.add 90691 (Nat.mul (Nat.add 19435 (Nat.mul (Nat.add 1850 (Nat.mul (66) q)) q)) q)) q)
    | 3 => Nat.add 174272 (Nat.mul (Nat.add 97325 (Nat.mul (Nat.add 20371 (Nat.mul (Nat.add 1894 (Nat.mul (66) q)) q)) q)) q)
    | 4 => Nat.add 191072 (Nat.mul (Nat.add 104275 (Nat.mul (Nat.add 21329 (Nat.mul (Nat.add 1938 (Nat.mul (66) q)) q)) q)) q)
    | 5 => Nat.add 209034 (Nat.mul (Nat.add 111545 (Nat.mul (Nat.add 22309 (Nat.mul (Nat.add 1982 (Nat.mul (66) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 10 | 1 => 490 | 2 => 3300 | 3 => 11884 | 4 => 31270 | 5 => 68070 | _ => 0
    | 1 => match n with | 0 => 24 | 1 => 718 | 2 => 4206 | 3 => 14196 | 4 => 35980 | 5 => 76434 | _ => 0
    | 2 => match n with | 0 => 56 | 1 => 1026 | 2 => 5298 | 3 => 16844 | 4 => 41220 | 5 => 85566 | _ => 0
    | 3 => match n with | 0 => 110 | 1 => 1422 | 2 => 6588 | 3 => 19844 | 4 => 47010 | 5 => 95490 | _ => 0
    | 4 => match n with | 0 => 194 | 1 => 1922 | 2 => 8100 | 3 => 23228 | 4 => 53390 | 5 => 106254 | _ => 0
    | 5 => match n with | 0 => 312 | 1 => 2534 | 2 => 9846 | 3 => 27012 | 4 => 60380 | 5 => 117882 | _ => 0
    | _ => 0

private theorem tabMain3x1F_eq (n i : ℕ) : (0, tabMain3x1F n i) = toneAt 4 n [[(0, 10), (0, 440), (0, 950), (0, 184)], [(0, 24), (0, 598), (0, 856), (0, 106)], [(0, 56), (0, 746), (0, 728), (0, 54)], [(0, 110), (0, 872), (0, 578), (0, 24)], [(0, 194), (0, 952), (0, 430), (0, 8)], [(0, 312), (0, 974), (0, 296), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain3x1F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u4_1 10 440 950 184 0 0 130480 78343 17629 1762 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 24 598 856 106 0 0 144018 84365 18521 1806 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 56 746 728 54 0 0 158606 90691 19435 1850 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 110 872 578 24 0 0 174272 97325 20371 1894 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 194 952 430 8 0 0 191072 104275 21329 1938 66 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 312 974 296 2 0 0 209034 111545 22309 1982 66 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain3x2F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 27830040 (Nat.mul (Nat.add 21459718 (Nat.mul (Nat.add 6614715 (Nat.mul (Nat.add 1018790 (Nat.mul (Nat.add 78405 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 31591140 (Nat.mul (Nat.add 23749748 (Nat.mul (Nat.add 7137195 (Nat.mul (Nat.add 1071730 (Nat.mul (Nat.add 80415 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 2 => Nat.div (Nat.add 35754600 (Nat.mul (Nat.add 26220178 (Nat.mul (Nat.add 7686615 (Nat.mul (Nat.add 1126010 (Nat.mul (Nat.add 82425 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 3 => Nat.div (Nat.add 40342680 (Nat.mul (Nat.add 28877548 (Nat.mul (Nat.add 8263455 (Nat.mul (Nat.add 1181630 (Nat.mul (Nat.add 84435 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 4 => Nat.div (Nat.add 45392760 (Nat.mul (Nat.add 31732658 (Nat.mul (Nat.add 8868495 (Nat.mul (Nat.add 1238590 (Nat.mul (Nat.add 86445 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | 5 => Nat.div (Nat.add 50928780 (Nat.mul (Nat.add 34792288 (Nat.mul (Nat.add 9502215 (Nat.mul (Nat.add 1296890 (Nat.mul (Nat.add 88455 (Nat.mul (2412) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 270 | 2 => 3764 | 3 => 20678 | 4 => 73274 | 5 => 200704 | _ => 0
    | 1 => match n with | 0 => 2 | 1 => 465 | 2 => 5215 | 3 => 26124 | 4 => 87934 | 5 => 233081 | _ => 0
    | 2 => match n with | 0 => 10 | 1 => 766 | 2 => 7100 | 3 => 32694 | 4 => 104904 | 5 => 269584 | _ => 0
    | 3 => match n with | 0 => 29 | 1 => 1199 | 2 => 9482 | 3 => 40504 | 4 => 124369 | 5 => 310483 | _ => 0
    | 4 => match n with | 0 => 70 | 1 => 1812 | 2 => 12472 | 3 => 49754 | 4 => 146644 | 5 => 356234 | _ => 0
    | 5 => match n with | 0 => 142 | 1 => 2639 | 2 => 16145 | 3 => 60576 | 4 => 171934 | 5 => 407131 | _ => 0
    | _ => 0

private theorem tabMain3x2F_eq (n i : ℕ) : (tabMain3x2F n i, 0) = toneAt 5 n [[(0, 0), (270, 0), (2144, 0), (2144, 0), (266, 0)], [(2, 0), (453, 0), (2455, 0), (1769, 0), (145, 0)], [(10, 0), (706, 0), (2654, 0), (1384, 0), (70, 0)], [(29, 0), (1025, 0), (2723, 0), (1017, 0), (30, 0)], [(70, 0), (1392, 0), (2650, 0), (702, 0), (10, 0)], [(142, 0), (1787, 0), (2441, 0), (451, 0), (3, 0)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain3x2F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext (rf_u5 0 270 2144 2144 266 0 2 60 27830040 21459718 6614715 1018790 78405 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 2 453 2455 1769 145 0 2 60 31591140 23749748 7137195 1071730 80415 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 10 706 2654 1384 70 0 2 60 35754600 26220178 7686615 1126010 82425 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 29 1025 2723 1017 30 0 2 60 40342680 28877548 8263455 1181630 84435 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 70 1392 2650 702 10 0 2 60 45392760 31732658 8868495 1238590 86445 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · exact Prod.ext (rf_u5 142 1787 2441 451 3 0 2 60 50928780 34792288 9502215 1296890 88455 2412 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl) rfl
    · rfl

private def tabMain3x3F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.add 3600 (Nat.mul (Nat.add 2460 (Nat.mul (Nat.add 628 (Nat.mul (Nat.add 71 (Nat.mul (3) q)) q)) q)) q)
    | 1 => Nat.add 4494 (Nat.mul (Nat.add 2903 (Nat.mul (Nat.add 701 (Nat.mul (Nat.add 75 (Nat.mul (3) q)) q)) q)) q)
    | 2 => Nat.add 5544 (Nat.mul (Nat.add 3396 (Nat.mul (Nat.add 778 (Nat.mul (Nat.add 79 (Nat.mul (3) q)) q)) q)) q)
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 32 | 3 => 198 | 4 => 672 | 5 => 1700 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 4 | 2 => 66 | 3 => 312 | 4 => 940 | 5 => 2220 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 14 | 2 => 120 | 3 => 468 | 4 => 1280 | 5 => 2850 | _ => 0
    | _ => 0

private theorem tabMain3x3F_eq (n i : ℕ) : (0, tabMain3x3F n i) = toneAt 4 n [[(0, 0), (0, 0), (0, 32), (0, 38), (0, 2)], [(0, 0), (0, 4), (0, 46), (0, 22)], [(0, 0), (0, 14), (0, 50), (0, 8)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · rcases i with _|_|_|i <;> rfl
  · dsimp only [tabMain3x3F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|i
    · exact Prod.ext rfl (rf_u4_1 0 0 32 38 2 0 3600 2460 628 71 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 4 46 22 0 0 4494 2903 701 75 3 q rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u4_1 0 14 50 8 0 0 5544 3396 778 79 3 q rfl rfl rfl rfl rfl)
    · rfl

private def tabMain3x4F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 1165218 (Nat.mul (Nat.add 964981 (Nat.mul (Nat.add 319383 (Nat.mul (Nat.add 52808 (Nat.mul (Nat.add 4362 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 1 => Nat.div (Nat.add 667536 (Nat.mul (Nat.add 537946 (Nat.mul (Nat.add 173259 (Nat.mul (Nat.add 27878 (Nat.mul (Nat.add 2241 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 2 => Nat.div (Nat.add 1524174 (Nat.mul (Nat.add 1196095 (Nat.mul (Nat.add 375147 (Nat.mul (Nat.add 58784 (Nat.mul (Nat.add 4602 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 3 => Nat.div (Nat.add 867216 (Nat.mul (Nat.add 663098 (Nat.mul (Nat.add 202659 (Nat.mul (Nat.add 30946 (Nat.mul (Nat.add 2361 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | 4 => Nat.div (Nat.add 1966902 (Nat.mul (Nat.add 1466513 (Nat.mul (Nat.add 437055 (Nat.mul (Nat.add 65080 (Nat.mul (Nat.add 4842 (Nat.mul (144) q)) q)) q)) q)) q)) 6
    | 5 => Nat.div (Nat.add 1111824 (Nat.mul (Nat.add 808838 (Nat.mul (Nat.add 235203 (Nat.mul (Nat.add 34174 (Nat.mul (Nat.add 2481 (Nat.mul (72) q)) q)) q)) q)) q)) 3
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 23 | 2 => 821 | 3 => 6206 | 4 => 25918 | 5 => 78505 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 52 | 2 => 1224 | 3 => 8116 | 4 => 31736 | 5 => 92380 | _ => 0
    | 2 => match n with | 0 => 0 | 1 => 104 | 2 => 1771 | 3 => 10469 | 4 => 38554 | 5 => 108150 | _ => 0
    | 3 => match n with | 0 => 0 | 1 => 192 | 2 => 2504 | 3 => 13352 | 4 => 46520 | 5 => 126040 | _ => 0
    | 4 => match n with | 0 => 2 | 1 => 327 | 2 => 3451 | 3 => 16818 | 4 => 55720 | 5 => 146177 | _ => 0
    | 5 => match n with | 0 => 8 | 1 => 528 | 2 => 4664 | 3 => 20968 | 4 => 66320 | 5 => 168808 | _ => 0
    | _ => 0

private theorem tabMain3x4F_eq (n i : ℕ) : (0, tabMain3x4F n i) = toneAt 5 n [[(0, 0), (0, 23), (0, 683), (0, 1625), (0, 537), (0, 12)], [(0, 0), (0, 52), (0, 912), (0, 1552), (0, 360), (0, 4)], [(0, 0), (0, 104), (0, 1147), (0, 1403), (0, 225), (0, 1)], [(0, 0), (0, 192), (0, 1352), (0, 1208), (0, 128)], [(0, 2), (0, 315), (0, 1519), (0, 977), (0, 67)], [(0, 8), (0, 480), (0, 1616), (0, 744), (0, 32)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · rcases i with _|_|_|_|_|_|i <;> rfl
  · dsimp only [tabMain3x4F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|_|_|_|_|i
    · exact Prod.ext rfl (rf_u5 0 23 683 1625 537 12 20 6 1165218 964981 319383 52808 4362 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 52 912 1552 360 4 40 3 667536 537946 173259 27878 2241 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 104 1147 1403 225 1 20 6 1524174 1196095 375147 58784 4602 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 192 1352 1208 128 0 40 3 867216 663098 202659 30946 2361 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 2 315 1519 977 67 0 20 6 1966902 1466513 437055 65080 4842 144 q (Nat.succ_pos 19) (Nat.succ_pos 5) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 8 480 1616 744 32 0 40 3 1111824 808838 235203 34174 2481 72 q (Nat.succ_pos 39) (Nat.succ_pos 2) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

private def tabMain3x5F (n i : ℕ) : ℕ :=
  match Nat.ble 6 n with
  | true =>
    let q := Nat.sub n 6
    match i with
    | 0 => Nat.div (Nat.add 14280 (Nat.mul (Nat.add 14206 (Nat.mul (Nat.add 5595 (Nat.mul (Nat.add 1090 (Nat.mul (Nat.add 105 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | 1 => Nat.div (Nat.add 22680 (Nat.mul (Nat.add 20586 (Nat.mul (Nat.add 7385 (Nat.mul (Nat.add 1310 (Nat.mul (Nat.add 115 (Nat.mul (4) q)) q)) q)) q)) q)) 60
    | _ => 0
  | false =>
    match i with
    | 0 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 18 | 5 => 78 | _ => 0
    | 1 => match n with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 6 | 4 => 38 | 5 => 138 | _ => 0
    | _ => 0

private theorem tabMain3x5F_eq (n i : ℕ) : (0, tabMain3x5F n i) = toneAt 5 n [[(0, 0), (0, 0), (0, 0), (0, 2), (0, 6)], [(0, 0), (0, 0), (0, 0), (0, 6), (0, 2)]] i := by
  rcases n with _|_|_|_|_|_|q
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · rcases i with _|_|i <;> rfl
  · dsimp only [tabMain3x5F]
    rw [rf_ble_B, rf_sub_B]; dsimp only
    rcases i with _|_|i
    · exact Prod.ext rfl (rf_u5 0 0 0 2 6 0 2 60 14280 14206 5595 1090 105 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · exact Prod.ext rfl (rf_u5 0 0 0 6 2 0 2 60 22680 20586 7385 1310 115 4 q (Nat.succ_pos 1) (Nat.succ_pos 59) rfl rfl rfl rfl rfl rfl rfl)
    · rfl

def evalMain3 (n m : ℕ) : Note :=
  let c1 := Nat.add n 1
  let c2 := Nat.div (Nat.mul c1 (Nat.add n 2)) 2
  let q6 := Nat.div m 6
  let r6 := Nat.mod m 6
  let v0 := Nat.mul c2 (tabMain3x0F q6 r6)
  let v2 := tabMain3x2F q6 r6
  let pA := Nat.add v0 v2
  let nA := Nat.mul c1 (tabMain3x1F q6 r6)
  match Nat.ble (Nat.mul 3 n) m with
  | false => (pA, nA)
  | true =>
    let d3 := Nat.sub m (Nat.mul 3 n)
    let q3 := Nat.div d3 3
    let r3 := Nat.mod d3 3
    let n3 := Nat.mul c1 (tabMain3x3F q3 r3)
    let pB := pA
    let nB := Nat.add (Nat.add nA n3) (tabMain3x4F (Nat.div d3 6) (Nat.mod d3 6))
    match Nat.ble (Nat.mul 4 n) m with
    | false => (pB, nB)
    | true =>
      let d4 := Nat.sub m (Nat.mul 4 n)
      let n5 := tabMain3x5F (Nat.div d4 2) (Nat.mod d4 2)
      (pB, Nat.add nB n5)

theorem evalMain3_eq (n m : ℕ) : evalMain3 n m = applyChannels n m mainLane3 := by
  have h0 := tabMain3x0F_eq (m / 6) (m % 6)
  have h1 := tabMain3x1F_eq (m / 6) (m % 6)
  have h2 := tabMain3x2F_eq (m / 6) (m % 6)
  have h3 := tabMain3x3F_eq ((m - 3 * n) / 3) ((m - 3 * n) % 3)
  have h4 := tabMain3x4F_eq ((m - 3 * n) / 6) ((m - 3 * n) % 6)
  have h5 := tabMain3x5F_eq ((m - 4 * n) / 2) ((m - 4 * n) % 2)
  dsimp only [evalMain3, applyChannels, mainLane3, Channel.calcAt, chooseFast]
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.zero_le, ite_true, rf_add_def, rf_mul_def, rf_sub_def, rf_div_def, rf_mod_def, ← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  cases hb1 : Nat.ble (3 * n) m
  · have hlt : ¬ 3 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb1; contradiction
    simp [show ¬ 3 * n ≤ m by omega, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
    try (refine Prod.ext ?_ ?_ <;> ring)
  · have hle1 : 3 * n ≤ m := Nat.ble_eq.mp hb1
    cases hb2 : Nat.ble (4 * n) m
    · have hlt : ¬ 4 * n ≤ m := fun h => by rw [Nat.ble_eq.mpr h] at hb2; contradiction
      simp [hle1, show ¬ 4 * n ≤ m by omega, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)
    · have hle2 : 4 * n ≤ m := Nat.ble_eq.mp hb2
      simp [hle1, hle2, blend, amplify, quiet, Nat.add_assoc]
      try (refine Prod.ext ?_ ?_ <;> ring)

end Aster71.Biv
end
end UnitRayMain
