import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadFreezeExact
import Mathlib.Algebra.BigOperators.Field
import ProximityPrize.SubmissionLower.QuadTensorPair
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadTensorRock
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import ProximityPrize.SubmissionLower.QuadLensWedge
import ProximityPrize.SubmissionLower.QuadShoreArcJet
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cubic.Grid.EulerSix
set_option backward.isDefEq.respectTransparency false
open EulerFive (Size weight weight_add tip tip_weight)
open MvPolynomial Finset
open Aster71.Plane.QuadTaylor.Euler
open Aster71.Plane.QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
structure Sheet (ι k : Type) [Field k] where
  labels : Finset ι
  x : ι → Fin 4 → k
  j : ℕ
  vary : Bool
  L : ℕ → Four k
  dims : ∀i, Size j 1 1 0 (L i)
  init : ∀z∈labels, x z 2 ≠ 0
  live : ∀z∈labels, ∀i : ℕ, 1 ≤ i → i≤132162 → eval (x z) (L i) ≠ 0

namespace Sheet
variable (t:Sheet ι k)
def den (q:ℕ) (a:ℕ→ℕ) : Four k :=
  «X» 2 ^ (3*q) * ∏ i ∈ Icc 1 132162, t.L i ^ a i

theorem den_mul (q r : ℕ) (a b:ℕ→ℕ) :
    t.den (q+r) (a+b) = t.den q a * t.den r b := by
  simp only [den,Pi.add_apply,mul_add,pow_add,Finset.prod_mul_distrib]
  ring

theorem den_size (q:ℕ) (a:ℕ→ℕ) :
    Size t.j (weight a) (3*q+weight a) 0 (t.den q a) := by
  have aux (s:Finset ℕ) : Size t.j (∑ i∈s,a i) (∑ i∈s,a i) 0 (∏ i∈s, t.L i ^ a i) := by
    induction s using Finset.induction_on with
    | empty => simp [Size]
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      have e := (t.dims i).pow (a i)
      rw [one_mul] at e
      exact e.mul ih
  have h : Size t.j 0 1 0 («X» 2 : Four k) := by simp [Size,degreeOf_X]
  have e := h.pow (3*q)
  rw [zero_mul,one_mul] at e
  simpa only [Nat.zero_add,den,weight] using e.mul (aux (Icc 1 132162))

theorem den_live {z : ι} (hz:z∈t.labels) (q:ℕ) (a:ℕ→ℕ) :
    eval (t.x z) (t.den q a) ≠ 0 := by
  rw [den,map_mul,map_pow,eval_X,map_prod]
  refine mul_ne_zero (pow_ne_zero _ (t.init z hz)) (Finset.prod_ne_zero_iff.mpr ?_)
  intro i hi
  rw [map_pow]
  exact pow_ne_zero _ (t.live z hz i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)

def Can (q m:ℕ) (a:ℕ→ℕ) (F:ι→k) : Prop :=
  ∃ P:Four k, Size t.j (weight a) (3*q+weight a+2*m) m P ∧
    ∀z∈t.labels, eval (t.x z) P = eval (t.x z) (t.den q a) * F z

theorem const (q m:ℕ) (a:ℕ→ℕ) (x:k) : t.Can q m a (fun _=>x) := by
  refine ⟨C x*t.den q a, ((t.den_size q a).scale _).up le_rfl (by omega) (by omega), ?_⟩
  intro z hz
  rw [map_mul,eval_C,mul_comm]

theorem zero (q m:ℕ) (a:ℕ→ℕ) : t.Can q m a (fun _=>0) := t.const q m a 0

variable {t} {F G:ι→k} {q r m n:ℕ} {a b:ℕ→ℕ}

theorem Can.like (h:t.Can q m a F) (he:∀z∈t.labels,G z=F z) : t.Can q m a G := by
  obtain ⟨P,hP,hv⟩ := h
  exact ⟨P,hP,fun z hz => by rw [he z hz,hv z hz]⟩

theorem Can.mul (h:t.Can q m a F) (g:t.Can r n b G) :
    t.Can (q+r) (m+n) (a+b) (fun z => F z*G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  refine ⟨P*Q,(hP.mul hQ).up (weight_add a b).ge ?_ le_rfl,?_⟩
  · rw [weight_add];omega
  intro z hz
  rw [map_mul,den_mul,map_mul,hv z hz,hw z hz]
  ring

theorem Can.raise (h:t.Can q m a F) (hq:q≤r) (hm:m≤n) (ha:a≤b) : t.Can r n b F := by
  have he := h.mul (t.const (r-q) (n-m) (b-a) 1)
  have e:a+(b-a)=b := by funext i;exact Nat.add_sub_of_le (ha i)
  simpa only [Nat.add_sub_of_le hq,Nat.add_sub_of_le hm,e,mul_one] using he

theorem Can.scale (h:t.Can q m a F) (x:k) : t.Can q m a (fun z => F z*x) := by
  obtain ⟨P,hP,hv⟩ := h
  refine ⟨C x*P,hP.scale _,?_⟩
  intro z hz
  rw [map_mul,eval_C,hv z hz];ring

theorem Can.add (h:t.Can q m a F) (g:t.Can q m a G) : t.Can q m a (fun z => F z+G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  exact ⟨P+Q,hP.add hQ,fun z hz => by rw [map_add,hv z hz,hw z hz,mul_add]⟩

theorem can_sum {α:Type} {s:Finset α} {F:α→ι→k}
    (h:∀i∈s,t.Can q m a (F i)) : t.Can q m a (fun z => ∑ i∈s,F i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using t.zero q m a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Sheet

end
section
namespace Sheet
variable (t:Sheet ι k)
def fuel (cut q n:ℕ) : ℕ→ℕ :=
  if t.vary then fun i => if i ≤ cut then n/i else 0 else fun i => if i=1 then q else 0

def pos (n:ℕ) := if t.vary then n else 1

def divAt (n:ℕ) : Four k := «X» 2 ^ 3 * t.L (t.pos n)

theorem pos_ok {n:ℕ} (hn:1 ≤ n) (hn':n ≤ 132162) : 1 ≤ t.pos n ∧ t.pos n ≤ 132162 := by
  unfold pos; split <;> omega

theorem divAt_live {n:ℕ} {z:ι} (hz:z∈t.labels) (hn:1 ≤ n) (hn':n ≤ 132162) :
    eval (t.x z) (t.divAt n) ≠ 0 := by
  rw [divAt,map_mul,map_pow,eval_X]
  have hp := t.pos_ok hn hn'
  exact mul_ne_zero (pow_ne_zero _ (t.init z hz)) (t.live z hz _ hp.1 hp.2)

theorem den_tip {n:ℕ} (hn:1 ≤ n) (hn':n ≤ 132162) : t.den 1 (tip (t.pos n))=t.divAt n := by
  have hp := t.pos_ok hn hn'
  unfold den divAt
  rw [Finset.prod_eq_single_of_mem (t.pos n) (mem_Icc.mpr hp)]
  · simp [tip]
  intro i _ hi
  simp [tip,hi]

theorem fuel_mono {c d q r m n:ℕ} (hc:c ≤ d) (hq:q ≤ r) (hm:m ≤ n) :
    t.fuel c q m  ≤  t.fuel d r n := by
  intro i
  unfold fuel
  split <;> dsimp only
  · split <;> split
    · exact Nat.div_le_div_right hm
    all_goals first | exact Nat.zero_le _ | omega
  split <;> omega

theorem fuel_combine (c q r m n:ℕ) :
    t.fuel c q m + t.fuel c r n  ≤  t.fuel c (q+r) (m+n) := by
  intro i
  rw [Pi.add_apply]
  unfold fuel
  split <;> dsimp only
  · split
    · by_cases hi:i=0
      · simp [hi]
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hi)).mpr
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self m i) (Nat.div_mul_le_self n i)
    omega
  split <;> omega

theorem fuel_next {q m n:ℕ} (hn:1 ≤ n) (hm:m ≤ n) :
    t.fuel (n-1) q m + tip (t.pos n)  ≤  t.fuel n (q+1) n := by
  intro i
  rw [Pi.add_apply]
  unfold fuel pos tip
  split <;> dsimp only
  · by_cases hi:i=n
    · subst i
      rw [if_neg (by omega : ¬ n ≤ n-1), if_pos rfl, if_pos le_rfl, Nat.div_self (by omega)]
    rw [if_neg hi,add_zero]
    split <;> split
    · exact Nat.div_le_div_right hm
    all_goals omega
  split <;> omega

variable {t} {n q m v : ℕ} {F : ι→k} {P : Four k}

theorem Can.tap (h:t.Can q m (t.fuel (n-1) q m) F) (hm:m ≤ n)
    (hn:1 ≤ n) (hn':n ≤ 132162) (hP:Size t.j 1 v 0 P) (hv:v+2*m ≤ 4+2*n) :
    t.Can (q+1) n (t.fuel n (q+1) n)
      (fun z => eval (t.x z) P * F z / eval (t.x z) (t.divAt n)) := by
  refine Can.raise (a:=t.fuel (n-1) q m + tip (t.pos n)) ?_ le_rfl le_rfl (t.fuel_next hn hm)
  obtain ⟨Q,hQ,hval⟩ := h
  have hp := t.pos_ok hn hn'
  refine ⟨Q*P,?_,?_⟩
  · rw [weight_add,tip_weight hp.1 hp.2]
    exact (hQ.mul hP).up le_rfl (by omega) (by omega)
  intro z hz
  rw [map_mul,hval z hz,den_mul,den_tip _ hn hn',map_mul,
    mul_assoc _ (eval (t.x z) (t.divAt n)) _,mul_div_cancel₀ _ (t.divAt_live hz hn hn')]
  ring
end Sheet

end
section
namespace Sheet

structure Series (t:Sheet ι k) (c r a:ℕ) (F:ι→Polynomial k) : Prop where
  ok : a ≤ r
  low : ∀n<r, ∀z∈t.labels, (F z).coeff n = 0
  fits : ∀n<r+c,t.Can (2*n-r-a) (n-a) (t.fuel c (2*n-r-a) (n-a)) (fun z => (F z).coeff n)

variable {t:Sheet ι k} {a b c r s:ℕ} {F G : ι→Polynomial k}

theorem Series.theta (h : t.Series c r a F) :
    t.Series c r a (fun z => Aster71.Plane.QuadTaylor.Euler.theta (F z)) := by
  refine ⟨h.ok,?_,?_⟩
  · intro n hn z hz
    rw [theta_coeff,h.low _ hn z hz,zero_mul]
  intro n hn
  simpa only [theta_coeff] using (h.fits n hn).scale (n:k)

theorem Series.prod (h : t.Series c r a F) (g : t.Series c s b G) :
    t.Series c (r+s) (a+b) (fun z => F z * G z) := by
  refine ⟨Nat.add_le_add h.ok g.ok,?_,?_⟩
  · intro n hn z hz
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < r
    · rw [h.low _ h₀ _ hz,zero_mul]
    rw [g.low _ (by omega : u.2<s) _ hz,mul_zero]
  intro n hn
  simp only [Polynomial.coeff_mul]
  refine can_sum (F:=fun (u : ℕ × ℕ) z => (F z).coeff u.1 * (G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  by_cases h₀ : u.1 < r
  · exact (t.zero ..).like fun z hz => by rw [h.low _ h₀ _ hz,zero_mul]
  by_cases h₁ : u.2 < s
  · exact (t.zero ..).like fun z hz => by rw [g.low _ h₁ _ hz,mul_zero]
  have hr := h.ok
  have hs := g.ok
  have hp := (h.fits u.1 (by omega)).mul (g.fits u.2 (by omega))
  exact hp.raise (by omega) (by omega)
    ((t.fuel_combine c _ _ _ _).trans (t.fuel_mono le_rfl (by omega) (by omega)))

theorem X_series (t : Sheet ι k) (c : ℕ) : t.Series c 1 1 (fun _ => Polynomial.X) := by
  refine ⟨le_rfl,?_,?_⟩
  · intro n hn z hz
    rw [Nat.eq_zero_of_le_zero (by omega : n ≤ 0)]
    simp
  intro n hn
  exact t.const _ _ _ ((Polynomial.X:Polynomial k).coeff n)

theorem Series.pow (h : t.Series c 1 a F) (m : ℕ) :
    t.Series c m (m*a) (fun z => F z ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero,zero_mul]
    exact ⟨le_rfl,fun n hn => False.elim (Nat.not_lt_zero _ hn), fun n _ =>
      t.const _ _ _ ((1:Polynomial k).coeff n)⟩
  | succ j ih => simpa only [pow_succ,Nat.succ_mul] using ih.prod h

theorem Series.term (h : t.Series c 1 0 F) (u v w : ℕ) :
    t.Series c (u+v+w) u (fun z => product u v w (F z)) := by
  simpa only [mul_one,mul_zero,add_zero,product,euler,Aster71.Plane.QuadTaylor.Euler.theta] using
    (((X_series t c).pow u |>.prod (h.pow v)).prod (h.theta.pow w))
end Sheet


end
end
section
open Generic (layer shift contribution window)
local notation "px" => Polynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem eval_layer {P:Four k} (h:degreeOf 1 P ≤ 6) (s t v:k) (b:ℕ) :
    eval ![s,t,v] (layer P 0 b) =
      ∑ y∈range 7, if b ≤ y then
        (y.choose b:k)*eval ![s,t] (Aster71.Plane.QuadTaylor.Euler.Simple.pick P 0 y)*v^(y-b) else 0 := by
  let L := range (degreeOf 0 P+1) ×ˢ range 7
  have hs : bounds P ⊆ L := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (monomial_le_degreeOf 0 hm)),
      mem_range.mpr (Nat.lt_succ_of_le ((monomial_le_degreeOf 1 hm).trans h))⟩
  unfold layer
  rw [Finset.sum_subset hs (by
    intro u hu hn
    simp [EulerFive.pick_out hn])]
  rw [show L=_ from rfl,Finset.sum_product,Finset.sum_eq_single_of_mem 0
    (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp only [eq_self,true_and,map_sum,apply_ite (eval ![s,t,v]),map_zero,map_mul,
      eval_C,incl_eval,map_pow,eval_X]
    rfl
  intro i _ hi
  simp [hi]

end
section
open Generic (layer window shift)
open EulerFive (lift3 size_layer eval_lift)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Sheet
variable {t:Sheet ι k} {n:ℕ} {f:ι→Polynomial k}
def x3 (t:Sheet ι k) (z:ι) : Fin 3→k := ![t.x z 0,t.x z 1,t.x z 2]

theorem charges {P:Four k} {d:ℕ} (hP:Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (hy:degreeOf 1 P ≤ d)
    (hs:t.Series (n-1) 1 0 f) (hn:1 ≤ n) (hn':n ≤ 132162)
    {c:ℕ} {L:Finset (ℕ×ℕ)} (hc: (c=0 ∧ d ≤ 6) ∨ (c=1 ∧ d ≤ 4))
    (hu:∀u∈L,u.1≠0 ∨ u.2+c≠1) :
    t.Can (2*n-1) n (t.fuel n (2*n-1) n) (fun z =>
      ∑ u∈L, Generic.term P 0 c n (f z) (t.x3 z) u / eval (t.x z) (t.divAt n)) := by
  apply can_sum (F:=fun (u:ℕ×ℕ) z =>
    Generic.term P 0 c n (f z) (t.x3 z) u / eval (t.x z) (t.divAt n))
  intro u hv
  have hx := hu u hv
  by_cases h0:u.1+u.2+c=0
  · apply (t.zero ..).like
    intro z _
    simp [Generic.term,product,show u.1=0 by omega,show u.2=0 by omega,
      show c=0 by omega,Polynomial.coeff_one,Nat.ne_of_gt hn]
  by_cases ht:u.1+u.2+c=1
  · have h1 : u.1=1 := by omega
    have hv : Size t.j 1 (d-u.2) 0 (lift3 (layer P u.1 u.2)) := size_layer hP hy _ _
    have hh := (t.const (2*n-2) (n-u.1) (t.fuel (n-1) (2*n-2) (n-u.1))
      (((Polynomial.X:Polynomial k)^u.1).coeff n))
    have ha := hh.tap (Nat.sub_le n u.1) hn hn' hv (by omega)
    rw [show 2*n-2+1=2*n-1 by omega] at ha
    apply ha.like
    intro z hz
    have he : t.x z = ![t.x z 0,t.x z 1,t.x z 2,t.x z 3] := by
      ext i;fin_cases i <;> rfl
    simp only [Generic.term,add_zero,x3,product,show u.2=0 by omega,show c=0 by omega,pow_zero,mul_one]
    conv_rhs => lhs;lhs;rw [he,eval_lift]
  have hh := (hs.term u.1 u.2 c).fits n (by omega)
  have hr := hh.raise (show _ ≤ 2*n-2 by omega) le_rfl
    (t.fuel_mono le_rfl (show _ ≤ 2*n-2 by omega) le_rfl)
  have ha := hr.tap (Nat.sub_le n u.1) hn hn' (size_layer hP hy u.1 u.2) (by omega)
  rw [show 2*n-2+1=2*n-1 by omega] at ha
  apply ha.like
  intro z hz
  have he : t.x z = ![t.x z 0,t.x z 1,t.x z 2,t.x z 3] := by
    ext i;fin_cases i <;> rfl
  simp only [Generic.term,add_zero,x3]
  conv_rhs => lhs;lhs;rw [he,eval_lift]

theorem solve (t:Sheet ι k) (f:ι→Polynomial k) (D N:Four k)
    (hD:Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hN:Aster71.Plane.QuadTaylor.Euler.Simple.narrow N) (hyD:degreeOf 1 D ≤ 4) (hyN:degreeOf 1 N ≤ 6)
    (hz:∀z∈t.labels,(f z).coeff 0=0)
    (hv:∀z∈t.labels, (f z).coeff t.j=t.x z 3)
    (σ:ℕ→k) (hj:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠t.j → σ i≠0)
    (he:∀z∈t.labels,∀ n:ℕ,1 ≤ n → n ≤ 132162 → n≠t.j →
      σ n*eval (t.x z) (t.divAt n) * (f z).coeff n =
      (∑ u∈(window N).erase (0,1), Generic.term N 0 0 n (f z) (t.x3 z) u) -
      ∑ u∈(window D).erase (0,0), Generic.term D 0 1 n (f z) (t.x3 z) u)
    (n:ℕ) (hn:n ≤ 132162) :
    t.Can (2*n-1) n (t.fuel n (2*n-1) n) (fun z => (f z).coeff n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz' : n=0
    · subst n
      exact (t.zero ..).like hz
    have hp := Nat.pos_of_ne_zero hz'
    by_cases hj' : n=t.j
    · subst n
      refine ⟨t.den (2*t.j-1) (t.fuel t.j (2*t.j-1) t.j) * «X» 3,?_,?_⟩
      · have hx : Size t.j 0 0 t.j («X» 3 : Four k) := by simp [Size,degreeOf_X]
        exact ((t.den_size _ _).mul hx).up (by omega) (by omega) (by omega)
      intro z h
      rw [map_mul,eval_X,←hv z h]
    have hs : t.Series (n-1) 1 0 f := by
      refine ⟨Nat.zero_le _,?_,?_⟩
      · intro i hi
        rw [show i=0 by omega]
        exact hz
      intro i hi
      simp only [Nat.sub_zero]
      exact (ih i (by omega) (by omega)).raise le_rfl le_rfl (t.fuel_mono (by omega) le_rfl le_rfl)
    have h1 := charges hN hyN hs hp hn (c:=0) (L:=(window N).erase (0,1))
      (Or.inl ⟨rfl,le_rfl⟩) (by
        intro u hu
        have hx := (mem_erase.mp hu).1
        by_contra! heq
        exact hx (Prod.ext (by dsimp;omega) (by dsimp;omega)))
    have h2 := charges hD hyD hs hp hn (c:=1) (L:=(window D).erase (0,0))
      (Or.inr ⟨rfl,le_rfl⟩) (by
        intro u hu
        have hx := (mem_erase.mp hu).1
        by_contra! hq
        exact hx (Prod.ext (by dsimp;omega) (by dsimp;omega)))
    apply ((h1.add (h2.scale (-1))).scale (σ n)⁻¹).like
    intro z h
    rw [←Finset.sum_div,←Finset.sum_div,mul_neg_one,←sub_eq_add_neg,
      ←sub_div,←he z h n hp hn hj']
    have hm := t.divAt_live h hp hn
    have hne := hj n hp hn hj'
    field_simp
end Sheet

end
section
open Generic (layer shift)
section
open Arc Generic.Budget
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Sheet
variable (t:Sheet ι k)

def profile : Rect := if t.vary then ![7,7,11,1] else ![1,1,5,1]

theorem profile_pos : ∀i,0<t.profile i := by
  intro i
  unfold profile
  split <;> fin_cases i <;> decide

def ψ (z:ι) : Wide k →ₐ[k] k :=
  { toRingHom := eval (t.x z), commutes' := fun _ => eval_C _ }

theorem fuel_le (n:ℕ) : weight (t.fuel n (2*n-1) n)  ≤  if t.vary then 13*n else 2*n := by
  unfold fuel
  split
  · exact Arc.sum_le _ n (by
      intro j hj hk
      split
      · exact Nat.div_mul_le_self n j
      simp)
  simp only [weight]
  rw [Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp
  intro i _ hi
  simp [hi]

theorem room_fit {J:ℕ} (hj:1 ≤ J) (htu:J ≤ t.j)
    {P:Four k} {n:ℕ} (h:Size t.j (weight (t.fuel n (2*n-1) n))
      (3*(2*n-1)+weight (t.fuel n (2*n-1) n)+2*n+1) n P) :
    P∈(fast (stride k t.profile t.profile_pos J hj)).W (n+1) := by
  apply Arc.mem_room.mpr
  intro i
  obtain ⟨h0,h1,h2,h3⟩ := h
  have hh := t.fuel_le n
  have he : degreeOf 3 P ≤ 2*(n+1)/J := by
    apply (Nat.le_div_iff_mul_le hj).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ htu).trans (h3.trans (by omega))
  unfold profile sizes
  by_cases hv:t.vary=true <;> fin_cases i <;>
    simp only [hv, if_true, Bool.false_eq_true, if_false] at hh ⊢ <;>
    norm_num at * <;> omega

theorem packet {J:ℕ} (hj:1 ≤ J) (htu:J ≤ t.j)
    (δ : ι→Polynomial k) (hv:∀ z∈t.labels,t.x z 2=(δ z).coeff 0)
    (h : ∀ i ≤ 132162, t.Can (2*i-1) i (t.fuel i (2*i-1) i)
      (fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff i)) :
    Covers (fast (stride k t.profile t.profile_pos J hj)) t.labels t.ψ δ := by
  intro n hn
  let q := 2*n-1
  let a := t.fuel n q n
  let W := (fast (stride k t.profile t.profile_pos J hj)).W (n+1)
  have fit (l:ℕ) (hl:l ≤ n) : ∃ P:Four k, P∈W ∧ ∀ z∈t.labels,
      eval (t.x z) P=eval (t.x z) (t.den q a)*(δ z).coeff l := by
    by_cases h0:l=0
    · subst l
      have hx : Size t.j 0 1 0 («X» 2 : Four k) := by simp [Size,degreeOf_X]
      refine ⟨t.den q a*«X» 2, t.room_fit hj htu ?_,?_⟩
      · exact ((t.den_size q a).mul hx).up (by unfold a q;omega)
          (by unfold a q;omega) (by omega)
      intro z h
      rw [map_mul,eval_X,hv z h]
    obtain ⟨P,hP,hvP⟩ := (h l (by omega)).raise (show 2*l-1 ≤ q by unfold q;omega) hl
      (t.fuel_mono hl (show 2*l-1≤q by unfold q;omega) hl)
    refine ⟨P,t.room_fit hj htu (hP.up le_rfl (Nat.le_succ _) le_rfl),?_⟩
    intro z hz'
    simpa only [Aster71.Plane.Cubic.Grid.Generic.shift,Polynomial.coeff_sub,Polynomial.coeff_C_of_ne_zero h0,
      sub_zero] using hvP z hz'
  choose! P hP hval using fit
  refine ⟨t.den q a,P,t.room_fit hj htu ?_,hP,
    fun z hz' => ⟨t.den_live hz' _ _, fun l hl => hval l hl z hz'⟩⟩
  exact (t.den_size q a).up le_rfl (by unfold a q;omega) (by omega)
end Sheet

end
section
open EulerFive (root_zero quadratic line tag_eval)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem edge_six_quad {g:Polynomial k} {s t:k} {D N:Four k}
    {a b c e : PairPoly k} (w:k)
    (hD : degreeOf 1 D ≤ 4) (hN : degreeOf 1 N ≤ 6) (hz : g.coeff 0 ≠ 0)
    (he : Polynomial.X^132187 ∣ applyTo g s t D * theta g - applyTo g s t N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=3 then a else 0)+(if j=4 then e else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=4 then a else 0)+(if j=5 then b else 0)+(if j=6 then c else 0)) :
    eval ![s,t,g.coeff 0,w] (quadratic a b c)=0 ∧
    ∀ n:ℕ, (n:k)*eval ![s,t,g.coeff 0] (layer D 0 0)-eval ![s,t,g.coeff 0] (layer N 0 1) =
      (g.coeff 0)^3*eval ![s,t,g.coeff 0,w] (line a b e n) := by
  have hh := root_zero he
  rw [eval_layer hN] at hh
  norm_num [Finset.sum_range_succ,hN0,Nat.choose] at hh
  have hroot : eval ![s,t] a + eval ![s,t] b * g.coeff 0 +
      eval ![s,t] c * (g.coeff 0)^2=0 := by
    apply (mul_eq_zero.mp (show (g.coeff 0)^4 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hz)
    convert hh using 1
    ring
  refine ⟨?_,fun n => ?_⟩
  · simpa [quadratic,tag_eval] using hroot
  rw [eval_layer (hD.trans Dp),eval_layer hN]
  norm_num [Finset.sum_range_succ,hN0,hD0,Nat.choose,line,tag_eval]
  linear_combination -6*(g.coeff 0)^3*hroot

end
section
open Arc (sizes Rect mix amplify)
variable {α : Type} {Γ : Finset ι} {δ : ι → Polynomial k} {I : Finset α} {site value : α → k}
open EulerFive (fourth linearized)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem count (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  4) (hN : degreeOf 1 N  ≤  6)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (j J:ℕ) (hj:1 ≤ J) (hj':J ≤ 132162) (hc:J ≤ j)
    (w:ι→k) (hw:∀z∈Γ,(Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff j=w z)
    (b:Bool) (L:ℕ→Four k) (hL:∀i,Size j 1 1 0 (L i))
    (hl:∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 → eval ![S z,T z,(δ z).coeff 0,w z] (L i)≠0)
    (σ:ℕ→k) (hs:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠j → σ i≠0)
    (hr:∀z∈Γ,∀n:ℕ,
      (n:k)*eval ![S z,T z,(δ z).coeff 0] (layer D 0 0) -
        eval ![S z,T z,(δ z).coeff 0] (layer N 0 1) =
      σ n*((δ z).coeff 0 ^ 3*eval ![S z,T z,(δ z).coeff 0,w z] (L (if b then n else 1))))
    (F G:Four k) (r t:Rect) (hf:F≠0) (hg:G≠0)
    (hp:IsRelPrime F G) (hF:sizes F ≤ r) (hG:sizes G ≤ t)
    (hv:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,w z] F=0 ∧ eval ![S z,T z,(δ z).coeff 0,w z] G=0) :
    Γ.card*J^2  ≤  2*(2*194310)^2*mix (amplify (if b then ![7,7,11,1] else ![1,1,5,1]) J) r t := by
  let u : Sheet ι k := ⟨Γ,fun z => ![S z,T z,(δ z).coeff 0,w z],j,b,L,hL,h0,hl⟩
  have hh : ∀i ≤ 132162, u.Can (2*i-1) i (u.fuel i (2*i-1) i)
      (fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff i) := by
    apply u.solve (fun z=>Aster71.Plane.Cubic.Grid.Generic.shift (δ z)) D N hd hn hD hN (fun z _ => Generic.shift_zero _) hw σ hs
    intro z hz n h1 h2 h3
    have ht := linearized (he z hz) n h2
    rw [hr z hz n] at ht
    rw [Sheet.divAt,map_mul, map_pow,eval_X]
    exact ht
  have hpack := u.packet hj hc δ (fun z _ => rfl) hh
  exact Arc.project_j u.profile u.profile_pos J hj hj' r t hf hg hp hF hG
    h.hN h.hA h.overlap h.hs h.hz h.hd h.hi hpack (fun z hz => (hv z hz).1) (fun z hz => (hv z hz).2)

theorem count_no (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  4) (hN : degreeOf 1 N  ≤  6)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (b:Bool) (L:ℕ→Four k) (hL:∀i,Size 132163 1 1 0 (L i))
    (hl:∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 → eval ![S z,T z,(δ z).coeff 0,0] (L i)≠0)
    (σ:ℕ→k) (hs:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠132163 → σ i≠0)
    (hr:∀z∈Γ,∀n:ℕ,
      (n:k)*eval ![S z,T z,(δ z).coeff 0] (layer D 0 0) -
        eval ![S z,T z,(δ z).coeff 0] (layer N 0 1) =
      σ n*((δ z).coeff 0 ^ 3*eval ![S z,T z,(δ z).coeff 0,0] (L (if b then n else 1))))
    (F:Four k) (d:ℕ) (hf:F≠0) (hF:Size 1 1 d 0 F)
    (hv:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,0] F=0) :
    Γ.card  ≤  2*(2*194310)^2*mix (amplify (if b then ![7,7,11,1] else ![1,1,5,1]) 1)
      ![1,1,d,0] ![0,0,0,1] := by
  have hw : ∀z∈Γ,(Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff 132163=0 := by
    intro z hz
    have hd := h.hd z hz
    rw [Aster71.Plane.Cubic.Grid.Generic.shift,Polynomial.coeff_sub,Polynomial.coeff_C_of_ne_zero (by decide : 132163≠0),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  have hs₃ : sizes («X» 3:Four k) ≤ ![0,0,0,1] := by
    intro i
    fin_cases i <;> simp [sizes,degreeOf_X]
  have hc := count h S T D N hd hn hD hN h0 he 132163 1 Dp Dp
    Dp (fun _=>0) hw b L hL hl σ hs hr F («X» 3) _ _ hf (X_ne_zero _) (fourth hF hf)
    hF.rect hs₃ (fun z hz=>⟨hv z hz,by simp⟩)
  rwa [one_pow,mul_one] at hc

end
end
end Aster71.Plane.Cubic.Grid.EulerSix
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset QuadTaylor.Euler QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι α : Type} [Field k] [CharP k 2130706433]
  {Γ : Finset ι} {δ : ι → Polynomial k} {I : Finset α} {site value : α → k}
open EulerFive
open Generic (shift layer)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
theorem Chart.euler_six_quad_free (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  4) (hN : degreeOf 1 N  ≤  6)
    (a b c e : PairPoly k)
    (ha : ∀ i, degreeOf i a  ≤  1) (hb : ∀ i, degreeOf i b  ≤  1)
    (hc : ∀ i, degreeOf i c  ≤  1) (he' : ∀ i, degreeOf i e  ≤  1)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=3 then a else 0)+(if j=4 then e else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=4 then a else 0)+(if j=5 then b else 0)+(if j=6 then c else 0))
    (hR : ∀j : ℕ,1 ≤ j → j ≤ 132162 → EulerFive.quadRes a b c e j ≠ 0)
    (hx : ∀z∈Γ, eval ![S z,T z] (EulerFive.quadRes a b c e 1) ≠ 0)
    (hy : ∀z∈Γ, eval ![S z,T z] (if a=0 then b else a) ≠ 0)
    (hf:∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 →
      eval ![S z,T z,(δ z).coeff 0,0] (line a b e i)≠0) :
    Γ.card  ≤  2*(2*194310)^2*252 := by
  by_cases hg:Γ.Nonempty
  · obtain ⟨z₀,hz₀⟩ := hg
    have edge (z:ι) (hz:z∈Γ) (w:k) :=
      EulerSix.edge_six_quad w hD hN (h0 z hz) (he z hz) hD0 hN0
    have hh := EulerSix.count_no h S T D N hd hn hD hN h0 he true (line a b e)
      (line_size ha hb he' 132163) hf (fun _=>1) (fun _ _ _ _ => one_ne_zero)
      (fun z hz n => by simpa using (edge z hz 0).2 n)
      (quadratic a b c) 2 (quad_ne (hy z₀ hz₀) c) (quadratic_size ha hb hc)
      (fun z hz => (edge z hz 0).1)
    exact hh
  simp [Finset.not_nonempty_iff_eq_empty.mp hg]


end
section
theorem Chart.euler_six_quad_fixed (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  4) (hN : degreeOf 1 N  ≤  6)
    (a b c e : PairPoly k)
    (ha : ∀ i, degreeOf i a  ≤  1) (hb : ∀ i, degreeOf i b  ≤  1)
    (hc : ∀ i, degreeOf i c  ≤  1) (he' : ∀ i, degreeOf i e  ≤  1)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=3 then a else 0)+(if j=4 then e else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=4 then a else 0)+(if j=5 then b else 0)+(if j=6 then c else 0))
    (hR : ∀j : ℕ,1 ≤ j → j ≤ 132162 → EulerFive.quadRes a b c e j ≠ 0)
    (hx : ∀z∈Γ, eval ![S z,T z] (EulerFive.quadRes a b c e 1) ≠ 0)
    (hy : ∀z∈Γ, eval ![S z,T z] (if a=0 then b else a) ≠ 0)
    (j:ℕ) (hj:1 ≤ j) (hj':j ≤ 132162)
    (hf:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,0] (line a b e j)=0) :
    Γ.card*j  ≤  2*(2*194310)^2*16 := by
  by_cases hg:Γ.Nonempty
  · obtain ⟨z₀,hz₀⟩ := hg
    have edge (z:ι) (hz:z∈Γ) (w:k) :=
      EulerSix.edge_six_quad w hD hN (h0 z hz) (he z hz) hD0 hN0
    let w := fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff j
    have hval (z:ι) (hz:z∈Γ) : eval ![S z,T z,(δ z).coeff 0,w z] (line a b e j)=0 := by
      simpa [line,tag_eval] using hf z hz
    have hp (z:ι) (hz:z∈Γ) : eval ![S z,T z,(δ z).coeff 0,w z] (polar a e)≠0 := by
      intro hh
      apply live_one (hx z hz) (hy z hz) (h0 z hz) (edge z hz (w z)).1
      rw [line_diff _ _ _ 1 j,map_add,hval z hz,map_mul,hh,mul_zero,zero_add]
    have hs (i:ℕ) (_:1 ≤ i) (h2:i ≤ 132162) (hne:i≠j) : (i:k)-(j:k)≠0 := by
      exact sub_ne_zero.mpr (fun h=>hne (CharP.natCast_injOn_Iio k 2130706433
        (show i<2130706433 by omega) (show j<2130706433 by omega) h))
    obtain ⟨U,V,hu,hv,huv,hU,hV,hpair⟩ :=
      resonant_pair hj' ha hb hc he' (hR j hj hj') (hy z₀ hz₀)
    have hh := EulerSix.count h S T D N hd hn hD hN h0 he j j hj hj' le_rfl w (fun _ _=>rfl) false
      (fun _=>polar a e) (fun _=>affine_size ha he' j)
      (fun z hz _ _ _=>hp z hz) (fun n=>(n:k)-(j:k)) hs
      (fun z hz n=>by
        rw [(edge z hz (w z)).2 n,line_diff _ _ _ n j,
          map_add,hval z hz,map_mul,eval_C,zero_add]
        ring)
      U V _ _ hu hv huv hU hV
      (fun z hz=>hpair (S z) (T z) _ (w z) (hy z hz) (h0 z hz)
        (edge z hz (w z)).1 (hval z hz))
    have mx : Arc.mix (Arc.amplify ![1,1,5,1] j) ![1,1,2,0] ![1,1,1,0]=16*j := by
      simp [Arc.mix,Arc.amplify]
      ring
    apply Nat.le_of_mul_le_mul_right _ (show 0<j from hj)
    rw [mul_assoc,←pow_two,mul_assoc (2*(2*194310)^2),←mx]
    exact hh
  simp [Finset.not_nonempty_iff_eq_empty.mp hg]


end
section
theorem Chart.euler_six_quad (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  4) (hN : degreeOf 1 N  ≤  6)
    (a b c e : PairPoly k)
    (ha : ∀ i, degreeOf i a  ≤  1) (hb : ∀ i, degreeOf i b  ≤  1)
    (hc : ∀ i, degreeOf i c  ≤  1) (he' : ∀ i, degreeOf i e  ≤  1)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=3 then a else 0)+(if j=4 then e else 0))
    (hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=4 then a else 0)+(if j=5 then b else 0)+(if j=6 then c else 0))
    (hR : ∀j : ℕ,1 ≤ j → j ≤ 132162 → EulerFive.quadRes a b c e j ≠ 0)
    (hx : ∀z∈Γ, eval ![S z,T z] (EulerFive.quadRes a b c e 1) ≠ 0)
    (hy : ∀z∈Γ, eval ![S z,T z] (if a=0 then b else a) ≠ 0) :
    Γ.card  ≤  2*(2*194310)^2*460 := by
  let m (z:ι) (j:ℕ) := eval ![S z,T z,(δ z).coeff 0,0] (line a b e j)
  let free := Γ.filter fun z => ∀j:ℕ,1 ≤ j → j ≤ 132162 → m z j≠0
  let fixed (j:ℕ) := Γ.filter fun z => m z j=0
  have hfree : free.card  ≤  2*(2*194310)^2*252 := by
    have hs : free ⊆ Γ := filter_subset _ _
    exact Chart.euler_six_quad_free (subchart h hs) S T D N hd hn hD hN a b c e ha hb hc he'
      (fun z hz=>h0 z (hs hz)) (fun z hz=>he z (hs hz)) hD0 hN0 hR
      (fun z hz=>hx z (hs hz)) (fun z hz=>hy z (hs hz)) (fun _ hz=>(mem_filter.mp hz).2)
  have hfix (j:ℕ) (hj:1 ≤ j) (hj':j ≤ 132162) :
      (fixed j).card*j  ≤  2*(2*194310)^2*16 := by
    have hs : fixed j ⊆ Γ := filter_subset _ _
    exact Chart.euler_six_quad_fixed (subchart h hs) S T D N hd hn hD hN a b c e ha hb hc he'
      (fun z hz=>h0 z (hs hz)) (fun z hz=>he z (hs hz)) hD0 hN0 hR
      (fun z hz=>hx z (hs hz)) (fun z hz=>hy z (hs hz)) j hj hj'
      (fun _ hz=>(mem_filter.mp hz).2)
  have hsum := Arc.sum_le (fun j=>(fixed j).card) _ hfix
  have hu : Γ ⊆ free ∪ (Icc 1 132162).biUnion fixed := by
    intro z hz
    by_cases hr : ∀j:ℕ,1 ≤ j → j ≤ 132162 → m z j≠0
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hr⟩)
    push Not at hr
    obtain ⟨j,hj,hj',hval⟩ := hr
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_Icc.mpr ⟨hj,hj'⟩,mem_filter.mpr ⟨hz,hval⟩⟩)
  exact (card_le_card hu).trans ((card_union_le ..).trans
    ((Nat.add_le_add hfree (card_biUnion_le.trans hsum)).trans Dp))


end
end Aster71.Plane.Cubic.Grid
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open Cubic.Grid.EulerFive (quadRes)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Pent

theorem layer_six_quad (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 6) (hB:degreeOf 1 B ≤ 4)
    (ht : mc («X»-C ξ)^5 ∣ tube ξ r (law A B)) :
    let a := Euler.Simple.pick (drift ξ r A) 0 4
    let b := Euler.Simple.pick (drift ξ r A) 0 5
    let c := Euler.Simple.pick (drift ξ r A) 0 6
    let e := Euler.Simple.pick (drift ξ r B) 1 4
    (a≠0 ∨ b≠0 ∨ c≠0) ∧
    (∀j,Euler.Simple.pick (drift ξ r A) 0 j=(if j=4 then a else 0)+(if j=5 then b else 0)+(if j=6 then c else 0)) ∧
    ∃ D : Form k, drift ξ r B=mx 0*D ∧ Aster71.Plane.QuadTaylor.Euler.Simple.narrow D ∧ degreeOf 1 D ≤ 4 ∧
      ∀j,Euler.Simple.pick D 0 j=(if j=3 then a else 0)+(if j=4 then e else 0) := by
  obtain ⟨⟨j,hj⟩,D,hD,hd,hdeg,hp⟩ := divide_face h (by omega) ht
  obtain ⟨ha,hb,he⟩ := origin_coeffs ht
  have hn : degreeOf 1 (drift ξ r A) ≤ 6 := (drift_degree ..).trans hA
  have hv : degreeOf 1 (drift ξ r B) ≤ 4 := (drift_degree ..).trans hB
  refine ⟨?_,?_,D,hD,hd,hdeg.trans hB,?_⟩
  · have h1 : 4 ≤ j := by by_contra! hx;exact hj (ha _ (by omega))
    have h2 : j ≤ 6 := by by_contra! hx;exact hj (pick_above 0 j (by omega))
    interval_cases j <;> tauto
  · intro i
    by_cases hm : i<4
    · rw [ha _ (by omega)]
      simp [show i≠4 by omega,show i≠5 by omega,show i≠6 by omega]
    by_cases hi : 6 < i
    · rw [pick_above 0 i (by omega)]
      simp [show i≠4 by omega,show i≠5 by omega,show i≠6 by omega]
    have : i ≤ 6 := by omega
    have : 4 ≤ i := by omega
    interval_cases i <;> simp
  · intro i
    rw [hp]
    by_cases hi : 4 < i
    · rw [pick_above 1 i (by omega)]
      simp [show i≠3 by omega,show i≠4 by omega]
    by_cases hl : i<3
    · rw [he i (by omega),ha _ (by omega)]
      simp [show i≠3 by omega,show i≠4 by omega]
    have : i ≤ 4 := by omega
    have : 3 ≤ i := by omega
    interval_cases i <;> simp [he 3 Dp]
end Pent

end
section
open Pent
variable [Infinite k] [CharP k 2130706433]
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem Firm.miss_six_quad (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 6) (hB:degreeOf 1 B ≤ 4)
    (ht : mc («X»-C ξ)^5 ∣ tube ξ r (law A B)) (ha' : Euler.Simple.pick (drift ξ r A) 0 4 ≠ 0)
    (hR : ∀j:ℕ, 1≤j → j≤132162 →
      quadRes (Euler.Simple.pick (drift ξ r A) 0 4)
        (Euler.Simple.pick (drift ξ r A) 0 5) (Euler.Simple.pick (drift ξ r A) 0 6)
        (Euler.Simple.pick (drift ξ r B) 1 4) j ≠ 0) :
    (Γ.filter fun z=>(g z).eval ξ ≠ r).card  ≤  2*(2*194310)^2*496 := by
  obtain ⟨_,hN,D,hD,hd,hD',hD₀⟩ := layer_six_quad h hA hB ht
  let a := Euler.Simple.pick (drift ξ r A) 0 4
  let b := Euler.Simple.pick (drift ξ r A) 0 5
  let c := Euler.Simple.pick (drift ξ r A) 0 6
  let e := Euler.Simple.pick (drift ξ r B) 1 4
  let P := if a=0 then b else a
  let R := quadRes a b c e 1
  have ht' : a≠0 ∨ b≠0 := Or.inl ha'
  have hp : P≠0 := by
    unfold P
    split
    · next hh => exact ht'.resolve_left (not_not.mpr hh)
    assumption
  have hn := narrow_drift ξ r h.num.2
  have he := narrow_drift ξ r h.den.2
  have ha := pick_bound hn 0 4
  have hb := pick_bound hn 0 5
  have hc := pick_bound hn 0 6
  have hw := pick_bound he 1 4
  have hP : ∀i,degreeOf i P  ≤  1 := by
    unfold P
    split
    · exact hb
    · exact ha
  let M := Γ.filter fun z => (g z).eval ξ ≠ r
  have hm : M⊆Γ := filter_subset ..
  let keep := fun z => ev ![S z,T z] P ≠ 0
  let good := fun z => ev ![S z,T z] R ≠ 0
  let U := M.filter keep
  let V := U.filter good
  have hu : U⊆M := filter_subset ..
  have hv : V⊆U := filter_subset ..
  have hm' := Subset.trans hu hm
  have hm'' := Subset.trans hv hm'
  have he₁ := label_width h (by decide : 1 ≤ 6) hA (by omega) (Δ:=M.filter fun z=>¬keep z)
    (Subset.trans (filter_subset ..) hm) hp hP (fun _ hz=>not_not.mp (mem_filter.mp hz).2)
  have he₂ := label_width h (by decide : 1 ≤ 6) hA (by omega) (Δ:=U.filter fun z=>¬good z)
    (Subset.trans (filter_subset ..) hm') (hR 1 le_rfl Dp)
    (quad_width ha hb hc hw 1) (fun _ hz=>not_not.mp (mem_filter.mp hz).2)
  have hf := (graph_chart h ξ r hm'').euler_six_quad S T D (drift ξ r A) hd hn hD'
    ((drift_degree ..).trans hA) a b c e ha hb hc hw (fun z hz=>by
      rw [coeff_sub,taylor_coeff_zero,coeff_C_zero]
      exact sub_ne_zero.mpr (mem_filter.mp (hu (hv hz))).2)
    (fun z hz=>vertical h hD z (hm'' hz)) hD₀ hN hR
    (fun _ hz=>(mem_filter.mp hz).2) (fun _ hz=>(mem_filter.mp (hv hz)).2)
  have hu' : U.card + (M.filter fun z=>¬keep z).card = M.card :=
    card_filter_add_card_filter_not keep
  have hv' : V.card + (U.filter fun z=>¬good z).card = U.card :=
    card_filter_add_card_filter_not good
  change M.card  ≤  _
  omega


end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
section
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {P Q : K[X][X]} {e u w t c : ℕ}
    {U V : K[X]} {a b : K}
open scoped Classical
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
def bank (u : ℕ) : ℕ :=
  match u with
  | 2 => 4
  | 3 => 13
  | 4 => 25
  | 5 => 40
  | 6 => 55
  | _ => 0

def bankSite (P : K[X][X]) (U : K[X]) (a b : K) (u : ℕ) :=
  u=5 ∧ U.rootMultiplicity a=1 ∧ ¬ vertical_order (moved a b P) 4

private theorem bank_free (hu : u≤4) (p : Prop) [Decidable p] :
    (bank u+2-(0+(if p then 4 else 0)+0))/3 ≤ ridge 10 u-(0+(if p then 3 else 0)) := by
  by_cases hp : p <;> simp only [hp,if_true,if_false] <;> interval_cases u <;> decide +kernel

private theorem bank_fixed (hu : u≤6) (ht : t≠0) (h : ¬(u=5 ∧ t=1)) (h' : ¬(u=5 ∧ t=2)) :
    (bank u+2-(19*t+0+0))/3 ≤ ridge 6 u-(6*t+0) := by
  by_cases hh : t≤2
  · interval_cases t
    · contradiction
    all_goals interval_cases u <;> first | omega | decide +kernel
  have hb : bank u ≤ 55 := by interval_cases u <;> decide +kernel
  omega

theorem local_bank (hu : u≤6)
    (hU : U≠0) (hd : P.natDegree=4) (hf : P.IsPrimitive)
    (ho : Koala29.Contact.Syl.ordinary (moved a b (C U * P)) (u-1)) (hv : vertical_order (moved a b (C U * P)) u) :
    («X» : K[X])^((bank u+2-(19*U.rootMultiplicity a+(if eligible P U a b u then 4 else 0)+
      (if bankSite P U a b u then 3 else 0)))/3) ∣ polarDisc 4 (moved a b P) := by
  have he : (moved a b P).natDegree≤4 := by rw [moved_natDegree,hd]
  by_cases hz : U.rootMultiplicity a=0
  · refine dvd_trans (pow_dvd_pow _ ?_) (local_ridge (e:=3) (c:=10) Dp hu hU hd hf ho hv)
    have hq : ¬ bankSite P U a b u := fun h => by have := h.2.1; omega
    rw [map_mul,moved_cast] at hv
    rw [hz,mul_zero,mul_zero,if_neg hq]
    exact bank_free (vertical_cap he (prim_moved hf _ _) (vertical_scalar hU hv hz)) _
  have hq : ¬eligible P U a b u := fun h => hz h.1
  have h := local_ridge (e:=3) (c:=6) Dp hu hU hd hf ho hv
  rw [if_neg hq] at h ⊢
  by_cases hx : u=5 ∧ U.rootMultiplicity a=1
  · obtain ⟨rfl,ht⟩ := hx
    rw [ht] at h ⊢
    by_cases hm : vertical_order (moved a b P) 4
    · rw [map_mul,moved_cast] at ho
      have h₃ := ordinary_scalar hU ho
      rw [ht] at h₃
      have h' := polarDisc_order (e:=3) (w:=3) (t:=4) Dp Dp
        (.inl Dp) h₃ hm
      refine dvd_trans (pow_dvd_pow _ ?_) h'
      split <;> decide +kernel
    rw [if_pos (show bankSite P U a b 5 from ⟨rfl,ht,hm⟩)]
    exact dvd_trans (pow_dvd_pow _ (by decide +kernel)) h
  rw [if_neg (show ¬bankSite P U a b u from fun h => hx ⟨h.1,h.2.1⟩)]
  by_cases hx' : u=5 ∧ U.rootMultiplicity a=2
  · obtain ⟨rfl,ht⟩ := hx'
    rw [ht]
    rw [map_mul,moved_cast] at ho
    have h₂ := ordinary_scalar hU ho
    rw [ht] at h₂
    have h' := polarDisc_order (e:=3) (w:=2) (t:=2) le_rfl Dp
      (.inl Dp) h₂ (fun i hi => (dvd_pow_self _ (by omega : 2-i≠0)).trans (h₂ i))
    exact dvd_trans (pow_dvd_pow _ (by decide +kernel)) h'
  exact dvd_trans (pow_dvd_pow _ (bank_fixed hu hz hx hx')) h

end
section
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {N z : ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
theorem bank_total
    (hU : U≠0) (hd : P.natDegree=4) (hf : P.IsPrimitive)
    (he : ((4:ℕ):K)≠0) (hw : weighted P N ((4)*N+z))
    (hn : polarDisc (4) P ≠ 0) (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, μ i≤6 ∧ Koala29.Contact.Syl.ordinary (moved (site i) (value i) (C U * P)) (μ i-1) ∧
      vertical_order (moved (site i) (value i) (C U * P)) (μ i)) :
    (∑ i∈I,bank (μ i)) ≤ 3*(3*(4*N+2*z)) +
      19*(∑ i∈I,U.rootMultiplicity (site i)) +
      4*(I.filter fun i => eligible P U (site i) (value i) (μ i)).card +
      3*(I.filter fun i => bankSite P U (site i) (value i) (μ i)).card := by
  let r (i : ι) := bank (μ i)
  let s (i : ι) := 19*U.rootMultiplicity (site i)
  let t (i : ι) := if eligible P U (site i) (value i) (μ i) then 4 else 0
  let w (i : ι) := if bankSite P U (site i) (value i) (μ i) then 3 else 0
  let d (i : ι) := (r i+2-(s i+t i+w i))/3
  have hx : ∑ i∈I,d i ≤ 3*(4*N+2*z) := by
    refine (charge_length hn hi ?_).trans (polarDisc_height (e:=3) hw)
    intro i h
    obtain ⟨hu,ho,hv⟩ := hm i h
    rw [← xd_taylor,← polarDisc_moved (site i) (value i) hd he]
    exact local_bank hu hU hd hf ho hv
  have hs : ∑ i∈I,s i = 19*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 4*(I.filter fun i => eligible P U (site i) (value i) (μ i)).card := by
    unfold t
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  have hw' : ∑ i∈I,w i = 3*(I.filter fun i => bankSite P U (site i) (value i) (μ i)).card := by
    unfold w
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [← hs,← ht,← hw']
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hx) _) _) _)
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold d r;omega

end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e c N : ℕ}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {ξ r : k}
section
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000
section
def Bare (U : (Frozen k)[X]) : Prop :=
  ∀ w : k[X], w.map (Aster71.Plane.Cramer.incl k) ∣ U → w.natDegree=0

theorem Bare.eval (hb : Bare U) (a : k) : U.eval (Aster71.Plane.Cramer.incl k a)≠0 := by
  intro h
  have ht := hb («X»-C a) (by rw [Polynomial.map_sub,map_C,map_X];exact dvd_iff_isRoot.mpr h)
  rw [natDegree_X_sub_C] at ht
  contradiction

theorem bare_split (U : (Frozen k)[X]) (hu : U≠0) :
    ∃ F : k[X], ∃ V : (Frozen k)[X], U=F.map (Aster71.Plane.Cramer.incl k)*V ∧ Bare V := by
  let p (i : ℕ) := ∃ F : k[X], F.natDegree=i ∧ F.map (Aster71.Plane.Cramer.incl k)∣U
  have hz : p 0 := ⟨1,by simp,by simp⟩
  obtain ⟨F,hF,V,hV⟩ := Nat.findGreatest_spec (Nat.zero_le U.natDegree) hz
  refine ⟨F,V,hV,fun w h => ?_⟩
  have hw : (F*w).map (Aster71.Plane.Cramer.incl k)∣U := by
    rw [hV,Polynomial.map_mul]
    exact mul_dvd_mul_left _ h
  have hd := natDegree_le_of_dvd hw hu
  rw [natDegree_map] at hd
  have hg := Nat.le_findGreatest (P:=p) hd ⟨F*w,rfl,hw⟩
  have hf : F*w≠0 := fun h => by rw [h,Polynomial.map_zero] at hw;exact hu (zero_dvd_iff.mp hw)
  rw [natDegree_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf),hF] at hg
  omega

theorem Bare.height (hb : Bare U) {R : (Frozen k)[X]} {w f : k[X]}
    (hr : R≠0) (hw : w≠0) (h : w.map (Aster71.Plane.Cramer.incl k)*R=f.map (Aster71.Plane.Cramer.incl k)*U) :
    U.natDegree ≤ R.natDegree := by
  let g := GCDMonoid.gcd f w
  have hg : g≠0 := gcd_ne_zero_of_right hw
  have hg' : g.map (Aster71.Plane.Cramer.incl k)≠0 := (Polynomial.map_eq_zero _).not.mpr hg
  have hc : IsCoprime (w/g) (f/g) := (isCoprime_div_gcd_div_gcd (p:=f) hw).symm
  have he : (w/g).map (Aster71.Plane.Cramer.incl k)*R=(f/g).map (Aster71.Plane.Cramer.incl k)*U := by
    apply mul_left_cancel₀ hg'
    rw [←mul_assoc,←mul_assoc,←Polynomial.map_mul,←Polynomial.map_mul,
      EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right _ _),
      EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left _ _)]
    exact h
  have hd := hb (w/g) ((hc.map (mapRingHom (Aster71.Plane.Cramer.incl k))).dvd_of_dvd_mul_left (by
    change (w/g).map (Aster71.Plane.Cramer.incl k) ∣ (f/g).map (Aster71.Plane.Cramer.incl k)*U
    rw [←he]
    exact dvd_mul_right ..))
  have hx : (w/g).map (Aster71.Plane.Cramer.incl k)≠0 :=
    (Polynomial.map_eq_zero _).not.mpr (right_div_gcd_ne_zero hw)
  have hu := natDegree_le_of_dvd (show U ∣ (w/g).map (Aster71.Plane.Cramer.incl k)*R by
    rw [he];exact dvd_mul_left ..) (mul_ne_zero hx hr)
  rwa [natDegree_mul hx hr,natDegree_map,hd,zero_add] at hu

end
section
section
variable {K : Type} [Field K] [Algebra k K]
def castRows (L : K →ₗ[k] k) (R : K[X]) :=
  ∑i∈range (R.natDegree+1),C (L (R.coeff i))*«X»^i

theorem castRows_at (L : K →ₗ[k] k) (R : K[X]) (x : k) :
    (castRows (k:=k) L R).eval x = L (R.eval (algebraMap k K x)) := by
  unfold castRows
  rw [eval_finsetSum,eval_eq_sum_range (algebraMap k K x),map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm (R.coeff i),map_pow (algebraMap k K) x i |>.symm]
  rw [←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem castRows_aux (L : K →ₗ[k] k) (R : K[X]) :
    (castRows (k:=k) L R).natDegree≤R.natDegree ∧
    (castRows (k:=k) L R).coeff R.natDegree=L R.leadingCoeff := by
  have hc (j : ℕ) : (castRows (k:=k) L R).coeff j =
      ∑i∈range (R.natDegree+1),if j=i then L (R.coeff i) else 0 := by
    simp only [castRows,finsetSum_coeff,coeff_C_mul_X_pow]
  constructor
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hc]
    refine sum_eq_zero fun i hi => if_neg ?_
    rw [mem_range] at hi
    omega
  simp [hc]
end

theorem Bare.defect (hb : Bare U) {R : (Frozen k)[X]} (hu : U≠0)
    (hr : R≠0) (h : R.natDegree<U.natDegree) :
    ∃ W : (Frozen k)[X], W≠0 ∧ W.natDegree ≤ U.natDegree+R.natDegree ∧
      ∀ x v : k, R.eval (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k v*U.eval (Aster71.Plane.Cramer.incl k x) → W.eval (Aster71.Plane.Cramer.incl k x)=0 := by
  have hA : Aster71.Plane.Cramer.incl k = algebraMap k (Frozen k) := rfl
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_ne_zero k (leadingCoeff_ne_zero.mpr hu)
  let w := castRows (k:=k) L U
  let f := castRows (k:=k) L R
  have hw : w ≠ 0 := by
    intro hz
    apply hL
    rw [← (castRows_aux (k:=k) L U).2,show castRows (k:=k) L U=w from rfl,hz,coeff_zero]
  refine ⟨w.map (Aster71.Plane.Cramer.incl k)*R - f.map (Aster71.Plane.Cramer.incl k)*U,?_,?_,?_⟩
  · exact sub_ne_zero.mpr (fun he => (hb.height hr hw he).not_gt h)
  · refine (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans ?_)
      ((natDegree_mul_le ..).trans ?_))
    · rw [natDegree_map]
      exact Nat.add_le_add_right (castRows_aux (k:=k) L U).1 _
    rw [natDegree_map,add_comm]
    exact Nat.add_le_add_left (castRows_aux (k:=k) L R).1 _
  intro x v hx
  rw [eval_sub,eval_mul,eval_mul,eval_map,eval_map,eval₂_at_apply,eval₂_at_apply,
    castRows_at,castRows_at]
  have hl : L (R.eval (Aster71.Plane.Cramer.incl k x)) = v*L (U.eval (Aster71.Plane.Cramer.incl k x)) := by
    rw [hx]
    rw [hA,←Algebra.smul_def,map_smul,smul_eq_mul]
  change Aster71.Plane.Cramer.incl k (L (U.eval (Aster71.Plane.Cramer.incl k x))) * R.eval (Aster71.Plane.Cramer.incl k x) -
    Aster71.Plane.Cramer.incl k (L (R.eval (Aster71.Plane.Cramer.incl k x))) * U.eval (Aster71.Plane.Cramer.incl k x) = 0
  rw [hl,hx,map_mul]
  ring

end
section
theorem fixed_shift (P₀ : k[X][X]) (a b : k) :
    moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (fixedPlane k P₀) =
      fixedPlane k (moved a b P₀) := by
  have hc : (taylorAlgHom (Aster71.Plane.Cramer.incl k a)).toRingHom.comp (mapRingHom (Aster71.Plane.Cramer.incl k)) =
      (mapRingHom (Aster71.Plane.Cramer.incl k)).comp (taylorAlgHom a).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro d; simp [taylor_C]
    simp [taylor_X]
  rw [fixedPlane,fixedPlane,moved_def,moved_def,map_taylor]
  have hv : mapRingHom (Aster71.Plane.Cramer.incl k) (C b)=C (Aster71.Plane.Cramer.incl k b) := by simp
  rw [hv,Polynomial.map_map,Polynomial.map_map,hc]

theorem one_at {K : Type} [Field K] {R : K[X]} {a : K}
    (hr : R≠0) (h : R.rootMultiplicity a=1) :
    R.eval a=0 ∧ (taylor a R).coeff 1≠0 := by
  have h₁ := pow_rootMultiplicity_dvd R a
  rw [h,pow_one] at h₁
  have ht : R.eval a=0 := dvd_iff_isRoot.mp h₁
  refine ⟨ht,fun hx => ?_⟩
  have hh : «X»^2 ∣ taylor a R := by
    refine X_pow_dvd_iff.mpr (fun i hi => ?_)
    interval_cases i
    · rwa [taylor_coeff_zero]
    exact hx
  rw [xd_taylor,←le_rootMultiplicity_iff hr,h] at hh
  omega

theorem one_prod {K : Type} [Field K] (f g : K[X]) :
    (f*g).coeff 1=f.coeff 0*g.coeff 1+f.coeff 1*g.coeff 0 := by
  rw [coeff_mul,show antidiagonal 1=({(0,1),(1,0)}:Finset (ℕ×ℕ)) by decide]
  simp

theorem simple_at (hF : F.map (Aster71.Plane.Cramer.incl k)*U≠0) (hu : Bare U)
    (ht : (F.map (Aster71.Plane.Cramer.incl k)*U).rootMultiplicity (Aster71.Plane.Cramer.incl k ξ)=1) :
    ∃ x:k,x≠0 ∧ (taylor (Aster71.Plane.Cramer.incl k ξ) (F.map (Aster71.Plane.Cramer.incl k)*U)).coeff 1 =
      Aster71.Plane.Cramer.incl k x*U.eval (Aster71.Plane.Cramer.incl k ξ) := by
  obtain ⟨hs,hn⟩ := one_at hF ht
  rw [eval_mul] at hs
  have hz := (mul_eq_zero.mp hs).resolve_right (hu.eval ξ)
  have ey : (taylor (Aster71.Plane.Cramer.incl k ξ) (F.map (Aster71.Plane.Cramer.incl k)*U)).coeff 1 =
      Aster71.Plane.Cramer.incl k ((taylor ξ F).coeff 1) * U.eval (Aster71.Plane.Cramer.incl k ξ) := by
    rw [taylor_mul,one_prod,taylor_coeff_zero,hz,zero_mul,zero_add,taylor_coeff_zero,
      ←map_taylor,coeff_map]
  exact ⟨_,fun h => by rw [ey,h,map_zero,zero_mul] at hn; contradiction,ey⟩

theorem pick_lead (hp : (polar k A).natDegree=d) (a b : k) :
    algebraMap (Salt k) (Frozen k) (Aster71.Plane.QuadTaylor.Euler.Simple.pick (QuadTaylor.Singular.Fine.Arrow.drift a b A) 0 d)=
      (polar k A).leadingCoeff.eval (Aster71.Plane.Cramer.incl k a) := by
  rw [←drift_pick]
  let V := polar k A
  have hh : (V.map (taylorAlgHom (Aster71.Plane.Cramer.incl k a)).toRingHom).natDegree = V.natDegree :=
    natDegree_map_eq_of_injective (f:=(taylorAlgHom (Aster71.Plane.Cramer.incl k a)).toRingHom)
      (taylor_injective _) V
  change ((moved _ _ V).coeff d).coeff 0 = V.leadingCoeff.eval _
  change V.natDegree=d at hp
  rw [←hp,moved_def,←hh,coeff_taylor_natDegree,leadingCoeff,hh,coeff_map]
  exact taylor_coeff_zero _ _

end
end
section
open Cubic.Grid.EulerFive (quadRes)
local notation "dr" => QuadTaylor.Singular.Fine.Arrow.drift
local notation "ice" => algebraMap (Salt k) (Frozen k)
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000
section
def mark5 (A B : Four k) (ξ r : k) : Prop :=
  Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r A) 0 4 ≠ 0 ∧ ∀ j:ℕ,1≤j → j≤132162 →
    quadRes (Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r A) 0 4) (Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r A) 0 5)
      (Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r A) 0 6) (Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r B) 1 4) j ≠ 0

theorem spot_at (hB : polar k B = C (F.map (Aster71.Plane.Cramer.incl k)*U)*fixedPlane k P₀)
    (hF : F.map (Aster71.Plane.Cramer.incl k)*U≠0) (hu : Bare U)
    (ht : MvPolynomial.C («X»-C ξ)^5 ∣ tube ξ r (law A B))
    (hs : bankSite (fixedPlane k P₀) (F.map (Aster71.Plane.Cramer.incl k)*U) (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) 5) :
    Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r A) 0 4 ≠ 0 ∧
    Pent.Along (Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r A) 0 4) (Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r B) 1 4) ∧
    ∃ x:k, ice (Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r A) 0 4) = Aster71.Plane.Cramer.incl k x*U.eval (Aster71.Plane.Cramer.incl k ξ) := by
  let p (j:ℕ) := ((moved ξ r P₀).coeff j).coeff 0
  obtain ⟨-,ht₁,hv⟩ := hs
  obtain ⟨x,hx,hy⟩ := simple_at hF hu ht₁
  have hp : p 3 ≠ 0 := by
    intro he
    apply hv
    have ho := (center_contact_pow ht).2.1
    rw [hB,map_mul,moved_cast] at ho
    have hh := ordinary_scalar hF ho
    rw [ht₁] at hh
    intro j hj
    by_cases h : j=3
    · rw [h,fixed_shift,fixedPlane,coeff_map,X_dvd_iff]
      change ((Polynomial.map (Aster71.Plane.Cramer.incl k) _).coeff 0)=0
      rw [coeff_map,show ((moved ξ r P₀).coeff 3).coeff 0=0 from he,map_zero]
    exact dvd_trans (dvd_pow_self _ (by omega : 5-1-1-j≠0)) (hh j)
  have hs' (j:ℕ) : ice (Aster71.Plane.QuadTaylor.Euler.Simple.pick (dr ξ r B) 1 j)=
      Aster71.Plane.Cramer.incl k (x*p j) * U.eval (Aster71.Plane.Cramer.incl k ξ) := by
    have hh := (one_at hF ht₁).1
    rw [←drift_pick,hB,map_mul,moved_cast,coeff_C_mul,one_prod,taylor_coeff_zero,hh,
      zero_mul,zero_add,hy,fixed_shift,fixedPlane,coeff_map]
    change _ * (Polynomial.map (Aster71.Plane.Cramer.incl k) ((moved ξ r P₀).coeff j)).coeff 0 = _
    rw [coeff_map,map_mul]
    unfold p
    ring
  rw [←(origin_coeffs ht).2.2 3 Dp]
  refine ⟨fun hz => ?_,⟨p 4/(p 3),?_⟩,_,hs' 3⟩
  · have hh:=hs' 3
    rw [hz,map_zero] at hh
    exact (mul_ne_zero ((map_ne_zero (Aster71.Plane.Cramer.incl k)).mpr (mul_ne_zero hx hp)) (hu.eval ξ)) hh.symm
  apply IsFractionRing.injective (Salt k) (Frozen k)
  rw [map_mul,hs',hs']
  change _ = Aster71.Plane.Cramer.incl k (p 4/p 3)*(Aster71.Plane.Cramer.incl k (x*p 3)*U.eval (Aster71.Plane.Cramer.incl k ξ))
  rw [←mul_assoc,←map_mul,show p 4/p 3*(x*p 3)=x*p 4 by field_simp]

end
section
def green (I : Finset ι) (μ : ι → ℕ) (A B : Four k) (site value : ι → k) :=
  I.filter fun i => μ i = 5 ∧ mark5 A B (site i) (value i)

theorem bad_site [CharP k 2130706433] (hB : polar k B = C (F.map (Aster71.Plane.Cramer.incl k)*U)*fixedPlane k P₀)
    (hF : F.map (Aster71.Plane.Cramer.incl k)*U≠0) (hu : Bare U)
    (ha : (polar k A).natDegree=6) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A)
    (ht : MvPolynomial.C («X»-C ξ)^5 ∣ tube ξ r (law A B))
    (hs : bankSite (fixedPlane k P₀) (F.map (Aster71.Plane.Cramer.incl k)*U) (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) 5)
    (hm : ¬mark5 A B ξ r) :
    ∃ x:k, (polar k A).leadingCoeff.eval (Aster71.Plane.Cramer.incl k ξ) = Aster71.Plane.Cramer.incl k x*U.eval (Aster71.Plane.Cramer.incl k ξ) := by
  obtain ⟨ha₀,hb,x,hx⟩ := spot_at hB hF hu ht hs
  unfold mark5 at hm
  have hr := mt (And.intro ha₀) hm
  push Not at hr
  obtain ⟨j,_,hj,hj'⟩ := hr
  have ht' := narrow_drift ξ r hn
  obtain ⟨y,hy⟩ := (Pent.res_along ha₀ hb (pick_bound ht' 0 4) (pick_bound ht' 0 5)
    (pick_bound ht' 0 6) hj hj').2
  refine ⟨y*x,?_⟩
  rw [←pick_lead ha,hy,map_mul,hx]
  change Aster71.Plane.Cramer.incl k y*(Aster71.Plane.Cramer.incl k x*_) = _
  rw [←mul_assoc,←map_mul]

theorem bank_count [CharP k 2130706433]
    (hB : polar k B = C (F.map (Aster71.Plane.Cramer.incl k)*U)*fixedPlane k P₀)
    (hF : F.map (Aster71.Plane.Cramer.incl k)*U≠0) (hu : Bare U)
    (ha : (polar k A).natDegree=6) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A)
    (hi : Set.InjOn site ↑I)
    (ht : ∀ i∈I, MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B))
    (hdeg : (polar k A).leadingCoeff.natDegree < U.natDegree) :
    (I.filter fun i => bankSite (fixedPlane k P₀) (F.map (Aster71.Plane.Cramer.incl k)*U)
      (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)).card ≤
      U.natDegree+(polar k A).leadingCoeff.natDegree + (green I μ A B site value).card := by
  have hr := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<(polar k A).natDegree))
  obtain ⟨W,hw,hd,hv⟩ := hu.defect (right_ne_zero_of_mul hF) hr hdeg
  let M := I.filter fun i => W.eval (Aster71.Plane.Cramer.incl k (site i))=0
  have ha' : M.card ≤ U.natDegree+(polar k A).leadingCoeff.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le W.roots).trans ((card_roots' W).trans hd))
    apply card_le_card_of_injOn (fun i => Aster71.Plane.Cramer.incl k (site i))
    · exact fun _ h => Multiset.mem_toFinset.mpr ((mem_roots hw).mpr (mem_filter.mp h).2)
    exact fun _ hx _ hy h => hi (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((Aster71.Plane.Cramer.incl k).injective h)
  refine le_trans (card_le_card ?_) ((card_union_le M _).trans (Nat.add_le_add_right ha' _))
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  have hy := hb.1
  by_cases hh : mark5 A B (site i) (value i)
  · exact mem_union_right _ (mem_filter.mpr ⟨hi,hy,hh⟩)
  have hs := ht i hi
  rw [hy] at hb hs
  obtain ⟨x,hx⟩ := bad_site hB hF hu ha hn hs hb hh
  exact mem_union_left _ (mem_filter.mpr ⟨hi,hv _ x hx⟩)

end
end
section
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000
theorem protected_bank [Infinite k] [CharP k 2130706433] (N : ℕ)
    (he : ((4:ℕ):Frozen k)≠0)
    (hp : (fixedPlane k P₀).natDegree=4)
    (hf : (fixedPlane k P₀).IsPrimitive) (ha : (polar k A).natDegree=6)
    (h : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B 4))
    (hd : polarDisc 4 (fixedPlane k P₀)≠0)
    (hr : resultant (fixedPlane k P₀) (polar k A) 4 6 ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative 4 (4-1) ≠ 0)
    (hx : X₀≠0) (hF : U≠0)
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I, μ i ≤ 6)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let «Z» := U
    let H := altitude N (law A B)
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 4 6 ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 4 (4-1)) q ∧
      IsCoprime «Z» q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      (((∑i∈I,ridge 8 (μ i)) + 8*(5*N) + 4*(6*N) ≤
      12*N+12*H+3*min q.natDegree (2*N)) ∨
       ((∑i∈I,bank (μ i)) + 19*(5*N) + 3*(6*N) ≤
      36*N+22*H+4*min q.natDegree (2*N)+3*(green I μ A B site value).card)) := by
  obtain ⟨F,V,rfl,hV⟩ := bare_split U hF
  obtain ⟨q,hq,hq',hi₁,hi₂,hi₃,hi₄,hy⟩ :=
    protected_axis (e:=4) N Dp hp hf ha.le h.1 hb hB hn hr hk hx hF hi hs ht
  refine ⟨q,hq,hq',hi₁,hi₂,hi₃,hi₄,?_⟩
  have hsz : (polar k A).leadingCoeff.natDegree + 6*N ≤ altitude N (law A B) := by
    have h0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<(polar k A).natDegree))
    have hn : (polar k A).coeff 6≠0 := by rwa [←ha,coeff_natDegree]
    have hl : (velocity k (law A B)).coeff 0= -A := by simp [law]
    have hx := polar_height (law A B) N 0 6
    rw [hl,map_neg,coeff_neg,natDegree_neg,Nat.add_zero] at hx
    rw [leadingCoeff,ha]
    exact hx (neg_ne_zero.mpr hn)
  by_cases hv : V.natDegree ≤ (polar k A).leadingCoeff.natDegree
  · left
    have hd' := axis_disc (e:=3) (c:=8) N Dp he hp hf hB hd hF hi
      (fun i _ => hV.eval (site i)) hμ ht
    dsimp only at hd'
    omega
  right
  have hcount := bank_count hB hF hV ha h hi ht (by omega)
  obtain ⟨z,hz,hw⟩ := axis_weight (e:=3) A N hF hp hB
  have hs' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((Aster71.Plane.Cramer.incl k).injective h)
  have hb' := bank_total (μ:=μ) (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) hF hp hf he hw hd hs'
    (fun i h => by
      obtain ⟨_,hb,hh⟩ := center_contact_pow (ht i h)
      rw [hB] at hb hh
      exact ⟨hμ i h,hb,vertical_contact hh⟩)
  have hv := scalar_places hF hi (fun i _ => hV.eval (site i))
  rw [natDegree_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF),natDegree_map] at hz
  omega

end
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def Current (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (I : Finset κ)
    (site value : κ→k) (D B L n s R gain cost : ℕ) :=
  ∃ Δ ⊆ Γ, Δ.card≤cost ∧ ∃ E : Space Γ k, Module.Finite k E ∧
    gain ≤ finrank k E ∧
    (∀ f∈E, ∀ z : ↥Γ, (f z).natDegree ≤ R ∧
      ∀ i∈I,(g z.val).eval (site i)=value i → (px-pc (site i))^n ∣ f z) ∧
    ∀ hΔ : Δ⊆Γ, ∀ f∈E, ∀ G : Poly k, limited D B L G →
      (∀ z : ↥Δ, mesh I site s*f ⟨z.val,hΔ z.property⟩=see g S T G z.val) →
      f=0 ∧ ∀ z∈Γ,see g S T G z=0

theorem slim_sub {P Q : Poly k} (hP : limited D B L P) (hQ : limited D B L Q) :
    limited D B L (P-Q) := by
  intro u hu
  exact (Finset.mem_union.mp (support_sub _ _ _ hu)).elim (hP u) (hQ u)
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track dx chain coeff_dx)
variable {P Q : Four k}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def tangent (G : Poly k) := dx G + «X» 1 * pderiv 0 G
def edge (P Q : Four k) := tangent (embed k P) - «X» 1 * tangent (embed k Q)
def climb (P Q : Four k) (j : ℕ) (G : Poly k) :=
  embed k Q * tangent G + edge P Q * pderiv 1 G - (j : Poly k) * tangent (embed k Q) * G
def slope (P Q : Four k) : ℕ → Poly k
  | 0 => «X» 1
  | j+1 => climb P Q j (slope P Q j)

theorem along (y : Polynomial k) (s t : k) (G : Poly k) :
    (track y s t G).derivative = track y s t (tangent G) +
      y.derivative.derivative * track y s t (pderiv 1 G) := by
  rw [chain]
  simp only [tangent,map_add,map_mul,track,eval_X]
  rfl

theorem plain (y : Polynomial k) (s t : k) (P : Four k) :
    track y s t (embed k P) = applyTo y s t P := eval_embed ..
theorem straight (y : Polynomial k) (s t : k) (P : Four k) :
    track y s t (tangent (embed k P)) = (applyTo y s t P).derivative := by
  have hv : degreeOf 1 (embed k P)=0 := Nat.eq_zero_of_le_zero (degree_embed P 1)
  have hp : pderiv 1 (embed k P) = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm hv)
  rw [←plain,along,hp,map_zero,mul_zero,add_zero]

theorem edge_eq {y : Polynomial k} {s t : k}
    (he : applyTo y s t P=applyTo y s t Q*y.derivative) :
    track y s t (edge P Q) = applyTo y s t Q*y.derivative.derivative := by
  have hv : track y s t («X» 1)=y.derivative := by simp [track]
  rw [edge,map_sub,map_mul,hv,straight,straight,he,Polynomial.derivative_mul]
  ring

theorem chain_scale (b f : Polynomial k) (j : ℕ) :
    b*(b^j*f).derivative-j*b.derivative*(b^j*f) = b^(j+1)*f.derivative := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Polynomial.derivative_mul,Polynomial.derivative_pow,Nat.succ_sub_one,map_natCast,pow_succ,pow_succ]
    ring

theorem slope_eq {y : Polynomial k} {s t : k} (j : ℕ)
    (he : applyTo y s t P=applyTo y s t Q*y.derivative) :
    track y s t (slope P Q j) = applyTo y s t Q^j * (Polynomial.derivative^[j] y.derivative) := by
  induction j with
  | zero => simp [slope,track]
  | succ j ih =>
    have hh := along y s t (slope P Q j)
    rw [ih] at hh
    rw [slope,climb,map_sub,map_add,map_mul,map_mul,map_mul,map_mul,map_natCast,plain,
      edge_eq he,straight,ih,Function.iterate_succ_apply',←chain_scale,hh]
    ring

end
section
variable {G H : Poly k} {a b c u v w : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem extend (h : limited a b c G) (f : a≤u) (g : b≤v) (t : c≤w) :
    limited u v w G := by intro m hm; have := h m hm;omega
theorem plus (h : limited a b c G) (l : limited a b c H) : limited a b c (G+H) :=
  fun m hm => (Finset.mem_union.mp (support_add hm)).elim (h m) (l m)

theorem times (h : limited a b c G) (l : limited u v w H) : limited (a+u) (b+v) (c+w) (G*H) := by
  intro m hm
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  have := h x hx
  have := l y hy
  simp only [Finsupp.add_apply]
  omega

theorem scalar (x : Polynomial k) : limited 0 0 0 (C x : Poly k) := by
  intro u hu
  have h₀ : u=0 := by
    by_contra hf
    apply mem_support_iff.mp hu
    simp [coeff_C,Ne.symm hf]
  subst u
  simp

theorem times_pow (h : limited a b c G) (j : ℕ) : limited (j*a) (j*b) (j*c) (G^j) := by
  induction j with
  | zero => simpa using scalar (1 : Polynomial k)
  | succ j ih => simpa only [pow_succ,Nat.succ_mul] using times ih h

theorem speed : limited 2 1 0 («X» 1 : Poly k) := by
  intro u hu
  have : u=Finsupp.single 1 1 := by simpa [support_X] using hu
  subst u
  simp [Finsupp.single_apply]

theorem embed_height (h : degreeOf 1 P≤a) (ht : degreeOf 2 P≤b) (hs : degreeOf 3 P≤b) :
    limited a 0 b (embed k P) := by
  intro u hu
  have h' (i : Fin 4) := (monomial_le_degreeOf i hu).trans (degree_embed P i)
  have ha : u 0≤a := (h' 0).trans h
  have hb : u 1≤0 := h' 1
  exact ⟨by omega,hb,(h' 2).trans ht,(h' 3).trans hs⟩

theorem partial_mem {i : Fin 4} {u : Fin 4 →₀ ℕ}
    (hu : u ∈ (pderiv i G).support) :
    u + Finsupp.single i 1 ∈ G.support := by
  by_contra h
  exact mem_support_iff.mp hu (by rw [coeff_pderiv,notMem_support_iff.mp h];simp)

theorem glide (h : limited a b c G) : limited (a+1) (b+1) c (tangent G) := by
  apply plus
  · intro u hu
    have hv : u ∈ G.support := by
      by_contra he
      exact mem_support_iff.mp hu (by rw [coeff_dx,notMem_support_iff.mp he,map_zero])
    have := h u hv
    omega
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  have hp := h _ (partial_mem hy)
  have hq := speed _ hx
  simp [Finsupp.single_apply] at hp
  simp only [Finsupp.add_apply]
  omega

theorem d_speed (h : limited (a+2) (b+1) c G) : limited a b c (pderiv 1 G) := by
  intro u hu
  have hv := h _ (partial_mem hu)
  simp [Finsupp.single_apply] at hv
  omega

end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
structure Shape (P Q : Four k) (a : ℕ) : Prop where
  m : Aster71.Plane.QuadTaylor.Euler.Simple.narrow P
  n : Aster71.Plane.QuadTaylor.Euler.Simple.narrow Q
  y : degreeOf 1 P≤a+2
  y' : degreeOf 1 Q≤a

variable {a : ℕ}
theorem Shape.left (h : Shape P Q a) : limited (a+2) 0 1 (embed k P) :=
  embed_height h.y h.m.1 h.m.2
theorem Shape.right (h : Shape P Q a) : limited a 0 1 (embed k Q) :=
  embed_height h.y' h.n.1 h.n.2

theorem Shape.edge_height (h : Shape P Q a) : limited (a+3) 2 1 (edge P Q) := by
  apply slim_sub
  · exact extend (glide h.left) le_rfl Dp le_rfl
  exact extend (times speed (glide h.right)) (by omega) Dp le_rfl

theorem Shape.slope_height (h : Shape P Q a) (j : ℕ) :
    limited (j*(a+1)+2) (j+1) j (slope P Q j) := by
  induction j with
  | zero => simpa [slope] using (speed (k:=k))
  | succ j ih =>
    rw [slope,climb,Nat.succ_mul]
    apply slim_sub
    · apply plus
      · exact extend (times h.right (glide ih)) (by omega) (by omega) (by omega)
      exact extend (times h.edge_height (d_speed ih)) (by omega) (by omega) (by omega)
    have hj : limited 0 0 0 (j : Poly k) := by simpa using scalar (j : Polynomial k)
    exact extend (times (times hj (glide h.right)) ih) (by omega) (by omega) (by omega)

end
section
variable {a j m u v w : ℕ} {Δ : Finset ι} {E : Space Γ k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def valAt (g : ι → Polynomial k) (S T : ι→k) (Q : Four k) (z : ι) :=
  applyTo (g z) (S z) (T z) Q

structure Chart (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (P Q : Four k) (a : ℕ) : Prop extends Shape P Q a where
  eq : ∀ z∈Γ,applyTo (g z) (S z) (T z) P=valAt g S T Q z*(g z).derivative
  ne : ∀ z∈Γ,valAt g S T Q z≠0

end
end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
private theorem ranks {U V W E «Y» «Z» : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup E] [AddCommGroup «Y»] [AddCommGroup «Z»]
    [Module k U] [Module k V] [Module k W] [Module k E] [Module k «Y»] [Module k «Z»]
    [Module.Finite k U] [Module.Finite k V] [Module.Finite k W] [Module.Finite k E]
    [Module.Finite k «Y»] [Module.Finite k «Z»]
    (J : (U × V) →ₗ[k] W) (T : (LinearMap.ker J × E) →ₗ[k] «Z»)
    (π : LinearMap.ker T →ₗ[k] «Y») (hi : Function.Injective π) :
    finrank k U + finrank k V + finrank k E ≤ finrank k W + finrank k «Z» + finrank k «Y» := by
  rw [← Module.finrank_prod,← J.finrank_range_add_finrank_ker,add_assoc,
    ← Module.finrank_prod,← T.finrank_range_add_finrank_ker,← add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Submodule.finrank_le _) (Submodule.finrank_le _))
    (LinearMap.finrank_le_finrank_of_injective hi)

theorem joint {U V W E «Y» : Space Γ k} [Module.Finite k U] [Module.Finite k V]
    [Module.Finite k W] [Module.Finite k E] [Module.Finite k «Y»]
    {Δ : Finset ι} (hΔ : Δ⊆Γ) (a b : ι → Polynomial k)
    (ha : ∀ u∈U,(fun z : ↥Γ => a z.val * u z)∈W)
    (hb : ∀ v∈V,(fun z : ↥Γ => b z.val * v z)∈W)
    (hn : ∀ z∈Γ,b z ≠ 0)
    (hd : ∀ u∈U,∀ f∈E,(∀ z : ↥Δ,u ⟨z.val,hΔ z.property⟩ =
      b z.val*f ⟨z.val,hΔ z.property⟩) → ∀ z : ↥Γ,u z=b z.val*f z)
    (hp : ∀ u∈U,∀ v∈V,(∀ z : ↥Γ,a z.val*u z=b z.val*v z) →
       ∀ f∈E, ∀ z : ↥Γ, u z-b z.val*f z≠0 →
         n≤(u z-b z.val*f z).natDegree ∧ (u z-b z.val*f z).natDegree≤R)
    (heal : ∀ u∈U,∀ v∈V,∀ f∈E,(∀ z : ↥Γ,u z=b z.val*f z) →
       (∀ z : ↥Γ,v z=a z.val*f z) → f∈«Y») :
    finrank k U + finrank k V + finrank k E ≤
      finrank k W + Δ.card*(R+1-n) + finrank k «Y» := by
  let J : (U × V) →ₗ[k] W :=
    { toFun := fun t => ⟨_, W.sub_mem (ha _ t.1.property) (hb _ t.2.property)⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        funext z
        change a z.val * (s.1.val z + t.1.val z) - b z.val * (s.2.val z + t.2.val z) =
          (a z.val*s.1.val z-b z.val*s.2.val z)+(a z.val*t.1.val z-b z.val*t.2.val z)
        ring
      map_smul' := by
        intro c t
        apply Subtype.ext
        funext z
        change a z.val * (c • t.1.val z) - b z.val * (c • t.2.val z) =
          c • (a z.val*t.1.val z-b z.val*t.2.val z)
        rw [smul_sub,mul_smul_comm,mul_smul_comm] }
  let T : (LinearMap.ker J × E) →ₗ[k] ((↥Δ × Fin (R+1-n)) → k) :=
    { toFun := fun f i => (f.1.val.1.val ⟨i.1.val,hΔ i.1.property⟩ -
          b i.1.val * f.2.val ⟨i.1.val,hΔ i.1.property⟩).coeff (n+i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add,Polynomial.coeff_sub,mul_add]
        abel
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_sub,Polynomial.coeff_smul,mul_smul_comm,mul_sub] }
  have rel (f : LinearMap.ker T) :
      (∀ z : ↥Γ,f.val.1.val.1.val z=b z.val*f.val.2.val z) ∧
      (∀ z : ↥Γ,f.val.1.val.2.val z=a z.val*f.val.2.val z) := by
    have he (z : ↥Γ) : a z.val*f.val.1.val.1.val z=b z.val*f.val.1.val.2.val z :=
      sub_eq_zero.mp (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp f.val.1.property)) z)
    have hu (z : ↥Γ) : f.val.1.val.1.val z=b z.val*f.val.2.val z := by
      refine hd _ f.val.1.val.1.property _ f.val.2.property ?_ z
      intro y
      let z' : ↥Γ := ⟨y.val,hΔ y.property⟩
      apply sub_eq_zero.mp
      let P := f.val.1.val.1.val z' - b z'.val * f.val.2.val z'
      change P = 0
      by_contra hn₀
      obtain ⟨hl,hr⟩ := hp _ f.val.1.val.1.property _ f.val.1.val.2.property he
        _ f.val.2.property z' hn₀
      let i : Fin (R+1-n) := ⟨P.natDegree-n,by unfold P; omega⟩
      have h := congrFun (LinearMap.mem_ker.mp f.property) (y,i)
      change P.coeff (n+(P.natDegree-n)) = 0 at h
      rw [Nat.add_sub_of_le (show n≤P.natDegree from hl)] at h
      exact Polynomial.leadingCoeff_ne_zero.mpr hn₀ h
    refine ⟨hu,fun z => ?_⟩
    apply mul_left_cancel₀ (hn z.val z.property)
    rw [← he,hu,mul_left_comm]
  let π : LinearMap.ker T →ₗ[k] «Y» :=
    { toFun := fun f => ⟨_,heal _ f.val.1.val.1.property _ f.val.1.val.2.property
        _ f.val.2.property (rel f).1 (rel f).2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective π := by
    intro f g h
    have he : f.val.2.val = g.val.2.val := congrArg (fun t : «Y» => t.val) h
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext he)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · funext z
      rw [(rel f).1,he,(rel g).1]
    · funext z
      rw [(rel f).2,he,(rel g).2]
  have hh := ranks J T π hi
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] using hh

end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem band (h : Data Γ g S T I site value F δ e N μ)
    {G : Poly k} (hr : N*D≤R)
    (hG : Fits I site value N (R+s*I.card) D B L (fun _ => n+s) G)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (a : Polynomial k) (ha : ∀ i∈I,a.eval (site i)=value i)
    (z : ↥Γ) {u f : Polynomial k}
    (hu : u=see g S T G z.val) (hf : f.natDegree≤R)
    (he : mesh I site s ∣ (g z.val-a)^p*u)
    (ht : ∀ i ∈ I,(g z.val).eval (site i)=value i → (px-pc (site i))^n ∣ f)
    (hn : u-mesh I site s*f≠0) :
    s*I.card+n*A≤(u-mesh I site s*f).natDegree ∧ (u-mesh I site s*f).natDegree≤R+s*I.card := by
  constructor
  · let m := fun i => s + (if (g z.val).eval (site i)=value i then n else 0)
    have hsum : s*I.card+n*A ≤ ∑ i∈I, m i := by
      unfold m
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        smul_eq_mul,smul_eq_mul,mul_comm s,mul_comm n]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right n (hit _ z.property)) _
    refine hsum.trans (product_bound h.inj hn ?_)
    intro i hi
    unfold m
    split
    · rename_i hi'
      rw [pow_add]
      apply dvd_sub
      · rw [← pow_add,add_comm,hu]
        exact tube_eval (S z.val) (T z.val) hi' (hG.2.2 i hi)
      · exact mul_dvd_mul (mesh_div (site:=site) hi s) (ht i hi hi')
    · rename_i hi'
      rw [add_zero]
      refine dvd_sub ?_ (dvd_mul_of_dvd_left (mesh_div (site:=site) hi s) _)
      refine (Polynomial.prime_X_sub_C (site i)).pow_dvd_of_dvd_mul_left s ?_
        ((mesh_div (site:=site) hi s).trans he)
      intro hd
      have hh := (Polynomial.prime_X_sub_C (site i)).dvd_of_dvd_pow hd
      rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,ha i hi,
        sub_eq_zero] at hh
      exact hi' hh
  rw [hu]
  refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · exact hG.read_le (by omega) _ _ _ (h.height _ z.property)
  · apply Polynomial.natDegree_mul_le.trans
    rw [mesh_degree,add_comm]
    exact Nat.add_le_add_right hf _


end
section
variable {gain cost t : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem link (h : Data Γ g S T I site value F δ e N μ) (w : Room δ e D B L)
    (hc : Cuts Γ g S T F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    {U V W : Space Γ k}
    [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    (hr : N*D+altitude N F+I.card*n≤R)
    (hv₀ : N*(D+p)≤r) {a : Polynomial k} (ha : ∀ i∈I,a.eval (site i)=value i)
    (hq : R+s*I.card+altitude N (pivot a^p)≤t)
    (hq' : r+s*I.card≤t)
    (hu : Represents g S T I site value N (R+s*I.card) D B L (fun _ => n+s) U)
    (hv : Represents g S T I site value N r (D+p) B L (fun _ => n+p) V)
    (hw : Represents g S T I site value N t (D+p) B L (fun _ => n+s+p) W)
    (hc' : Current Γ g S T I site value D B L n s R gain cost) :
    finrank k U + finrank k V + gain ≤ finrank k W + cost*(R+s*I.card+1-(s*I.card+n*A)) := by
  obtain ⟨Δ,hΔ,hd,E,hE,hgain,hsize,hclear⟩ := hc'
  letI : Module.Finite k E := hE
  have h₃ := Nat.mul_le_mul_right (R+s*I.card+1-(s*I.card+n*A)) hd
  suffices h₄ : finrank k U + finrank k V + finrank k E ≤ finrank k W +
      Δ.card*(R+s*I.card+1-(s*I.card+n*A)) + finrank k (⊥ : Space Γ k) by
    simp at h₄
    omega
  refine joint hΔ (fun z => (g z-a)^p) (fun _ => mesh I site s) ?_ ?_
    (fun _ _ => mesh_ne I site s) ?_ ?_ ?_
  · intro u hU
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    refine (hw _).mpr ⟨G*pivot a^p,hG.raise p ha hq,?_⟩
    intro z
    rw [hu]
    simp [see,pivot,mul_comm]
  · intro v hV
    obtain ⟨G,hG,hv⟩ := (hv _).mp hV
    have ht := hG.shift s hq' hv₀
    simp only [add_right_comm _ p s] at ht
    refine (hw _).mpr ⟨C (mesh I site s)*G,ht,?_⟩
    intro z
    rw [hv]
    simp [see]
  · intro u hU f hF he z
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    have ht := hclear hΔ f hF G hG.1 (fun y => (he y).symm.trans (hu _))
    rw [hu,ht.2 _ z.property,ht.1,Pi.zero_apply,mul_zero]
  · intro u hU v hV he f hF z hn
    obtain ⟨G,hG,hu⟩ := (hu _).mp hU
    exact River.band h (by omega) hG hit a ha z (hu z) (hsize f hF z).1
      ⟨v z,he z⟩ (hsize f hF z).2 hn
  intro u hU v hV f hF he₃ _
  obtain ⟨G,hG,hu⟩ := (hu _).mp hU
  have hG' (z : ↥Γ) := (he₃ z).symm.trans (hu z)
  exact (Submodule.mem_bot k).mpr (hclear hΔ f hF G hG.1 (fun z => hG' _)).1
end
end
end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

private theorem river_numbers {loss x y z g f R r m b p₀ a c d e t i j h u s gain : ℕ}
    (hr : m+b≤R)
    (hx : x+a+i=g*(R+1)+c+d+j)
    (hy : y+t+e=f*(r+1)+u+h)
    (hz : z+t+s=f*(r+m+1)+u+p₀)
    (ht : x+y+gain ≤ z+g*(R+1-(m+b))+loss) :
    c+d+(m+b)*g+s+(j+h)+gain ≤ a+i+m*f+e+p₀+loss := by
  have h₀ := congrArg (fun k => g*k) (show R+1-(m+b)+(m+b)=R+1 by omega)
  have h₁ : f*(r+m+1)=f*(r+1)+m*f := by ring
  rw [mul_add,mul_comm g (m+b)] at h₀
  omega

theorem Data.river (h : Data Γ g S T I site value F δ e N μ)
    (w : Room δ e D B L) (hc : Cuts Γ g S T F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (n k₀ : ℕ) {gain cost loss : ℕ}
    (ha : A≤I.card)
    (extra : River.Current Γ g S T I site value D B L n k₀
      (N*D+altitude N F+I.card*n) gain cost)
    (hloss : (cost-gap δ e D B L)*(N*D+altitude N F+I.card*n+1-n*A)≤loss) :
    altitude N F*cells (D-δ) (B-e) (L-1) + N*degrees (D-δ) (B-e) (L-1) +
    (k₀*I.card+n*A)*gap δ e D B L +
    I.card*toll (D+p) B L (n+k₀+p) +
    (∑ i∈I,(toll (D-δ) (B-e) (L-1) (n+k₀-μ i) +
      toll (D+p-δ) (B-e) (L-1) (n+p-μ i))) +
    gain ≤
    N*degrees D B L + I.card*toll D B L (n+k₀) +
    k₀*I.card*gap δ e (D+p) B L +
    I.card*toll (D+p) B L (n+p) +
    (∑ i∈I,toll (D+p-δ) (B-e) (L-1) (n+k₀+p-μ i)) + loss := by
  let f := Lagrange.interpolate I site value
  have hf : ∀ i∈I, f.eval (site i)=value i := fun i hi =>
    Lagrange.eval_interpolate_at_node value h.inj hi
  let R := N*D+altitude N F+I.card*n
  let r := R+k₀*I.card+altitude N (pivot f^p)+N*(D+p)+altitude N F+I.card*(n+p)
  have hD := Nat.mul_le_mul_left N (Nat.le_add_right D p)
  have hr : N*D+altitude N F+I.card*(n+k₀) ≤ R+k₀*I.card := by
    rw [Nat.mul_add I.card n k₀,mul_comm I.card k₀]
    unfold R
    omega
  have ht : N*(D+p)+altitude N F+I.card*(n+p) ≤ r := by unfold r;omega
  have hu : N*(D+p)+altitude N F+I.card*(n+k₀+p) ≤ r+k₀*I.card := by
    rw [add_right_comm n k₀,Nat.mul_add I.card (n+p),mul_comm k₀]
    omega
  have hR : N*D+altitude N F+I.card*n≤R := by unfold R;omega
  obtain ⟨U,hU,u,du⟩ := h.compute w hc.down (fun _ => n+k₀) _ _ (fun _ _ => le_rfl) hr
  obtain ⟨V,hV,v,dv⟩ := h.compute (w.up p) hc (fun _ => n+p) _ _ (fun _ _ => le_rfl) ht
  obtain ⟨W,hW,z,dw⟩ := h.compute (w.up p) hc (fun _ => n+k₀+p) _ _ (fun _ _ => le_rfl) hu
  letI : Module.Finite k U := hU
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  have gg := River.link h w hc hit hR (by omega : N*(D+p)≤r) hf
    (by unfold r;omega : R+k₀*I.card+altitude N (pivot f^p)≤r+k₀*I.card) le_rfl
    u v z extra
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,smul_eq_mul] at du dv dw
  rw [add_assoc (gap _ _ _ _ _ * _) _ (N * degrees _ _ _)] at dv dw
  have hNA : n*A≤I.card*n := by rw [mul_comm I.card]; exact Nat.mul_le_mul_left n ha
  have sk : R+k₀*I.card+1-(k₀*I.card+n*A)=R+1-n*A := by omega
  have hp := Nat.mul_le_mul_right (R+1-n*A)
    (show cost≤gap δ e D B L+(cost-gap δ e D B L) by omega)
  rw [add_mul] at hp
  change (cost-gap δ e D B L)*(R+1-n*A)≤loss at hloss
  apply river_numbers (loss:=loss) (by unfold R;omega : k₀*I.card+n*A≤R+k₀*I.card) du dv dw
  rw [sk] at gg ⊢
  omega

end Sieve
end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track dx chain coeff_dx)
variable {P Q : Four k}
variable {a j m u v w : ℕ} {Δ : Finset ι} {E : Space Γ k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def legal (g : ι→Polynomial k) (S T : ι→k) (Q : Four k) (a D B L R j : ℕ)
    (I : Finset κ) (site : κ→k) (n s : ℕ) (E : Space Γ k) : Prop :=
  (∀ f∈E, (∀ z:↥Γ,(f z).natDegree≤R ∧ mesh I site n ∣ f z) ∧
    ∃ G : Poly k, limited (D+j*a) (B-j) (L+j) G ∧
      ∀ z:↥Γ, valAt g S T Q z.val^j*(mesh I site s*f z)=see g S T G z.val) ∧
  ∀ f∈E, ∀ G : Poly k, limited D B L G →
    (∀ z:↥Γ, mesh I site s*f z=see g S T G z.val) → f=0

theorem base_frame : legal g S T Q a D B L R 0 I site n s (Γ:=Γ) ⊥ := by
  constructor
  · intro f hf
    rw [Submodule.mem_bot] at hf
    subst f
    refine ⟨?_,0,?_,?_⟩ <;> simp [limited,see]
  exact fun f hf _ _ _ => (Submodule.mem_bot k).mp hf

def free (P Q : Four k) (X₀ : Polynomial k) (j : ℕ) (H : Poly k) : Prop :=
  ∀ F : Poly k, law P Q ∣ C X₀ * H * slope P Q j - embed k Q * F → H=0

def extra (g : ι → Polynomial k) (X₀ : Polynomial k) (j : ℕ) (S T : ι→k) :
    Poly k →ₗ[k] (↥Γ → Polynomial k) where
  toFun H z := X₀ * see g S T H z.val * (Polynomial.derivative^[j] (g z.val).derivative)
  map_add' := by intros;funext z;simp [see,mul_add,add_mul]
  map_smul' := by
    intro c H;funext z
    simp only [see,RingHom.id_apply,Pi.smul_apply]
    rw [show c • H=C (pc c)*H from ?_]
    · rw [map_mul,eval_C,Polynomial.smul_eq_C_mul]
      ring
    rw [←smul_eq_C_mul]
    apply MvPolynomial.ext
    intro u
    rw [coeff_smul,coeff_smul,Polynomial.smul_eq_C_mul,smul_eq_mul]

end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track dx chain coeff_dx)
variable {P Q : Four k}
variable {a j m u v w : ℕ} {Δ : Finset ι} {E : Space Γ k}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
theorem split_speed {G : Poly k} (h : limited D (B+1) L G) :
    ∃ H K : Poly k, limited D 0 L H ∧ limited (D-2) B L K ∧ G=H+K*«X» 1 := by
  rw [G.as_sum]
  apply Finset.sum_induction _ (fun W : Poly k =>
    ∃ H K : Poly k, limited D 0 L H ∧ limited (D-2) B L K ∧ W=H+K*«X» 1)
  · rintro _ _ ⟨h,k,hh,hk,rfl⟩ ⟨p,q,hp,hq,rfl⟩
    exact ⟨h+p,k+q,plus hh hp,plus hk hq,by ring⟩
  · exact ⟨0,0,by simp [limited]⟩
  intro u hu
  have ha := h u hu
  by_cases he : u 1=0
  · refine ⟨_,0,?_,by simp [limited],(show monomial u (G.coeff u) =
      monomial u (G.coeff u) + 0*«X» 1 by simp)⟩
    intro v hv
    obtain rfl:=mem_singleton.mp (support_monomial_subset hv)
    exact ⟨ha.1,he.le,ha.2.2⟩
  let t := Finsupp.single (1:Fin 4) (1:ℕ)
  have ht : t≤u := by
    intro i
    by_cases hi : i=1
    · subst i;simp [t];omega
    simp [t,Finsupp.single_eq_of_ne hi]
  refine ⟨0,monomial (u-t) (G.coeff u),by simp [limited],?_,?_⟩
  · intro v hv
    obtain rfl:=mem_singleton.mp (support_monomial_subset hv)
    simp [t,Finsupp.single_apply]
    omega
  rw [zero_add,←pow_one («X» 1),X_pow_eq_monomial,monomial_mul_monomial,
    tsub_add_cancel_of_le ht,mul_one]

theorem Chart.trade (hc : Chart Γ g S T P Q a) (hd : 2≤D) {G : Poly k}
    (h : limited D (B+1) L G) : ∃ H : Poly k, limited (D+a) B (L+1) H ∧
        ∀ z∈Γ,valAt g S T Q z*see g S T G z=see g S T H z := by
  obtain ⟨U,V,hu,hv,rfl⟩ := split_speed h
  refine ⟨U*embed k Q + V*embed k P,plus (extend (times hu hc.right) le_rfl
    (by omega) le_rfl) (extend (times hv hc.left) (by omega) (by omega) le_rfl),?_⟩
  intro z hz
  have he:=hc.eq _ hz
  simp only [see,map_add,map_mul,eval_X,eval_embed,he]
  change valAt g S T Q z * (_ + _ * (g z).derivative) =
    _ * valAt g S T Q z + _
  ring

end
section
theorem Chart.move (hc : Chart Γ g S T P Q a) (hd : 2≤D)
    (hj : j≤B) {G : Poly k} (h : limited D B L G) :
    ∃ H : Poly k, limited (D+j*a) (B-j) (L+j) H ∧
        ∀ z∈Γ,valAt g S T Q z^j*see g S T G z=see g S T H z := by
  induction j with
  | zero => exact ⟨G,by simpa using h,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,he⟩ := ih (by omega)
    have ht : limited (D+j*a) (B-(j+1)+1) (L+j) U := by
      rwa [show B-(j+1)+1=B-j by omega]
    obtain ⟨V,hv,hx⟩ := hc.trade (by omega) ht
    refine ⟨V,extend hv (by rw [Nat.succ_mul];omega) le_rfl (by omega),?_⟩
    intro z hz
    rw [←hx _ hz,←he _ hz,pow_succ']
    ring

theorem Chart.current (hc : Chart Γ g S T P Q a)
    (h : Data Γ g S T I site value (law P Q) δ 1 N μ)
    (w : Room δ 1 (D+j*a) (B-j) (L+j)) (hd : 2≤D)
    (hh : legal g S T Q a D B L R j I site n s E) (hf : Module.Finite k E)
    (hw : m≤finrank k E) :
    Current Γ g S T I site value D B L n s R m (gap δ 1 (D+j*a) (B-j) (L+j)) := by
  obtain ⟨Δ,hΔ,hk,_,hs⟩ := h.picked w
  refine ⟨Δ,hΔ,hk,E,hf,hw,?_,?_⟩
  · intro f hf z
    have hx := (hh.1 _ hf).1 z
    exact ⟨hx.1,fun i hi _ => (mesh_div hi n).trans hx.2⟩
  intro h₀ f he G hG heq
  have := w.b
  obtain ⟨U,hu,ev⟩ := hc.move hd (by omega : j≤B) hG
  obtain ⟨V,hv,ev'⟩ := (hh.1 f he).2
  have es (z) : see g S T (V-U) z=see g S T V z-see g S T U z := map_sub _ _ _
  specialize hs _ (slim_sub hv hu) (by
    intro z hz
    rw [es,←ev _ (h₀ hz),←ev' ⟨z,h₀ hz⟩,heq ⟨z,hz⟩,sub_self])
  have ha (z:↥Γ) : mesh I site s*f z=see g S T G z.val := by
    apply mul_left_cancel₀ (pow_ne_zero j (hc.ne _ z.property))
    rw [ev _ z.property,ev']
    exact sub_eq_zero.mp ((es z.val).symm.trans (hs _ z.property))
  have hf' := hh.2 f he G hG ha
  refine ⟨hf',fun z hz => ?_⟩
  have eh : mesh I site s*f ⟨z,hz⟩ = see g S T G z := ha ⟨z,hz⟩
  rw [←eh,hf',Pi.zero_apply,mul_zero]

end
section
structure Step (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (P Q : Four k)
    (a D B L R j : ℕ) (I : Finset κ) (site : κ→k) (n s : ℕ) (H : Poly k) : Prop where
  order : 2*j+1≤B
  size : limited (D-(j+2)) (B-(2*j+1)) L H
  bound : ∀ z:↥Γ, n*I.card+(see g S T H z.val).natDegree+(g z.val).natDegree≤R
  sep : free P Q (mesh I site s * mesh I site n) j H
variable {H : Poly k}

def piece (P Q : Four k) (X₀ : Polynomial k) (j : ℕ) (H : Poly k) :=
  C X₀ * H * slope P Q j

theorem Step.piece_fit (hc : Chart Γ g S T P Q a) (hd : 2*B≤D)
    (h : Step Γ g S T P Q a D B L R j I site n s H) :
    limited (D+j*a) (B-j) (L+j) (piece P Q (mesh I site s * mesh I site n) j H) := by
  have := h.order
  have hd2 : 2≤D := by omega
  exact extend (times (times (scalar _) h.size) (hc.slope_height _)) (by rw [Nat.mul_add, Nat.mul_one];omega)
    (by omega) (by omega)

theorem eval_extra (hc : Chart Γ g S T P Q a) (H : Poly k) (j : ℕ) (z : ↥Γ) :
    valAt g S T Q z.val^j*(mesh I site s*extra (Γ:=Γ) g (mesh I site n) j S T H z) =
      see g S T (piece P Q (mesh I site s * mesh I site n) j H) z.val := by
  have ht : see g S T (slope P Q j) z.val =
      valAt g S T Q z.val^j*(Polynomial.derivative^[j] (g z.val).derivative) :=
    slope_eq j (hc.eq z.val z.property)
  change _ * (_ * (mesh I site n*see g S T H z.val*(_)))=_
  unfold piece see
  unfold see at ht
  rw [map_mul,map_mul,eval_C,ht]
  ring

private theorem derivative_le (j : ℕ) (y : Polynomial k) :
    (Polynomial.derivative^[j] y.derivative).natDegree ≤ y.natDegree := by
  induction j with
  | zero => exact (Polynomial.natDegree_derivative_le y).trans (Nat.sub_le ..)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans ih)

theorem Step.small (h : Step Γ g S T P Q a D B L R j I site n s H) (z:↥Γ) :
    let f := extra (Γ:=Γ) g (mesh I site n) j S T H z
    f.natDegree≤R ∧ mesh I site n ∣ f := by
  change (mesh I site n*see g S T H z.val*(Polynomial.derivative^[j] (g z.val).derivative)).natDegree≤R ∧
    mesh I site n ∣ mesh I site n*see g S T H z.val*(Polynomial.derivative^[j] (g z.val).derivative)
  refine ⟨?_,dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩
  apply (Polynomial.natDegree_mul_le ..).trans
  apply (Nat.add_le_add (Polynomial.natDegree_mul_le ..) (derivative_le ..)).trans
  rw [mesh_degree]
  exact h.bound z

end
end
section
variable {H G : Poly k} {f : ↥Γ→Polynomial k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem detach (hc : Chart Γ g S T P Q a) (hd : 2*B≤D)
    (ht : Cuts Γ g S T (law P Q) (D+(j+1)*a) B (L+(j+1)))
    (h : legal g S T Q a D B L R j I site n s E)
    (hh : Step Γ g S T P Q a D B L R (j+1) I site n s H)
    (hf : f∈E) (hG : limited D B L G)
    (he : ∀ z:↥Γ,mesh I site s*(f+extra (Γ:=Γ) g (mesh I site n) (j+1) S T H) z =
                    see g S T G z.val) : H=0 := by
  obtain ⟨U,hU,hu⟩ := (h.1 f hf).2
  apply hh.sep (embed k Q ^ j * G - U)
  apply ht
  · apply slim_sub
    · have := hh.order
      exact extend (hh.piece_fit hc hd) le_rfl (by omega) le_rfl
    have hm : limited (D+j*a) B (L+j) (embed k Q ^ j * G) :=
      extend (times (times_pow hc.right j) hG) (by omega) (by omega) (by omega)
    exact extend (times hc.right (slim_sub hm (extend hU le_rfl (Nat.sub_le ..) le_rfl))) (by rw [Nat.succ_mul];omega)
      (by omega) (by omega)
  intro z hz
  let z' : ↥Γ := ⟨z,hz⟩
  have hx:=he z'
  rw [Pi.add_apply] at hx
  have hp:=eval_extra (I:=I) (site:=site) (s:=s) (n:=n) hc H (j+1) z'
  have hu' := hu z'
  have hn : see g S T (embed k Q) z'.val=valAt g S T Q z'.val := plain ..
  change see g S T (piece P Q (mesh I site s * mesh I site n) (j+1) H -
    embed k Q*(embed k Q^j*G-U)) z'.val=0
  unfold see at *
  rw [map_sub,map_mul,map_sub,map_mul,map_pow,hn,←hu',←hp,←hx,pow_succ]
  ring

end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
private theorem both {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module.Finite k M] [Module.Finite k N] :
    finrank k (M × N) = finrank k M+finrank k N := Module.finrank_prod
private theorem inj' {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (J : M →ₗ[k] N) (h : ∀ f,J f=0 → f=0) : Function.Injective J :=
  (injective_iff_map_eq_zero J).mpr h

theorem advance (hc : Chart Γ g S T P Q a) (hd : 2*B≤D)
    (ht : Cuts Γ g S T (law P Q) (D+(j+1)*a) B (L+(j+1)))
    (h : legal g S T Q a D B L R j I site n s E) [Module.Finite k E]
    {V : Submodule k (Poly k)} [Module.Finite k V]
    (hv : ∀ H∈V, Step Γ g S T P Q a D B L R (j+1) I site n s H) :
    ∃ E' : Space Γ k, Module.Finite k E' ∧ finrank k E+finrank k V=finrank k E' ∧
      legal g S T Q a D B L R (j+1) I site n s E' := by
  let M := extra (Γ:=Γ) g (mesh I site n) (j+1) S T
  let J : (E × V) →ₗ[k] (↥Γ → Polynomial k) :=
    { toFun f := f.1.val + M f.2.val
      map_add' := by intros;simp;abel
      map_smul' := by intros;simp [smul_add] }
  have hi : Function.Injective J := by
    refine inj' (k:=k) (M:=E × V) (N:=↥Γ→Polynomial k) J ?_
    intro f hf
    have hx : f.1.val + M f.2.val = 0 := hf
    have hz : f.2.val=0 := detach hc hd ht h (hv _ f.2.property) f.1.property
      (G:=0) (by simp [limited]) (by
        intro z
        change mesh I site s*(f.1.val+M f.2.val) z=_
        rw [hx];simp [see])
    simp only [hz,map_zero,add_zero] at hx
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hz)
  refine ⟨LinearMap.range J,inferInstance,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    exact (both (k:=k) (M:=E) (N:=V)).symm
  · rintro _ ⟨⟨f,H⟩,rfl⟩
    obtain ⟨hh,U,hU,hu⟩ := h.1 _ f.property
    let T₀ := piece P Q (mesh I site s * mesh I site n) (j+1) H.val
    have hb:=hv _ H.property
    have ho:=hb.order
    have he : limited (D+(j+1)*a) (B-(j+1)) (L+(j+1)) T₀ := hb.piece_fit hc hd
    have hx (z : ↥Γ) : valAt g S T Q z.val^(j+1)*(mesh I site s*M H.val z)=see g S T T₀ z.val :=
      eval_extra hc H.val (j+1) z
    have hut : limited (D+j*a) (B-(j+1)+1) (L+j) U := by
      rwa [show B-(j+1)+1=B-j by omega]
    obtain ⟨U',hu',ev⟩ := hc.trade (by omega) hut
    refine ⟨?_,U' + T₀,?_,?_⟩
    · intro z
      have hp:=hb.small z
      exact ⟨(Polynomial.natDegree_add_le ..).trans (max_le (hh z).1 hp.1),
        dvd_add (hh z).2 hp.2⟩
    · exact plus (extend hu' (by rw [Nat.succ_mul];omega) le_rfl (by omega)) he
    intro z
    change _ * (mesh I site s * (f.val + M H.val) z) = _
    rw [Pi.add_apply,mul_add,mul_add,hx,show see g S T (U'+T₀) z.val=see g S T U' z.val+
      see g S T T₀ z.val from map_add _ _ _,←ev _ z.property,←hu,pow_succ]
    ring
  rintro _ ⟨⟨f,H⟩,rfl⟩ G hG he
  have hz := detach hc hd ht h (hv _ H.property) f.property hG he
  change f.val+M H.val=0
  change ∀ z:↥Γ,mesh I site s*(f.val+M H.val) z=_ at he
  rw [hz,map_zero,add_zero] at he ⊢
  exact h.2 f.val f.property G hG he

end
end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track dx chain coeff_dx)
variable {P Q : Four k}
variable {a j m u v w : ℕ} {Δ : Finset ι} {E : Space Γ k}
variable {U : Type} [CommRing U] {φ : Four k →+* U}
open Cubic.Grid.Arc (vel_zero vel_deriv veldeg)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def photo (φ : Four k →+* U) : Poly k →+* Polynomial U :=
  (Polynomial.mapRingHom φ).comp (velocity k).toRingHom

theorem photo_embed (P : Four k) : photo φ (embed k P)=pc (φ P) := by
  rw [←from_C]
  simp [photo]

theorem photo_x : photo φ («X» 1)=px := by
  rw [←from_X]
  simp [photo]

theorem photo_C (x : Polynomial k) : photo φ (C x)=pc (φ (Cramer.base k x)) := by
  rw [←embed_base]
  exact photo_embed ..

theorem photo_diff (G : Poly k) :
    photo φ (pderiv 1 G)=(photo φ G).derivative := by
  simp [photo,vel_deriv,Polynomial.derivative_map]

theorem photo_degree (G : Poly k) :
    (photo φ G).natDegree≤degreeOf 1 G := by
  change ((velocity k G).map φ).natDegree≤_
  exact (Polynomial.natDegree_map_le).trans (veldeg G).le

theorem partial_embed (P : Four k) : pderiv 0 (embed k P) = embed k (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [embed]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,pderiv_mul,pderiv_mul,hp]
    fin_cases i <;> simp [embed,pderiv_X]

theorem photo_tangent (φ : Four k →+* U) (P : Four k) :
    ∃ c : U, photo φ (tangent (embed k P)) = pc c + px*pc (φ (pderiv 1 P)) := by
  have h₀ : degreeOf 1 (dx (embed k P))=0 :=
    Nat.eq_zero_of_le_zero ((Cubic.Grid.Arc.dx_bound ..).trans (degree_embed P 1))
  rw [tangent,map_add,map_mul,photo_x,partial_embed,photo_embed,vel_zero h₀,photo_embed]
  exact ⟨_,rfl⟩

theorem photo_climb (hq : φ Q=0) (P : Four k) (j : ℕ) :
    ∃ c d : U, let B := pc c+px*pc (φ (pderiv 1 Q))
               let v := pc d+px*pc (φ (pderiv 1 P))
               let F := photo φ (slope P Q j)
               photo φ (slope P Q (j+1)) =
                  (v-px*B)*F.derivative - (j : Polynomial U)*B*F := by
  obtain ⟨c,hc⟩ := photo_tangent φ Q
  obtain ⟨d,hd⟩ := photo_tangent φ P
  refine ⟨c,d,?_⟩
  simp only [slope,climb,edge,map_add,map_sub,map_mul,map_natCast,photo_embed,photo_diff,
    photo_x,hq,map_zero,zero_mul,zero_add,hc,hd]

end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p s r : ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track dx chain coeff_dx)
variable {P Q : Four k}
variable {a j m u v w : ℕ} {Δ : Finset ι} {E : Space Γ k}
section
variable {U : Type} [CommRing U] {φ : Four k →+* U}
open Cubic.Grid.Arc (vel_zero vel_deriv veldeg)
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
private theorem peak (c d t b : U) (F : Polynomial U) (h : F.natDegree≤j+1) :
    ((pc d+px*pc t-px*(pc c+px*pc b))*F.derivative -
         (j : Polynomial U)*(pc c+px*pc b)*F).coeff (j+2) =
    -(((2*j+1:ℕ):U)*b*F.coeff (j+1)) := by
  have h₁ : F.derivative.coeff (j+1)=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_derivative_le F).trans_lt (by omega))
  have h₂ : F.derivative.coeff (j+2)=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_derivative_le F).trans_lt (by omega))
  have h₃ : F.coeff (j+2)=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [←map_natCast (pc : U →+* Polynomial U)]
  simp only [sub_mul,add_mul,mul_assoc,Polynomial.coeff_sub,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,h₁,h₂,h₃]
  rw [Polynomial.coeff_derivative]
  push_cast
  ring

theorem projected_size (hc : Shape P Q a) (j : ℕ) :
    (photo φ (slope P Q j)).natDegree ≤ j+1 :=
  (photo_degree _).trans (((size_iff _ _ _ _).mp (hc.slope_height j)).2.1)

theorem projected_unit [CharP k 2130706433] (hc : Shape P Q a)
    (hq : φ Q=0) (hb : IsUnit (φ (pderiv 1 Q))) (hj : 2*j≤2130706433) :
    IsUnit ((photo φ (slope P Q j)).coeff (j+1)) := by
  induction j with
  | zero => simp [slope,photo_x]
  | succ j ih =>
    have hi:=ih (by omega)
    obtain ⟨c,d,h⟩ := photo_climb hq P j
    dsimp only at h
    rw [h,peak _ _ _ _ _ (projected_size hc j)]
    have hv : ((2*j+1:ℕ):k)≠0 := by
      intro hj'
      have := Nat.le_of_dvd (by omega : 0<2*j+1) ((CharP.cast_eq_zero_iff k 2130706433 _).mp hj')
      omega
    have hu : IsUnit ((2*j+1:ℕ):U) := by
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hv).map (φ.comp C)
    exact ((hu.mul hb).mul hi).neg

theorem remove {G H : Polynomial U} (hg : G.natDegree≤j)
    (hu : IsUnit (G.coeff j)) (he : H*G=0) : H=0 := by
  have hh:=Polynomial.coeff_mul_add_eq_of_natDegree_le (f:=H) le_rfl hg
  rw [he,Polynomial.coeff_zero] at hh
  have hp : H.coeff H.natDegree=0 := hu.mul_left_inj.mp (hh.symm.trans (zero_mul _).symm)
  exact Polynomial.leadingCoeff_eq_zero.mp hp

end
section
variable {V : Type} [AddCommGroup V] [Module k V] {b : V →ₗ[k] Four k} {ℓ : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
def staves (b : V →ₗ[k] Four k) (ℓ : ℕ) : (Fin ℓ → V) →ₗ[k] Poly k where
  toFun f := ∑ i : Fin ℓ, embed k (b (f i))*«X» 1^i.val
  map_add' := by intros;simp [add_mul,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,map_smul,smul_sum,RingHom.id_apply]
    apply sum_congr rfl
    intro i _
    rw [smul_eq_C_mul,map_mul]
    have he : embed k (C c)=C (pc c) := by simp [embed]
    rw [he,mul_assoc,←smul_eq_C_mul]
    apply MvPolynomial.ext
    intro u
    rw [coeff_smul,coeff_smul,Polynomial.smul_eq_C_mul,smul_eq_mul]

theorem staves_image (f : Fin ℓ → V) (i : Fin ℓ) :
    (photo φ (staves b ℓ f)).coeff i.val=φ (b (f i)) := by
  change (photo φ (∑ r:Fin ℓ,embed k (b (f r))*«X» 1^r.val)).coeff i.val=_
  rw [map_sum,Polynomial.finsetSum_coeff]
  simp only [map_mul,map_pow,photo_embed,photo_x,Polynomial.coeff_C_mul_X_pow]
  rw [Fintype.sum_eq_single i]
  · simp
  intro r hr
  simp [show i.val≠r.val from fun h => hr (Fin.ext h.symm),
    show r.val≠i.val from fun h => hr (Fin.ext h)]

theorem staves_test (hin : ∀ v, φ (b v)=0 → v=0) (f : Fin ℓ → V)
    (h : photo φ (staves b ℓ f)=0) : f=0 := by
  funext i
  apply hin
  rw [←staves_image f i,h,Polynomial.coeff_zero]

theorem staves_injective (hin : ∀ v, φ (b v)=0 → v=0) (ℓ : ℕ) :
    Function.Injective (staves b ℓ) := by
  intro f g h
  apply sub_eq_zero.mp
  exact staves_test hin _ (by rw [map_sub,h,sub_self,map_zero])

theorem code_free [CharP k 2130706433] (hc : Shape P Q a) (hp : φ P=0) (hq : φ Q=0)
    (hb : IsUnit (φ (pderiv 1 Q))) {X₀ : Polynomial k}
    (hx : IsUnit (φ (Cramer.base k X₀))) (hin : ∀ v, φ (b v)=0 → v=0)
    (hj : 2*j≤2130706433) (f : Fin ℓ → V) : free P Q X₀ j (staves b ℓ f) := by
  intro F h
  have ht:=map_dvd (photo φ) h
  rw [law_eq,map_sub,map_mul,photo_embed,photo_embed,hp,hq,map_zero,zero_mul,sub_zero,
    zero_dvd_iff,map_sub,map_mul,map_mul,map_mul,photo_embed,hq,map_zero,zero_mul,sub_zero,
    photo_C] at ht
  have hv := remove (projected_size hc j) (projected_unit hc hq hb hj) ht
  have hz : photo φ (staves b ℓ f)=0 :=
    (hx.map (pc : U→+*Polynomial U)).mul_right_inj.mp (hv.trans (mul_zero _).symm)
  rw [staves_test hin f hz,map_zero]

end
section
structure Section (φ : Four k →+* U) (b : V →ₗ[k] Four k) (a L u : ℕ) : Prop where
  inj : ∀ x,φ (b x)=0 → x=0
  xs : ∀ x,degreeOf 0 (b x)≤u
  ys : ∀ x,degreeOf 1 (b x)≤a
  ls : ∀ x,degreeOf 2 (b x)≤L
  rs : ∀ x,degreeOf 3 (b x)≤L

theorem apply_bound (s t : k) {y : Polynomial k}
    (hx : degreeOf 0 P≤u) (hy : degreeOf 1 P≤a) (hd : y.natDegree≤N) :
    (applyTo y s t P).natDegree≤u+N*a := by
  rw [P.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx'
  have h₀:=(monomial_le_degreeOf 0 hx').trans hx
  have h₁:=(monomial_le_degreeOf 1 hx').trans hy
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  simp only [applyTo,map_mul,map_pow,eval₂Hom_X',eval₂Hom_C,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  refine (Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add le_rfl
    ((Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add
      ((Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (Polynomial.natDegree_mul_le ..)
       le_rfl)) le_rfl))).trans ?_)
  change (pc (P.coeff x)).natDegree + (((((px:Polynomial k)^x 0).natDegree + (y^x 1).natDegree) +
    (pc s ^ x 2).natDegree) + (pc t ^ x 3).natDegree) ≤ _
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_X,Polynomial.natDegree_C,
    mul_one,mul_zero,zero_add,add_zero]
  rw [mul_comm (x 1)]
  exact Nat.add_le_add h₀ (Nat.mul_le_mul hd h₁)

theorem Section.size (h : Section φ b a L u) (f : Fin ℓ → V) :
    limited (a+2*(ℓ-1)) (ℓ-1) L (staves b ℓ f) := by
  change limited _ _ _ (∑ i : Fin ℓ, embed k (b (f i))*«X» 1^i.val)
  apply Finset.sum_induction _ (limited (a+2*(ℓ-1)) (ℓ-1) L)
  · exact fun _ _ => plus
  · simp [limited]
  intro i _
  exact extend (times (embed_height (h.ys _) (h.ls _) (h.rs _))
    (times_pow speed i.val)) (by simp;omega) (by simp;omega) (by simp)

theorem Section.weight (h : Section φ b a L u) (f : Fin ℓ → V) (z : ι)
    (hd : (g z).natDegree≤N) :
    (see g S T (staves b ℓ f) z).natDegree≤u+N*(a+(ℓ-1)) := by
  let y:=g z
  change (track y (S z) (T z) (∑ i:Fin ℓ,embed k (b (f i))*«X» 1^i.val)).natDegree≤_
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  have hx : track y (S z) (T z) («X» 1)=y.derivative := by simp [track]
  rw [map_mul,map_pow,hx,plain,mul_add,←add_assoc]
  have hy : y.derivative.natDegree ≤ N :=
    (Polynomial.natDegree_derivative_le y).trans ((Nat.sub_le ..).trans hd)
  apply (Polynomial.natDegree_mul_le ..).trans
  refine Nat.add_le_add (apply_bound _ _ (h.xs _) (h.ys _) hd) ?_
  rw [Polynomial.natDegree_pow,mul_comm]
  exact Nat.mul_le_mul hy (by omega)

end
section
def Supply (P Q : Four k) (X₀ : Polynomial k) (a L N m : ℕ) : Prop :=
  ∃ (U : Type) (_ : CommRing U) (φ : Four k →+* U),
    φ P=0 ∧ φ Q=0 ∧ IsUnit (φ (pderiv 1 Q)) ∧ IsUnit (φ (Cramer.base k X₀)) ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V),
        m*(L+1)^2 ≤ finrank k V ∧ ∃ b : V →ₗ[k] Four k, Section φ b a L (2*N)

variable [CharP k 2130706433]
theorem Supply.layer (hs : Supply P Q (mesh I site s * mesh I site n) a L N m)
    (hc : Chart Γ g S T P Q a) (hd : 2*B+a≤D)
    (hr : N*D + I.card*n ≤ R)
    (hu : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hj : 1≤j) (hj' : 2*j+1≤B) (hB : B≤2130706433) :
    ∃ W : Submodule k (Poly k), Module.Finite k W ∧
      (B-2*j)*(m*(L+1)^2)≤finrank k W ∧
      ∀ H∈W,Step Γ g S T P Q a D B L R j I site n s H := by
  obtain ⟨U,hi,φ,hp,hq,hb,hx,V,hv,hm,hf,hl,b,ha⟩:=hs
  let ℓ := B-2*j
  have h₀ : a+(ℓ-1)+3≤D := by unfold ℓ;omega
  have h₁ : n*I.card+(2*N+N*(a+(ℓ-1)))+N≤R := by
    have h₂:=Nat.mul_le_mul_left N h₀
    rw [Nat.mul_add N _ 3] at h₂
    rw [mul_comm n]
    omega
  refine ⟨LinearMap.range (staves b ℓ),inferInstance,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (staves_injective ha.inj ℓ),
      Module.finrank_pi_fintype k (M:=fun _ : Fin ℓ => V),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_left _ hl
  rintro _ ⟨f,rfl⟩
  refine ⟨hj',extend (ha.size f) (by omega) (by unfold ℓ;omega) le_rfl,?_,
    code_free hc.toShape hp hq hb hx ha.inj (by omega) f⟩
  intro z
  exact (Nat.add_le_add (Nat.add_le_add_left (ha.weight f z.val (hu _ z.property)) _)
    (hu _ z.property)).trans h₁

end
end
end
section
variable [CharP k 2130706433]
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem Supply.fund (hs : Supply P Q (mesh I site s * mesh I site n) a L N m)
    (hc : Chart Γ g S T P Q a) (hd : 2*B+a≤D)
    (hr : N*D + I.card*n ≤ R)
    (hu : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hj : 2*j+1≤B) (hB : B≤2130706433)
    (ht : Cuts Γ g S T (law P Q) (D+j*a) B (L+j)) :
    ∃ E : Space Γ k, Module.Finite k E ∧
      j*(B-j-1)*(m*(L+1)^2)≤finrank k E ∧ legal g S T Q a D B L R j I site n s E := by
  induction j with
  | zero => exact ⟨⊥,inferInstance,by simp,base_frame⟩
  | succ j ih =>
    have ht' : Cuts Γ g S T (law P Q) (D+j*a) B (L+j) := by
      intro G hg
      exact ht G (extend hg (by rw [Nat.succ_mul];omega) le_rfl (by omega))
    obtain ⟨E,hE,he,hh⟩:=ih (by omega) ht'
    obtain ⟨V,hv,hl,hV⟩:=hs.layer hc hd hr hu (by omega : 1≤j+1) hj hB
    letI : Module.Finite k E := hE
    letI : Module.Finite k V := hv
    obtain ⟨E',hf,ha,h'⟩:=advance hc (by omega) ht hh hV
    refine ⟨E',hf,?_,h'⟩
    rw [←ha]
    have hnum : (j+1)*(B-(j+1)-1) = j*(B-j-1)+(B-2*(j+1)) := by
      have hx : B-j-1=B-(j+1)-1+1 := by omega
      rw [hx,mul_add,add_mul]
      omega
    rw [hnum,add_mul]
    exact Nat.add_le_add he hl

theorem Supply.current (hs : Supply P Q (mesh I site s * mesh I site n) a L N m)
    (hc : Chart Γ g S T P Q a) (h : Data Γ g S T I site value (law P Q) (a+2) 1 N μ)
    (hd : 2*B+a≤D) (hl : 1≤L) (hr : N*D + I.card*n ≤ R)
    (hj : 2*j+1≤B) (hB : B≤2130706433)
    (ht : Cuts Γ g S T (law P Q) (D+j*a) B (L+j)) :
    Current Γ g S T I site value D B L n s R (j*(B-j-1)*(m*(L+1)^2))
       (gap (a+2) 1 (D+j*a) (B-j) (L+j)) := by
  obtain ⟨E,hE,he,hh⟩ := hs.fund hc hd hr h.height hj hB ht
  exact hc.current h ⟨by omega,by omega,by omega,by omega,by omega⟩ (by omega) hh hE he

end
end
section
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
section
def detects {R : Type} [CommRing R] (Γ Δ : Finset ι) (W : Submodule R (ι→R)) : Prop :=
  ∀ P ∈ W, (∀ z∈Δ,P z=0) → ∀ z∈Γ,P z=0

theorem enlarge {R J M : Type} [CommRing R] [IsDomain R] [Fintype J] [Fintype M]
    (W : Submodule R (ι→R)) (hd : detects Γ Δ W) (hΔ : Δ⊆Γ)
    (e : (M→R) →ₗ[R] (ι→R)) (K : (J→R) →ₗ[R] (M→R))
    (hm : Function.Injective K) (hk : ∀ f,e (K f)∈W) :
    ∃ Θ⊆Γ, Θ.card + Fintype.card J ≤ Δ.card+Fintype.card M ∧
      detects Γ Θ (W ⊔ LinearMap.range e) := by
  classical
  let ok (s : Finset ι) := detects Γ (Δ∪s) (W ⊔ LinearMap.range e)
  let U := Γ.powerset.filter ok
  have hw : Γ∈U := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun x _ hx z hz => hx _ (mem_union_right _ hz)⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image U Finset.card ⟨_,hw⟩
  obtain ⟨hd',ha⟩ := mem_filter.mp hA
  have hs := mem_powerset.mp hd'
  refine ⟨Δ∪A,union_subset hΔ hs,?_,ha⟩
  have sep (i : A) : ∃ x : M→R, ∃ y∈W, (y+e x) i ≠ 0 ∧
      (∀ j∈Δ, (y+e x) j=0) ∧ ∀ j:A,j≠i → (y+e x) j=0 := by
    have he : ¬ok (A.erase i) := by
      intro h
      exact (card_erase_lt_of_mem i.property).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), h⟩))
    unfold ok detects at he
    push Not at he
    obtain ⟨p,hp,hx,z,hz,hn⟩ := he
    obtain ⟨y,hy,_,⟨x,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hp
    refine ⟨x,y,hy,?_,fun _ h => hx _ (mem_union_left _ h),
      fun j hj => hx _ (mem_union_right _ (mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩))⟩
    intro hi
    refine hn (ha _ (Submodule.mem_sup.mpr ⟨y,hy,_,⟨x,rfl⟩,rfl⟩) ?_ z hz)
    intro b hb
    by_cases h : b = i
    · exact h.symm ▸ hi
    exact hx b (by simpa [h] using hb)
  choose x y hy hx hp he using sep
  let B := Pi.basisFun R J
  let v : (↥A ⊕ J) → M → R := Sum.elim x (fun j => K (B j))
  have hli : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro d h
    rw [Fintype.sum_sum_type] at h
    change (∑ i : A, d (.inl i) • x i) + (∑ j : J, d (.inr j) • K (B j)) = 0 at h
    have h₀ : (∑ i : A,d (.inl i) • (y i + e (x i)))∈W := by
      simp only [smul_add,sum_add_distrib,←map_smul,←map_sum]
      rw [eq_neg_of_add_eq_zero_left h,map_neg]
      simp only [←map_smul,←map_sum]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (hy i)) (W.neg_mem (hk _))
    have hl (i : A) : d (.inl i) = 0 := by
      have ho := hd _ h₀ (by
        intro z hz
        rw [Finset.sum_apply]
        exact Finset.sum_eq_zero (fun b _ => by rw [Pi.smul_apply,hp b z hz,smul_zero])) _ (hs i.property)
      rw [Finset.sum_apply,Fintype.sum_eq_single i] at ho
      · exact (mul_eq_zero.mp (show d (.inl i) * (y i+e (x i)) i = 0 from ho)).resolve_right (hx i)
      intro j hj
      rw [Pi.smul_apply,he j i (Ne.symm hj),smul_zero]
    simp only [hl,zero_smul,sum_const_zero,zero_add,←map_smul,←map_sum] at h
    have hz : (∑ j:J,d (.inr j) • B j)=0 := hm (h.trans (map_zero K).symm)
    have hr := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => d (.inr j)) hz
    exact Sum.rec hl hr
  have hh := hli.fintype_card_le_finrank
  simp only [Fintype.card_sum,Fintype.card_coe,Module.finrank_pi] at hh
  have := card_union_le Δ A
  omega

end
section
private theorem coeff_formula (G:Poly k) (i:ℕ) :
    (velocity k G).coeff i = ∑ u∈G.support,
      if i=u 1 then Aster71.Plane.Cramer.base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3)) else 0 := by
  conv_lhs => rw [G.as_sum,map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun u hu => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  have he : velocity k (C (G.coeff u) * («X» 0 ^ u 0 * «X» 1 ^ u 1 * «X» 2 ^ u 2 * «X» 3 ^ u 3)) =
      pc (Aster71.Plane.Cramer.base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3))) * px^(u 1) := by
    simp only [map_mul,map_pow,velocity_C,velocity_X]
    simp
    <;> ring
  rw [he,Polynomial.coeff_C_mul_X_pow]

private theorem visible {G:Poly k} {i:ℕ} (hn : (velocity k G).coeff i≠0) :
    ∃ u∈G.support, i=u 1 ∧ degreeOf 1 ((velocity k G).coeff i) ≤ u 0 := by
  have hG : ((G.support).filter (fun u => i=u 1)).Nonempty := by
    by_contra h
    apply hn
    rw [coeff_formula]
    refine sum_eq_zero (fun u hu => if_neg (fun he => h ⟨u,mem_filter.mpr ⟨hu,he⟩⟩))
  obtain ⟨u,hu,hm⟩ := exists_max_image _ (fun u => u 0) hG
  refine ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
  rw [coeff_formula]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun v hv => ?_)
  split
  · rename_i h
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (base_degree _ _ Dp).le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_)
    simpa [degreeOf_X] using hm v (mem_filter.mpr ⟨hv,h⟩)
  simp


structure Pure (Q β H : Four k) (N a : ℕ) : Prop where
  fact : Q = β * H
  zero : degreeOf 1 β = 0
  narrow : narrow β
  short : degreeOf 0 β ≤ 2*N
  left : degreeOf 2 H = 0
  right : degreeOf 3 H = 0
  deg : degreeOf 1 H = a

variable {β H : Four k}

theorem pure_split (h : Pure Q β H N a) (hc : IsRelPrime P Q) (hQ : Q≠0)
    {E F : Poly k} (hl : ∀ u∈F.support,u 0<a)
    (he : embed k H * E + embed k P * F = 0) : E = 0 ∧ F = 0 := by
  have nh : H ≠ 0 := by
    intro hz
    apply hQ
    rw [h.fact,hz,mul_zero]
  have cop : IsRelPrime P H := hc.of_dvd_right (by rw [h.fact];exact dvd_mul_left _ _)
  have hz := congrArg (velocity k) he
  simp only [map_add,map_mul,map_zero,←from_C,RingEquiv.apply_symm_apply] at hz
  have hf : velocity k F = 0 := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    by_contra hne
    have h₁ := congrArg (fun w : Polynomial (Four k) => w.coeff i) hz
    simp only [Polynomial.coeff_add,Polynomial.coeff_zero,Polynomial.coeff_C_mul] at h₁
    have hd : H ∣ P * (velocity k F).coeff i := by
      rw [eq_neg_of_add_eq_zero_right h₁]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    have hv : H ∣ (velocity k F).coeff i := cop.symm.dvd_of_dvd_mul_left hd
    obtain ⟨u,hu,_,hh⟩ := visible hne
    obtain ⟨W,hw⟩ := hv
    have nw : W ≠ 0 := by
      rintro rfl
      rw [hw,mul_zero] at hne
      contradiction
    rw [hw,degreeOf_mul_eq nh nw,h.deg] at hh
    have := hl _ hu
    omega
  have hf' := (velocity k).injective (hf.trans (map_zero _).symm)
  have hh : embed k H ≠ 0 := by rw [←from_C];simp [nh]
  rw [hf',mul_zero,add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left hh,hf'⟩

abbrev Stripe (a B L : ℕ) := Fin a × Fin (B+1) × Fin L × Fin L

def ridge (c : Stripe a B L) : Fin 4 →₀ ℕ := idx c.1.val c.2.1.val c.2.2.1.val c.2.2.2.val

def sheet (f : Stripe a B L → Polynomial k) :=
  ∑ c, C (f c) * monomial (ridge c) (1:Polynomial k)

theorem sheet_coeff (f : Stripe a B L → Polynomial k) (c : Stripe a B L) :
    (sheet f).coeff (ridge c) = f c := by
  apply idx_coeff
  rintro ⟨i,j,m,n⟩ ⟨v,w,q,r⟩ h
  have ht i := DFunLike.congr_fun h i
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  simp [ridge,idx,Finsupp.single_apply] at h0 h1 h2 h3
  simp [Fin.ext h0,Fin.ext h1,Fin.ext h2,Fin.ext h3]

theorem sheet_support (f : Stripe a B L → Polynomial k) {u : Fin 4 →₀ ℕ}
    (hu : u∈(sheet f).support) : u 0<a ∧ u 1≤B ∧ u 2<L ∧ u 3<L := by
  by_contra h
  apply mem_support_iff.mp hu
  rw [sheet,coeff_sum]
  apply sum_eq_zero
  intro c _
  have he : u ≠ ridge c := by
    rintro rfl
    apply h
    simp [ridge,idx,Finsupp.single_apply]
    omega
  simp [coeff_C_mul,coeff_monomial,he,Ne.symm he]

end
end
section
variable {β H : Four k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
abbrev SplitIdx (D B L a : ℕ) := Col D B L ⊕ Stripe a B L

def branch (P H : Four k) (f : SplitIdx D B L a → Polynomial k) : Poly k :=
  embed k H * pack (fun i => f (.inl i)) + embed k P * sheet (fun i => f (.inr i))

def stitch (β : Four k) (f : SplitIdx D B L a → Polynomial k) : Poly k :=
  pack (fun i => f (.inl i)) + embed k β * «X» 1 * sheet (fun i => f (.inr i))

theorem branch_size (h : Pure Q β H N a) (hp : Shape P Q a)
    (hd : 2*B+a+1 ≤ D) (f : SplitIdx D B L a → Polynomial k) :
    limited (D+a) B L (branch P H f) := by
  have ht := embed_height h.deg.le h.left.le h.right.le
  apply plus
  · exact extend (times ht (pack_support _)) (by omega) (by omega) (by omega)
  intro u hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  have := hp.left _ hv
  have := sheet_support _ hw
  simp only [Finsupp.add_apply]
  omega

theorem stitch_size (h : Pure Q β H N a)
    (hd : 2*B+a+1 ≤ D) (f : SplitIdx D B L a → Polynomial k) :
    limited D (B+1) L (stitch β f) := by
  have ht := times (embed_height h.zero.le h.narrow.1 h.narrow.2) speed
  apply plus
  · exact extend (pack_support _) le_rfl (by omega) le_rfl
  intro u hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  have := ht _ hv
  have := sheet_support _ hw
  simp only [Finsupp.add_apply]
  omega

theorem stitch_eval (h : Pure Q β H N a) (hp : Chart Γ g S T P Q a)
    (f : SplitIdx D B L a → Polynomial k) (z : ι) (hz : z∈Γ) :
    see g S T (branch P H f) z = valAt g S T H z * see g S T (stitch β f) z := by
  have ht := hp.eq z hz
  rw [h.fact] at ht
  unfold valAt at *
  rw [map_mul] at ht
  simp only [see,branch,stitch,map_add,map_mul,eval_embed,eval_X,ht]
  change applyTo (g z) (S z) (T z) H * _ +
    (applyTo (g z) (S z) (T z) β * applyTo (g z) (S z) (T z) H * (g z).derivative) * _ =
    _ * (_ + applyTo (g z) (S z) (T z) β * (g z).derivative * _)
  ring

theorem branch_inj (h : Pure Q β H N a) (hc : IsRelPrime P Q) (hQ : Q≠0)
    (f : SplitIdx D B L a → Polynomial k) (he : branch P H f=0) : f=0 := by
  obtain ⟨he,hf⟩ := pure_split h hc hQ (fun _ hu => (sheet_support _ hu).1) he
  funext i
  cases i with
  | inl i =>
    have h₁ := pack_coeff (fun t : Col D B L => f (.inl t)) i
    rw [he] at h₁
    simpa using h₁.symm
  | inr i =>
    have h₁ := sheet_coeff (fun t : Stripe a B L => f (.inr t)) i
    rw [hf] at h₁
    simpa using h₁.symm

theorem branch_lin (h : Pure Q β H N a) (hc : IsRelPrime P Q) (hQ : Q≠0)
    (hp : Shape P Q a) (hd : 2*B+a+1 ≤ D) (L : ℕ) :
    ∃ K : (SplitIdx D B L a → Polynomial k) →ₗ[Polynomial k]
        (Col (D+a) B L→Polynomial k), Function.Injective K ∧
        ∀ f, pack (K f)=branch P H f := by
  let x (f : SplitIdx D B L a→Polynomial k) (e : Col (D+a) B L) :=
    (branch P H f).coeff (key e)
  have ht (f : SplitIdx D B L a→Polynomial k) : pack (x f)=branch P H f :=
    unpack_eq _ (branch_size h hp hd f)
  let M : (SplitIdx D B L a→Polynomial k) →ₗ[Polynomial k] (Col (D+a) B L→Polynomial k) :=
    {toFun := x
     map_add' := by
       intro f y
       apply pack_inj
       rw [pack_add,ht,ht,ht]
       simp only [branch,pack,sheet,Pi.add_apply,map_add,add_mul,sum_add_distrib,mul_add]
       ring
     map_smul' := by
       intro r f
       change x (r • f) = r • x f
       apply pack_inj
       rw [pack_smul,ht,ht]
       simp only [branch,pack,sheet,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,←Finset.mul_sum]
       ring}
  refine ⟨M,?_,ht⟩
  apply (injective_iff_map_eq_zero M).mpr
  intro f hf
  have he : x f = 0 := hf
  apply branch_inj h hc hQ
  rw [←ht,he]
  simp [pack]

end
end
end Aster71.Plane.Cramer.Lens.Sieve.River
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
variable {β H : Four k}
abbrev Deck (k ι : Type) [Field k] := Submodule (Polynomial k) (ι → Polynomial k)

def view (g : ι→Polynomial k) (S T : ι→k) (D B L : ℕ) :
    (Col D B L → Polynomial k) →ₗ[Polynomial k] (ι → Polynomial k) where
  toFun f := see g S T (pack f)
  map_add' := by
    intro f g
    funext z
    simp [pack_add,see]
  map_smul' := by
    intro c f
    funext z
    simp [pack_smul,see]

theorem view_mem (g : ι→Polynomial k) (S T : ι→k) {G : Poly k}
    (hG : limited D B L G) : see g S T G ∈ LinearMap.range (view g S T D B L) :=
  ⟨fun i => G.coeff (key i),congrArg (see g S T) (unpack_eq G hG)⟩

def push (c : ι → Polynomial k) :
    (ι → Polynomial k) →ₗ[Polynomial k] (ι → Polynomial k) where
  toFun f := fun z => c z * f z
  map_add' := by intro x y;funext z;simp [mul_add]
  map_smul' := by intro a x;funext z;simp [mul_left_comm]

theorem detects_push {W : Deck k ι}
    (h : detects Γ Δ W) (c : ι → Polynomial k) (hc : ∀z∈Γ,c z≠0) (hΔ : Δ⊆Γ) :
    detects Γ Δ (W.map (push c)) := by
  rintro _ ⟨f,hf,rfl⟩ hh z hz
  change c z * f z = 0
  rw [h f hf (fun w hw => (mul_eq_zero.mp (show c w*f w=0 from hh w hw)).resolve_left
      (hc _ (hΔ hw))) _ hz,mul_zero]

theorem inc_count (hd : 2*B≤D) (a L : ℕ) :
    Fintype.card (Col (D+a) B L) = Fintype.card (SplitIdx D B L a) +
      a * (B+1) * (2*L+1) := by
  unfold SplitIdx Stripe
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  simp only [Fintype.card_fin]
  change cells (D+a) B L = cells D B L + a*((B+1)*(L*L)) + a*(B+1)*(2*L+1)
  rw [size_eq hd,size_eq (show 2*B≤D+a by omega)]
  unfold size
  rw [show D+a+1-B = D+1-B+a by omega]
  ring

def silent (Γ : Finset ι) (k : Type) [Field k] : Deck k ι where
  carrier := {f | ∀z∈Γ, f z=0}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh z hz
    rw [Pi.add_apply,hf z hz,hh z hz,add_zero]
  smul_mem' := by
    intro r f hf z hz
    rw [Pi.smul_apply,hf z hz,smul_zero]

theorem detects_silent {W : Deck k ι}
    (h : detects Γ Δ W) (hΔ : Δ⊆Γ) : detects Γ Δ (W ⊔ silent Γ k) := by
  intro y hy
  obtain ⟨f,hf,g,hg,rfl⟩ := Submodule.mem_sup.mp hy
  change ∀ z∈Γ,g z=0 at hg
  intro hh z hz
  rw [Pi.add_apply,hg _ hz,add_zero]
  exact h f hf (fun w hw => by simpa only [Pi.add_apply,hg _ (hΔ hw),add_zero] using hh _ hw) _ hz

theorem jump (hc : Chart Γ g S T P Q a) (hp : Pure Q β H N a)
    (hcop : IsRelPrime P Q) (hQ : Q≠0) (hd : 2*B+a+1≤D)
    {W : Deck k ι} (hW : detects Γ Δ W) (hΔ : Δ⊆Γ)
    (hs : ∀ G : Poly k, limited D (B+1) L G → see g S T G∈W) :
    ∃ Θ⊆Γ, Θ.card ≤ Δ.card+a*(B+1)*(2*L+1) ∧
      detects Γ Θ ((W.map (push (valAt g S T H)) ⊔ silent Γ k) ⊔ LinearMap.range (view g S T (D+a) B L)) := by
  obtain ⟨K,hk,he⟩ := branch_lin hp hcop hQ hc.toShape hd L
  have hn : ∀ z∈Γ, valAt g S T H z≠0 := by
    intro z hz hv
    apply hc.ne _ hz
    unfold valAt at *
    rw [hp.fact,map_mul,hv,mul_zero]
  have hf (f) : view g S T (D+a) B L (K f) ∈ W.map (push (valAt g S T H)) ⊔ silent Γ k := by
    let u := push (valAt g S T H) (see g S T (stitch β f))
    let v := view g S T (D+a) B L (K f)
    refine Submodule.mem_sup.mpr ⟨u,⟨_,hs _ (stitch_size hp hd f),rfl⟩,v-u,?_,by unfold v;abel⟩
    intro z hz
    rw [Pi.sub_apply,sub_eq_zero]
    change see g S T (pack (K f)) z = valAt g S T H z * see g S T (stitch β f) z
    rw [he]
    exact stitch_eval hp hc f z hz
  obtain ⟨Θ,ht,hc',hu⟩:=enlarge _ (detects_silent (detects_push hW _ hn hΔ) hΔ) hΔ _ K hk hf
  rw [inc_count (show 2*B ≤ D by omega)] at hc'
  exact ⟨Θ,ht,by omega,hu⟩

end Aster71.Plane.Cramer.Lens.Sieve.River
end
