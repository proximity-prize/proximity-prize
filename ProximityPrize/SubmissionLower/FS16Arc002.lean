-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.FS16Arc001
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Coprime.Lemmas
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterRect71 -/
section
/-! Consecutive singular orders give simultaneous proportionality for all
completions of the rectangular Taylor coefficient matrix. -/

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71

open Polynomial Matrix
open scoped Classical

variable {E : Type} [Field E] {V W : Polynomial E} {x d a b m k n : ℕ}

theorem same_pair {v w : Col a b → E} (l : leftPoly v = leftPoly w)
    (r : rightPoly v = rightPoly w) : v = w := by
  have hl : v ∘ Sum.inl = w ∘ Sum.inl := injective_ofFn a l
  have hr : v ∘ Sum.inr = w ∘ Sum.inr := injective_ofFn b r
  funext j
  cases j with
  | inl j => exact congrFun hl j
  | inr j => exact congrFun hr j

namespace Primitive

variable (p : Primitive V W d x n)

theorem shift_injective (ha : a=x+d+k) (v : Fin k → E)
    (h : shifts p.A p.B a b k *ᵥ v = 0) : v = 0 := by
  have h' : p.A * ofFn k v = 0 := by
    rw [← read_left (b := b) p.A p.B v
      (show p.A.natDegree+k ≤ a from by have := p.capA; omega),h]
    exact ofFn_zero _
  exact injective_ofFn _ ((mul_eq_zero.mp h').resolve_left p.nonzeroA |>.trans
    (ofFn_zero _).symm)

theorem rectangular (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hk : 0 < k) (v : Col a b → E) :
    tableau V W a b m *ᵥ v = 0 ↔ ∃ w, shifts p.A p.B a b k *ᵥ w = v := by
  have hd := p.capB
  have hl : p.A.natDegree+k ≤ a := by have := p.capA; omega
  have hr : p.B.natDegree+k ≤ b := by omega
  rw [tableau_kernel,hm]
  have H := p.kernel (L := leftPoly v) (M := rightPoly v) hv (by omega) hk
  constructor
  · intro h
    have h₁ : (leftPoly v).natDegree < a := ofFn_natDegree_lt (by omega) _
    have h₂ : (rightPoly v).natDegree < b := ofFn_natDegree_lt (by omega) _
    obtain ⟨C,hc,hA,hB⟩ := H.mp ⟨by omega,by omega,h⟩
    refine ⟨toFn k C, same_pair ?_ ?_⟩
    · rw [read_left _ _ _ hl, ofFn_comp_toFn_eq_id_of_natDegree_lt hc, hA,mul_comm]
    · rw [read_right _ _ _ hr, ofFn_comp_toFn_eq_id_of_natDegree_lt hc, hB,mul_comm]
  rintro ⟨w,hw⟩
  refine (H.mpr ⟨ofFn k w,ofFn_natDegree_lt hk _,?_,?_⟩).2.2
  · rw [← hw, read_left _ _ _ hl,mul_comm]
  · rw [← hw, read_right _ _ _ hr,mul_comm]

theorem multiplier (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hk : 0 < k) (e : (Fin m ⊕ Fin k) ≃ Col a b) :
    ∃ c : E, c ≠ 0 ∧ ∀ N : Matrix (Fin k) (Col a b) E,
      stackDet e (tableau V W a b m) N = c * (N*shifts p.A p.B a b k).det :=
  stack_factor e _ _ (p.rectangular hv ha hb hm hp hk) (p.shift_injective ha)

end Primitive
end FS16Aster71
end
end

/- AsterDen71 -/
section
/-! Nonvanishing of the denominator of a primitive Padé pair at the center,
and nonempty support among grid sites. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical

variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J]
  {x w : J → E} {D n t d k : ℕ} {ρ : E →+* F}
  {V W A B : Polynomial F}

namespace Duo

variable (g : Duo x w univ D)

theorem unit_at_zero (hx : ∀ i, x i ≠ 0) :
    eval 0 g.P*eval 0 g.S-eval 0 g.Q*eval 0 g.R ≠ 0 := by
  rw [←eval_mul,←eval_mul,←eval_sub,g.det,locator,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _ => by
    rw [eval_sub,eval_X,eval_C,zero_sub]
    exact neg_ne_zero.mpr (hx _)

theorem mix_independent (hx : ∀ i, x i ≠ 0)
    (hp : eval 0 (g.mixP ρ A B) = 0) (hq : eval 0 (g.mixQ ρ A B) = 0) :
    eval 0 A = 0 ∧ eval 0 B = 0 := by
  let D := g.lift ρ
  have hh := D.unit_at_zero (fun i => (map_ne_zero_iff ρ ρ.injective).mpr (hx i))
  change eval 0 (D.P*A+D.R*B) = 0 at hp
  change eval 0 (D.Q*A+D.S*B) = 0 at hq
  rw [eval_add,eval_mul,eval_mul] at hp hq
  constructor
  · apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval 0 D.S * hp - eval 0 D.R * hq
  · apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval 0 D.P * hq - eval 0 D.Q * hp

theorem mix_degree (ρ : E →+* F) (A B : Polynomial F)
    (ha : g.a+A.natDegree ≤ n) (hb : g.b+B.natDegree ≤ n)
    (hq : g.mixQ ρ A B ≠ 0) :
    (g.mixQ ρ A B).natDegree + D ≤ n := by
  have H : Fit D n (g.mixP ρ A B) (g.mixQ ρ A B) :=
    (g.lift ρ).fitL.combine (g.lift ρ).fitR A B ha hb
  exact H.den.resolve_left hq

theorem active (hx : Function.Injective x)
    (ha : g.a+A.natDegree ≤ n) (hb : g.b+B.natDegree ≤ n)
    (hq : g.mixQ ρ A B ≠ 0) (hn : n < Fintype.card J + D) :
    (g.retained ρ A B).Nonempty := by
  by_contra hempty
  have hall (i : J) (_ : i ∈ (univ : Finset J)) : eval ((ρ ∘ x) i) (g.mixQ ρ A B) = 0 :=
    not_not.mp fun h => hempty ⟨i,(g.mem_retained _ _ _ _).mpr h⟩
  have hh := Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq
    (ρ.injective.comp hx).injOn hall
  rw [card_univ] at hh
  have := g.mix_degree _ _ _ ha hb hq
  omega

end Duo

theorem Primitive.mix_nonzero (p : Primitive V W d t n) (g : Duo x w univ D)
    (ρ : E →+* F) (u : F) (hx : ∀ i, x i ≠ 0) (hn : 0 < n)
    (hv : eval 0 V = eval 0 (g.P.map ρ) - u*eval 0 (g.Q.map ρ))
    (hw : eval 0 W = eval 0 (g.R.map ρ) - u*eval 0 (g.S.map ρ)) :
    g.mixQ ρ p.A p.B ≠ 0 := by
  have hc : eval 0 (V*p.A+W*p.B) = 0 := by
    obtain ⟨G,hG⟩ := p.contact
    rw [hG,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul]
  rw [eval_add,eval_mul,eval_mul,hv,hw] at hc
  intro h
  have hq : eval 0 (g.mixQ ρ p.A p.B) = 0 := by rw [h,eval_zero]
  have hp : eval 0 (g.mixP ρ p.A p.B) = 0 := by
    unfold Duo.mixQ at hq
    unfold Duo.mixP
    rw [eval_add,eval_mul,eval_mul] at hq ⊢
    linear_combination hc + u*hq
  obtain ⟨hA,hB⟩ := g.mix_independent hx hp hq
  obtain ⟨L,M,hLM⟩ := p.gcd
  have he := congrArg (eval (0:F)) hLM
  rw [eval_add,eval_mul,eval_mul,hA,hB,mul_zero,mul_zero,zero_add,eval_one] at he
  exact zero_ne_one he

end FS16Aster71
end
end

/- AsterPrice71 -/
section
/-! Costs of consecutive rows, shifted columns, and distinct selected Taylor
coefficients. All formulas are integral at both endpoints. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset
open scoped Classical

variable {x d m a b k e : ℕ}

def ladder (m : ℕ) := ∑ i : Fin m, i.val
def baseWeight (a b : ℕ) := ∑ j : Col a b, index j
def tailWeight (e k : ℕ) := k*e+ladder k
def tariff (d x k e : ℕ) := x*x-d*d+k*e

theorem ladder_eq (m : ℕ) : 2*ladder m + m = m*m := by
  rw [ladder,Fin.sum_univ_eq_sum_range (fun i => i),mul_comm,sum_range_id_mul_two]
  cases m <;> simp only [Nat.succ_sub_one,Nat.zero_sub] <;> ring

theorem base_eq (a b : ℕ) : baseWeight a b = ladder a+ladder b := by
  rw [baseWeight,Fintype.sum_sum_type]
  rfl

theorem sum_lower (s : Finset ℕ) :
    s.card*s.card ≤ 2*(∑ i ∈ s, i)+s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s h ih =>
    have hn : i ∉ s := fun hi => (h _ hi).false
    have hs : s ⊆ range i := fun j hj => mem_range.mpr (h j hj)
    have hc : s.card ≤ i := by simpa using card_le_card hs
    rw [card_insert_of_notMem hn,sum_insert hn]
    nlinarith only [hc,ih]

theorem tail_le (f : Fin k → Fin (e+k)) (hf : Function.Injective f) :
    (∑ i, (f i).val) ≤ tailWeight e k := by
  let g := fun i => e+k-1-(f i).val
  have hg : Function.Injective g := by
    intro i j h
    apply hf
    apply Fin.ext
    unfold g at h
    have := (f i).isLt
    have := (f j).isLt
    omega
  have hlo := sum_lower (univ.image g)
  rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hlo
  have ht : (∑ i, (f i).val)+(∑ i, g i)+k = k*(e+k) := by
    have ht : (∑ i, ((f i).val+g i+1)) = ∑ _ : Fin k, (e+k) := by
      exact sum_congr rfl fun i _ => by unfold g; have := (f i).isLt; omega
    simpa [sum_add_distrib] using ht
  unfold tailWeight
  nlinarith only [hlo,ht,ladder_eq k]

theorem price_identity (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hd : d ≤ x) (e : ℕ) :
    ladder m + tailWeight e k = baseWeight a b + tariff d x k e := by
  rw [base_eq,tailWeight,tariff]
  have hx : x*x-d*d+d*d=x*x := Nat.sub_add_cancel (Nat.mul_le_mul hd hd)
  have ha₂ := congrArg (fun i : ℕ => i*i) ha
  have hm₂ := congrArg (fun i : ℕ => i*i) hm
  have hb' : b*b + 2*d*(x+k) = (x+k)*(x+k)+d*d := by
    rw [←hb]
    ring
  nlinarith only [hx,ha,hb,hm,ha₂,hm₂,hb',ladder_eq a,ladder_eq b,
    ladder_eq m,ladder_eq k]

theorem square_identity (hd : d ≤ x) :
    ladder (x+d+(x-d)) = baseWeight (x+d) (x-d) + (x*x-d*d) := by
  have h := price_identity (a:=x+d) (b:=x-d) (k:=0) (m:=x+d+(x-d))
    (by omega) (by omega) (by omega) hd 0
  simpa [tailWeight,tariff,show ladder 0 = 0 by simp [ladder]] using h

end FS16Aster71
end
end

/- AsterWeight71 -/
section
/-! Weighted costs of Taylor determinants. A nonzero matrix term uses each
column once and therefore recovers every column shift. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ I : Type} [Field E] [Fintype I] [DecidableEq I] {w : σ → ℕ}
  {c s n d x a b r q i j : ℕ}

def Priced (w : σ → ℕ) (c s i j : ℕ) (p : MvPolynomial σ E) : Prop :=
  p ≠ 0 → j ≤ i ∧ WeightCap w ((i-j)*c+s) p

theorem price_det {M : Matrix I I (MvPolynomial σ E)} (u v h : I → ℕ)
    (hh : ∀ i j, Priced w c (h i) (u i) (v j) (M i j))
    (hu : (∑ i,u i) ≤ r + ∑ i,v i) (ht : (∑ i,h i) ≤ q) :
    WeightCap w (r*c+q) M.det := by
  rw [det_apply']
  refine WeightCap.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=σ) (R:=E))]
  refine WeightCap.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he]
    exact WeightCap.zero
  have hc (i : I) := hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  apply (WeightCap.prod (fun i _ => (hc i).2)).mono
  rw [sum_add_distrib,←sum_mul,Equiv.sum_comp π h]
  refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
  have hu' : (∑ i,(u (π i)-v i))+(∑ i,v i) ≤ r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  omega

structure Budget (w : σ → ℕ) (c s n : ℕ) (V W : Polynomial (MvPolynomial σ E)) : Prop where
  left : ∀ i < n, WeightCap w (i*c+s) (V.coeff i)
  right : ∀ i < n, WeightCap w (i*c+s) (W.coeff i)

variable {V W : Polynomial (MvPolynomial σ E)}

theorem price_shift (h : ∀ i < n, WeightCap w (i*c+s) (V.coeff i)) (hi : i < n) :
    Priced w c s i j ((V*Polynomial.X^j).coeff i) := by
  rw [coeff_mul_X_pow']
  split_ifs with hj
  · exact fun _ => ⟨hj,h _ (by omega)⟩
  exact fun hn => (hn rfl).elim

theorem Budget.row (h : Budget w c s n V W) (hi : i < n) (j : Col a b) :
    Priced w c s i (index j) (shiftRow V W i j) := by
  cases j with
  | inl j => exact price_shift h.left hi
  | inr j => exact price_shift h.right hi

theorem Budget.square (h : Budget w c s n V W) (hd : d ≤ x) (hn : 2*x ≤ n) :
    WeightCap w ((x*x-d*d)*c+2*x*s) (FS16Aster71.square V W (x+d) (x-d)).det := by
  refine price_det (fun i => (finSumFinEquiv i).val) index (fun _ => s)
    (fun i j => h.row ((finSumFinEquiv i).isLt.trans_le (by omega)) j) ?_ ?_
  · rw [Equiv.sum_comp finSumFinEquiv Fin.val]
    exact le_of_eq ((square_identity hd).trans (add_comm _ _))
  · rw [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      smul_eq_mul,show x+d+(x-d)=2*x by omega]

end FS16Aster71
end
end

/- AsterPanel71 -/
section
/-! Clearing a common denominator in all Taylor coefficients only rescales
the prescribed rows and columns. This holds after every specialization with
a nonzero denominator. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Polynomial Matrix Finset
open scoped Classical

variable {R E : Type} [CommRing R] [Field E] {m n a b k : ℕ}
  {φ : R →+* E} {D : R} {V W : Polynomial R} {P Q : Polynomial E}

structure Presents (φ : R →+* E) (D : R) (V W : Polynomial R)
    (P Q : Polynomial E) (m : ℕ) : Prop where
  unit : φ D ≠ 0
  left : ∀ i < m, φ (V.coeff i) = (φ D)^i * P.coeff i
  right : ∀ i < m, φ (W.coeff i) = (φ D)^i * Q.coeff i

def panel (D : R) (V W : Polynomial R) (a b m : ℕ) :
    Matrix (Fin m) (Col a b) R :=
  Matrix.of fun i j => D^index j * shiftRow V W i j

def weighed (D : R) (V W : Polynomial R) (a b : ℕ) :
    Matrix (Col a b) (Col a b) R :=
  Matrix.of fun i j => D^index j * square V W a b i j

theorem det_weighed :
    (weighed D V W a b).det =
      (∏ j : Col a b, D^index j) * (square V W a b).det :=
  Matrix.det_mul_row _ _

theorem short_shift (h : ∀ i < m, φ (V.coeff i) = (φ D)^i * P.coeff i)
    {i : ℕ} (hi : i < m) (j : ℕ) :
    φ (D^j * (V * Polynomial.X^j).coeff i) =
      (φ D)^i * (P * Polynomial.X^j).coeff i := by
  rw [coeff_mul_X_pow', coeff_mul_X_pow',map_mul,map_pow]
  by_cases hh : j ≤ i
  · rw [ite_eq_left hh,ite_eq_left hh,h _ (by omega),← mul_assoc,← pow_add,Nat.add_sub_of_le hh]
  rw [ite_eq_right hh,ite_eq_right hh,map_zero,mul_zero,mul_zero]

namespace Presents
variable (h : Presents φ D V W P Q n)

include h in
theorem row {i : ℕ} (hi : i < n) (j : Col a b) :
    φ (D^index j * shiftRow V W i j) = (φ D)^i * shiftRow P Q i j := by
  cases j with
  | inl j => exact short_shift h.left hi j
  | inr j => exact short_shift h.right hi j

include h in
theorem square_det (hn : a+b ≤ n) :
    φ (∏ j : Col a b, D^index j) * φ (square V W a b).det =
      (∏ i : Col a b, (φ D)^(finSumFinEquiv i).val) * (square P Q a b).det := by
  rw [← map_mul, ← det_weighed, RingHom.map_det,← det_mul_column]
  congr 1
  ext i j
  exact h.row ((finSumFinEquiv i).isLt.trans_le hn) j

include h in
theorem square_zero (hn : a+b ≤ n) :
    φ (square V W a b).det = 0 ↔ (square P Q a b).det = 0 := by
  have hd₁ : φ (∏ j : Col a b, D^index j) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ h.unit
  have hd₂ : (∏ i : Col a b, (φ D)^(finSumFinEquiv i).val) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ h.unit
  have hc := congrArg (· = 0) (h.square_det hn)
  simpa only [mul_eq_zero,hd₁,hd₂,false_or] using Iff.of_eq hc

include h in
theorem stack_det (hn : m ≤ n) (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (N : Matrix (Fin k) (Col a b) R) :
    φ (stackDet e (panel D V W a b m) N) =
      (∏ i : Fin m, (φ D)^i.val) * stackDet e (tableau P Q a b m) (N.map φ) := by
  let v : Fin m ⊕ Fin k → E := Sum.elim (fun i => (φ D)^i.val) (fun _ => 1)
  have hp : (∏ i : Fin m, (φ D)^i.val) = ∏ i, v i := by
    simp [Fintype.prod_sum_type,v]
  rw [hp,stackDet,stackDet, RingHom.map_det, ← det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i => exact h.row (i.isLt.trans_le hn) (e j)
  | inr i =>
    change φ (N i (e j)) = 1 * φ (N i (e j))
    simp

end Presents
end FS16Aster71
end
end

/- AsterLaplace71 -/
section
/-! Row expansion for rectangular completions. Terms with a repeated
selected row vanish. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Matrix Finset
open scoped Classical

variable {R I J U V : Type} [CommRing R] [Fintype I] [Fintype J] [Fintype V]
  [DecidableEq I] [DecidableEq J]

theorem stack_transpose (e : (I ⊕ J) ≃ U) (M : Matrix I U R) (N : Matrix J U R) :
    stackDet e M N = ((fromRows M N).submatrix id e).transpose.det :=
  (det_transpose _).symm

theorem stack_sum (e : (I ⊕ J) ≃ U) (M : Matrix I U R)
    (B : Matrix J V R) (A : Matrix V U R) :
    stackDet e M (B*A) =
      ∑ f : J → V, (∏ i, B i (f i)) * stackDet e M (A.submatrix f id) := by
  simp only [stack_transpose,det_apply',transpose_apply,submatrix_apply,id_eq,
    Fintype.prod_sum_type,fromRows_apply_inl,fromRows_apply_inr,Matrix.mul_apply]
  simp_rw [prod_univ_sum (fun _ : J => (univ : Finset V)) (fun j v => B j v * A v _),
    Fintype.piFinset_univ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib]
  ring

omit [Fintype V] in
theorem stack_repeat (e : (I ⊕ J) ≃ U) (M : Matrix I U R)
    (A : Matrix V U R) {f : J → V} (h : ¬Function.Injective f) :
    stackDet e M (A.submatrix f id) = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hij⟩ := h
  have hne : (Sum.inr i : I ⊕ J) ≠ Sum.inr j := fun hh => hij (Sum.inr.inj hh)
  unfold stackDet
  apply Matrix.det_zero_of_row_eq hne
  funext l
  simp only [submatrix_apply,id_eq,fromRows_apply_inr,he]

end FS16Aster71
end
end

/- AsterSelect71 -/
section
/-! Exact denominator removal on every selection of distinct extra rows.
No factorization of complementary minors is required. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Matrix Polynomial Finset
open scoped Classical

variable {R : Type} [CommRing R] {m n a b k t : ℕ}

theorem row_high (U V : Polynomial R) (j : Col a b) (i : ℕ) (hi : i < index j) :
    shiftRow U V i j = 0 := by
  cases j with
  | inl j =>
    change (U * Polynomial.X^(j:ℕ)).coeff i = 0
    rw [coeff_mul_X_pow',ite_eq_right (show ¬ j.val ≤ i from not_le.mpr hi)]
  | inr j =>
    change (V * Polynomial.X^(j:ℕ)).coeff i = 0
    rw [coeff_mul_X_pow',ite_eq_right (show ¬ j.val ≤ i from not_le.mpr hi)]

def selected (D : R) (U V : Polynomial R) (a b : ℕ) (f : Fin k → Fin n) :
    Matrix (Fin k) (Col a b) R :=
  Matrix.of fun i j => D^((f i).val-index j)*shiftRow U V (f i) j

theorem selected_entry (D : R) (U V : Polynomial R) (f : Fin k → Fin n)
    (i : Fin k) (j : Col a b) :
    D^index j * selected D U V a b f i j =
      D^(f i).val * tableau U V a b n (f i) j := by
  change D^index j * (D^((f i).val-index j)*shiftRow U V (f i) j) = _ * shiftRow U V (f i) j
  rcases le_or_gt (index j) (f i).val with h|h
  · rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]
  rw [row_high _ _ _ _ h,mul_zero,mul_zero,mul_zero]

theorem selected_scale (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q U V : Polynomial R) (f : Fin k → Fin n) :
    D^baseWeight a b * stackDet e (tableau P Q a b m) (selected D U V a b f) =
    D^(∑ i, (f i).val) * stackDet e (panel D P Q a b m)
      ((tableau U V a b n).submatrix f id) := by
  let g : Fin m ⊕ Fin k → R := Sum.elim (fun _ => 1) (fun i => D^(f i).val)
  let h : Fin m ⊕ Fin k → R := fun i => D^index (e i)
  have hg : D^(∑ i, (f i).val) = ∏ i, g i := by
    simp [g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
  have hh : D^baseWeight a b = ∏ i,h i := by
    unfold h baseWeight
    rw [prod_pow_eq_pow_sum,Equiv.sum_comp e index]
  rw [hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i =>
    change D^index (e j)*shiftRow P Q i (e j) = 1*(D^index (e j)*shiftRow P Q i (e j))
    rw [one_mul]
  | inr i => exact selected_entry D U V f i (e j)

def cleaned (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q U V : Polynomial R) (B : Matrix (Fin k) (Fin (t+k)) R) : R :=
  ∑ f : Fin k → Fin (t+k), if Function.Injective f then
    (∏ i, B i (f i)) * (D^(tailWeight t k - ∑ i, (f i).val) *
      stackDet e (tableau P Q a b m) (selected D U V a b f)) else 0

theorem cleaned_scale (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q U V : Polynomial R) (B : Matrix (Fin k) (Fin (t+k)) R) :
    D^baseWeight a b * cleaned e D P Q U V B =
      D^tailWeight t k * stackDet e (panel D P Q a b m) (B * tableau U V a b (t+k)) := by
  rw [cleaned,stack_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  split_ifs with hf
  · rw [mul_left_comm (D^baseWeight a b),mul_left_comm (D^baseWeight a b),selected_scale,
      ← mul_assoc (D^_) (D^_),← pow_add,Nat.sub_add_cancel (tail_le f hf),mul_left_comm]
  rw [stack_repeat _ _ _ hf,mul_zero,mul_zero,mul_zero]

end FS16Aster71
end
end

/- AsterTail71 -/
section
/-! Adjoined Taylor rows and a truncated scalar stream. On a shifted kernel,
a Taylor completion has determinant equal to a power of one evaluation. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Polynomial Matrix Finset
open scoped Classical

variable {E : Type} [Field E] {m n a b k : ℕ}

def pairColumns (U V : Polynomial E) {a b : ℕ} : Col a b → Polynomial E :=
  Sum.elim (fun j => U * Polynomial.X^(j:ℕ)) (fun j => V * Polynomial.X^(j:ℕ))

def completion (U V : Polynomial E) (L : Fin k → Polynomial E →ₗ[E] E) (a b : ℕ) :
    Matrix (Fin k) (Col a b) E :=
  Matrix.of fun i j => L i (pairColumns U V j)

def jetRow (c : E) (i : ℕ) : Polynomial E →ₗ[E] E :=
  lcoeff E i ∘ₗ taylor c

def jetBlock (P : Polynomial E) (c : E) (k : ℕ) : Matrix (Fin k) (Fin k) E :=
  Matrix.of fun i j => (taylor c (P * Polynomial.X^(j:ℕ))).coeff i

theorem block_det (P : Polynomial E) (c : E) (k : ℕ) :
    (jetBlock P c k).det = (eval c P)^k := by
  let L := Matrix.of fun i j : Fin k => (taylor c P * Polynomial.X^(j:ℕ)).coeff i
  let U := Matrix.of fun i j : Fin k => (taylor c (Polynomial.X^(j:ℕ) : Polynomial E)).coeff i
  have hL : L.IsLowerTriangular := by
    intro i j h
    change i.val < j.val at h
    rw [show L i j = _ from Matrix.of_apply _ _ _,coeff_mul_X_pow',ite_eq_right (by omega)]
  have hU : U.IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor,natDegree_X_pow]; exact h)
  have mU (i : Fin k) : U i i = 1 := by
    have h := coeff_taylor_natDegree c (Polynomial.X^(i:ℕ) : Polynomial E)
    rw [natDegree_X_pow,leadingCoeff_X_pow] at h
    exact h
  have mL (i : Fin k) : L i i = eval c P := by
    dsimp only [L,Matrix.of_apply]
    rw [coeff_mul_X_pow',ite_eq_left le_rfl, Nat.sub_self,taylor_coeff_zero]
  have h : jetBlock P c k = L*U := by
    ext i j
    rw [Matrix.mul_apply,jetBlock,Matrix.of_apply,taylor_mul]
    change _ = ∑ r : Fin k, (taylor c P * Polynomial.X^(r:ℕ)).coeff i *
      toFn k (taylor c (Polynomial.X^(j:ℕ) : Polynomial E)) r
    rw [row_sum,ofFn_comp_toFn_eq_id_of_natDegree_lt
      (by rw [natDegree_taylor,natDegree_X_pow]; exact j.isLt)]
  rw [h,det_mul,det_of_isLowerTriangular L hL,det_of_isUpperTriangular hU]
  simp [mL,mU]

theorem functional_sum (L : Polynomial E →ₗ[E] E) (P : Polynomial E) (v : Fin a → E) :
    ∑ j : Fin a, L (P * Polynomial.X^(j:ℕ)) * v j =
      L (P * Polynomial.ofFn a v) := by
  rw [ofFn_eq_sum_monomial,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul,mul_comm]

theorem functional_pair (L : Polynomial E →ₗ[E] E) (U V : Polynomial E)
    (v : Col a b → E) :
    (fun j => L (pairColumns U V j)) ⬝ᵥ v = L (U * leftPoly v + V * rightPoly v) := by
  rw [dotProduct,Fintype.sum_sum_type,map_add]
  exact congrArg₂ (· + ·) (functional_sum L U (v ∘ Sum.inl)) (functional_sum L V (v ∘ Sum.inr))

theorem completion_mul (A B U V : Polynomial E) (L : Fin k → Polynomial E →ₗ[E] E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b) (i j : Fin k) :
    (completion U V L a b * shifts A B a b k) i j =
      L i ((U*A+V*B)*Polynomial.X^(j:ℕ)) := by
  let v := (shifts A B a b k).col j
  have hA : leftPoly v = A*Polynomial.X^(j:ℕ) := by
    change ofFn a (toFn a (A*Polynomial.X^(j:ℕ))) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
  have hB : rightPoly v = B*Polynomial.X^(j:ℕ) := by
    change ofFn b (toFn b (B*Polynomial.X^(j:ℕ))) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
  change (fun j => L i (pairColumns U V j)) ⬝ᵥ v = _
  rw [functional_pair,hA,hB,add_mul,mul_assoc,mul_assoc V]

theorem jet_completion (A B U V : Polynomial E) (c : E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b) :
    (completion U V (fun i : Fin k => jetRow c i) a b * shifts A B a b k).det =
      (eval c (U*A+V*B))^k := by
  rw [←block_det]
  congr 1
  ext i j
  exact completion_mul A B U V _ ha hb i j

end FS16Aster71
end
end

/- AsterStream71 -/
section
/-! A single truncated scalar series can be used in all the adjoined rows.
The alternative presentations agree on the shift kernel to every requested
Taylor order. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Polynomial Matrix Finset
open scoped Classical

variable {E F : Type} [Field E] [Field F] {m n a b k : ℕ}

def trim (n : ℕ) : Polynomial E →ₗ[E] Polynomial E := ofFn n ∘ₗ toFn n

theorem trim_coeff (P : Polynomial E) {i : ℕ} (hi : i<n) :
    (trim n P).coeff i = P.coeff i := by
  rw [trim,LinearMap.comp_apply,ofFn_coeff_eq_val_of_lt _ hi]
  rfl

theorem trim_high (P : Polynomial E) {i : ℕ} (hi : n ≤ i) :
    (trim n P).coeff i = 0 := ofFn_coeff_eq_zero_of_ge _ hi

theorem trim_map (P : Polynomial E) (φ : E →+* F) :
    (trim n P).map φ = trim n (P.map φ) := by
  ext i
  rw [coeff_map]
  by_cases hi : i < n
  · rw [trim_coeff _ hi,trim_coeff _ hi,coeff_map]
  rw [trim_high _ (le_of_not_gt hi),trim_high _ (le_of_not_gt hi),map_zero]

theorem trim_low {P : Polynomial E} (h : P.natDegree < n) :
    trim n P = P := ofFn_comp_toFn_eq_id_of_natDegree_lt h

theorem trim_dvd {P Q : Polynomial E} (h : Polynomial.X^n ∣ P-Q) :
    trim n P = trim n Q := by
  ext i
  by_cases hi : i < n
  · have hh := X_pow_dvd_iff.mp h i hi
    rw [trim_coeff _ hi,trim_coeff _ hi]
    rwa [coeff_sub,sub_eq_zero] at hh
  rw [trim_high _ (le_of_not_gt hi),trim_high _ (le_of_not_gt hi)]

theorem trim_dvd_self (P : Polynomial E) : Polynomial.X^n ∣ P-trim n P := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub,trim_coeff _ hi,sub_self]

def stream (U V : Polynomial E) (c : E) (a b n k : ℕ) :=
  completion U V (fun i : Fin k => jetRow c i ∘ₗ trim n) a b

theorem stream_entry (U V : Polynomial E) (c : E) (i : Fin k) (j : Col a b) :
    stream U V c a b n k i j =
      ∑ l : Fin n, jetRow c i (Polynomial.X^(l:ℕ)) * shiftRow U V l j := by
  change jetRow c i (ofFn n (toFn n (pairColumns U V j))) = _
  rw [ofFn_eq_sum_monomial,map_sum]
  apply sum_congr rfl
  intro l _
  rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
  cases j <;> rfl

theorem pairColumns_map (U V : Polynomial E) (φ : E →+* F) (j : Col a b) :
    (pairColumns U V j).map φ = pairColumns (U.map φ) (V.map φ) j := by
  cases j <;> simp [pairColumns]

theorem stream_map (U V : Polynomial E) (c : E) (φ : E →+* F) :
    (stream U V c a b n k).map φ =
      stream (U.map φ) (V.map φ) (φ c) a b n k := by
  ext i j
  change φ ((taylor c (trim n (pairColumns U V j))).coeff i) =
    (taylor (φ c) (trim n (pairColumns (U.map φ) (V.map φ) j))).coeff i
  rw [← coeff_map,map_taylor,trim_map,pairColumns_map]

theorem jet_map (U V : Polynomial E) (c : E) (φ : E →+* F) :
    (completion U V (fun i : Fin k => jetRow c i) a b).map φ =
      completion (U.map φ) (V.map φ) (fun i => jetRow (φ c) i) a b := by
  ext i j
  change φ ((taylor c (pairColumns U V j)).coeff i) =
    (taylor (φ c) (pairColumns (U.map φ) (V.map φ) j)).coeff i
  rw [← coeff_map,map_taylor,pairColumns_map]

theorem stream_det (A B U V G : Polynomial E) (c : E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (hz : G.natDegree+k ≤ n) (he : Polynomial.X^n ∣ U*A+V*B-G) :
    (stream U V c a b n k * shifts A B a b k).det = (eval c G)^k := by
  rw [←block_det]
  congr 1
  ext i j
  rw [stream,completion_mul _ _ _ _ _ ha hb,LinearMap.comp_apply]
  have hd : Polynomial.X^n ∣ (U*A+V*B)*Polynomial.X^(j:ℕ)-G*Polynomial.X^(j:ℕ) := by
    rw [←sub_mul]
    exact dvd_mul_of_dvd_left he _
  rw [trim_dvd hd,trim_low (natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega))]
  rfl

end FS16Aster71
end
end

/- AsterCost71 -/
section
/-! The cleaned determinant has a charge of one short block per additional row. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] {w : σ → ℕ} {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {d x k a b m n t c s : ℕ}

def jetMatrix (u : E) (k n : ℕ) : Matrix (Fin k) (Fin n) E :=
  Matrix.of fun i j => jetRow u i (Polynomial.X^(j:ℕ))

theorem shift_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (U V : Polynomial R) (i : ℕ) (j : Col a b) :
    shiftRow (U.map φ) (V.map φ) i j = φ (shiftRow U V i j) := by
  cases j <;> simp [shiftRow,←coeff_map]

theorem stream_matrix (U V : Polynomial E) (u : E) :
    (jetMatrix u k n).map MvPolynomial.C *
      tableau (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b n =
      (stream U V u a b n k).map (MvPolynomial.C (σ := σ)) := by
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.map_apply,stream_entry,map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul,tableau,Matrix.of_apply,shift_map]
  rfl

def witness (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (t : ℕ) (U V : Polynomial E) (u : E) :=
  cleaned e D P Q (U.map MvPolynomial.C) (V.map MvPolynomial.C)
    ((jetMatrix u k (t+k)).map MvPolynomial.C)

theorem witness_scale (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (U V : Polynomial E) (u : E) :
    D^baseWeight a b * witness e D P Q t U V u =
      D^tailWeight t k * stackDet e (panel D P Q a b m)
        ((stream U V u a b (t+k) k).map MvPolynomial.C) := by
  rw [witness,cleaned_scale,stream_matrix]

theorem selected_price (hD : WeightCap w c D) (U V : Polynomial E)
    (f : Fin k → Fin n) (i : Fin k) (j : Col a b) :
    Priced w c 0 (f i) (index j)
      (selected D (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b f i j) := by
  rw [selected,Matrix.of_apply,shift_map]
  intro h
  refine ⟨?_,(hD.pow _).mul (WeightCap.const _)⟩
  by_contra! hn
  rw [row_high _ _ _ _ hn,map_zero,mul_zero] at h
  contradiction

theorem Budget.selected (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (U V : Polynomial E) (hm : m ≤ n)
    {r : ℕ} (f : Fin k → Fin (t+k))
    (hur : ladder m + (∑ i, (f i).val) ≤ r+baseWeight a b) :
    WeightCap w (r*c+m*s)
      (stackDet e (tableau P Q a b m)
        (FS16Aster71.selected D (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b f)) := by
  let L : Fin m ⊕ Fin k → ℕ := Sum.elim Fin.val (fun i => (f i).val)
  let J : Fin m ⊕ Fin k → ℕ := Sum.elim (fun _ => s) (fun _ => 0)
  refine price_det L (fun i => index (e i)) J ?_ ?_ ?_
  · rintro (i|i) j
    · exact h.row (i.isLt.trans_le hm) (e j)
    · exact selected_price hD U V f i (e j)
  · rw [Equiv.sum_comp e index,Fintype.sum_sum_type]
    exact hur
  · simp [J,Fintype.sum_sum_type]

theorem Budget.witness (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (U V : Polynomial E) (u : E)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n) :
    WeightCap w (tariff d x k t*c+m*s) (FS16Aster71.witness e D P Q t U V u) := by
  unfold FS16Aster71.witness cleaned
  refine WeightCap.sum fun f _ => ?_
  split_ifs with hf
  · rw [show (∏ i, ((jetMatrix u k (t+k)).map (MvPolynomial.C (σ:=σ))) i (f i)) =
        MvPolynomial.C (∏ i, jetMatrix u k (t+k) i (f i)) by simp [map_prod]]
    refine WeightCap.scal ?_ _
    let l := tailWeight t k-∑ i,(f i).val
    have hl : l + (∑ i,(f i).val) = tailWeight t k := Nat.sub_add_cancel (tail_le f hf)
    have hl' : l ≤ tariff d x k t := by
      let g := fun i => (f i).val
      have hg : Function.Injective g := fun _ _ h => hf (Fin.ext h)
      have hs := sum_lower (univ.image g)
      rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hs
      dsimp only [g] at hs
      unfold tailWeight at hl
      unfold tariff
      have := ladder_eq k
      omega
    have hr : ladder m + (∑ i,(f i).val) ≤ tariff d x k t-l +baseWeight a b := by
      have := price_identity ha hb hm hd t
      omega
    have hp := (hD.pow l).mul (h.selected hD e U V hn f hr)
    exact hp.mono (by rw [←add_assoc,←add_mul,Nat.add_sub_of_le hl'])
  exact WeightCap.zero

end FS16Aster71
end
end

/- AsterDefect71 -/
section
/-! A coefficient factorization handles both the square and the extended
Taylor systems. Extra rows can be left free at the cost of their number. -/

set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical

variable {E σ I J U V : Type} [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
  {d m : ℕ} {a : σ → E}

local notation "R" => MvPolynomial σ E

theorem rank_defect {M : Matrix I I R} (P : U → I → E) (Q : U → I → E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = ∑ l, P l i * Q l j)
    (he : Fintype.card U + m ≤ Fintype.card I) :
    M.det ∈ thick a m := by
  let v := (Fintype.equivFin I).symm
  let u := (Fintype.equivFin U).symm
  rw [←det_submatrix_equiv_self v M]
  refine Koala73.Window.defect (fun l i => P (u l) (v i))
    (fun l j => Q (u l) (v j)) (fun i j => ?_) he
  rw [submatrix_apply,h]
  exact (Equiv.sum_comp u (fun l => P l (v i) * Q l (v j))).symm

theorem coefficient_identity (L : Polynomial E →ₗ[E] E) {P : Polynomial E}
    (h : P.natDegree < d) :
    L P = ∑ i : Fin d, L (Polynomial.X^(i:ℕ)) * P.coeff i := by
  conv => lhs; rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt h,ofFn_eq_sum_monomial]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul,mul_comm]
  rfl

theorem row_defect {M : Matrix I I R} (L : I → Polynomial E →ₗ[E] E) (P : I → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I) :
    M.det ∈ thick a m := by
  refine rank_defect (fun (l : Fin d) i => L i (Polynomial.X^(l:ℕ)))
    (fun l j => (P j).coeff l) (fun i j => ?_) (by rwa [Fintype.card_fin])
  rw [h]
  exact coefficient_identity _ (hp _)

theorem stack_defect (e : (I ⊕ J) ≃ V) {M : Matrix I V R} (N : Matrix J V R)
    (L : I → Polynomial E →ₗ[E] E) (P : V → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I) :
    stackDet e M N ∈ thick a m := by
  let A : Fin d ⊕ J → I ⊕ J → E := Sum.elim
    (fun l => Sum.elim (fun i => L i (Polynomial.X^(l:ℕ))) (fun _ => 0))
    (fun l => Sum.elim (fun _ => 0) (fun j => if l=j then 1 else 0))
  let B : Fin d ⊕ J → I ⊕ J → E := Sum.elim (fun l j => (P (e j)).coeff l)
    (fun i j => MvPolynomial.eval a (N i (e j)))
  refine rank_defect A B (fun i j => ?_) (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  cases i with
  | inl i =>
    change MvPolynomial.eval a (M i (e j)) = _
    rw [h,Fintype.sum_sum_type]
    simp only [A,B,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
    exact coefficient_identity _ (hp _)
  | inr i =>
    change MvPolynomial.eval a (N i (e j)) = _
    simp [A,B,Fintype.sum_sum_type,ite_mul]

theorem stack_full_defect (e : (I ⊕ J) ≃ V) {M : Matrix I V R} {N : Matrix J V R}
    (L : I → Polynomial E →ₗ[E] E) (W : J → Polynomial E →ₗ[E] E) (P : V → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hw : ∀ i j, MvPolynomial.eval a (N i j) = W i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I+Fintype.card J) :
    stackDet e M N ∈ thick a m := by
  refine row_defect (Sum.elim L W) (P ∘ e) (fun i j => ?_) (fun j => hp _)
    (by rwa [Fintype.card_sum])
  cases i with
  | inl i => exact h i _
  | inr i => exact hw i _

end FS16Aster71
end
end

/- AsterOrder71 -/
section
/-! Rank defects of the square and rectangular systems, including the full
additional order at a miss. -/

set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical

variable {E σ : Type} [Field E] {m n a b k d r : ℕ} {s : σ → E}

variable {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)} {P Q H : Polynomial E}

def factorRow (c : E) (H : Polynomial E) (i : ℕ) : Polynomial E →ₗ[E] E :=
  c^i • (lcoeff E i ∘ₗ LinearMap.mulLeft E H)

structure Short (P Q : Polynomial E) (a b d : ℕ) : Prop where
  left : P.natDegree + a ≤ d
  right : Q.natDegree + b ≤ d

theorem Short.bound (h : Short P Q a b d) (j : Col a b) :
    (pairColumns P Q j).natDegree < d := by
  cases j with
  | inl j =>
    change (P*Polynomial.X^(j:ℕ)).natDegree < _
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];have := h.left;omega)
  | inr j =>
    change (Q*Polynomial.X^(j:ℕ)).natDegree < _
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];have := h.right;omega)

namespace Trace

theorem factors (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    {i : ℕ} (hi : i < n) (j : Col a b) :
    MvPolynomial.eval s (D^index j * shiftRow V W i j) =
      factorRow (MvPolynomial.eval s D) H i (pairColumns P Q j) := by
  rw [h.row hi]
  cases j with
  | inl j =>
    change _ * ((H*P)*Polynomial.X^(j:ℕ)).coeff i =
      _ * (H*(P*Polynomial.X^(j:ℕ))).coeff i
    rw [mul_assoc]
  | inr j =>
    change _ * ((H*Q)*Polynomial.X^(j:ℕ)).coeff i =
      _ * (H*(Q*Polynomial.X^(j:ℕ))).coeff i
    rw [mul_assoc]

theorem square_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : a+b ≤ n) (hd : Short P Q a b d) (he : d+r ≤ a+b) :
    (square V W a b).det ∈ thick s r := by
  have hne : MvPolynomial.eval s (∏ j : Col a b, D^index j) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ h.unit
  apply Koala73.Window.cancel hne
  rw [←det_weighed]
  refine row_defect (fun i => factorRow (MvPolynomial.eval s D) H (finSumFinEquiv i))
    (pairColumns P Q) (fun i j => factors h ((finSumFinEquiv i).isLt.trans_le hn) _)
    hd.bound (by simpa using he)

theorem stack_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : m ≤ n) (hd : Short P Q a b d) (he : d+r ≤ m)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (N : Matrix (Fin k) (Col a b) (MvPolynomial σ E)) :
    stackDet e (panel D V W a b m) N ∈ thick s r := by
  refine stack_defect e N (fun i => factorRow (MvPolynomial.eval s D) H i)
    (pairColumns P Q) (fun i j => factors h (i.isLt.trans_le hn) _) hd.bound ?_
  simpa using he

theorem miss_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : m ≤ n) (hd : Short P Q a b d) (he : d+r ≤ m+k)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (c : E) :
    stackDet e (panel D V W a b m)
      ((completion P Q (fun i : Fin k => jetRow c i) a b).map MvPolynomial.C) ∈
        thick s r := by
  refine stack_full_defect e (fun i => factorRow (MvPolynomial.eval s D) H i)
    (fun i => jetRow c i) (pairColumns P Q) (fun i j => factors h (i.isLt.trans_le hn) _)
    (fun i j => ?_) hd.bound (by simpa using he)
  rw [Matrix.map_apply,MvPolynomial.eval_C]
  rfl

end Trace
end FS16Aster71
end
end

/- AsterCommon71 -/
section
/-! Matching row completions on a prime suffices for a local order bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r : ℕ} {s : σ → E}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}

def Near (φ : MvPolynomial σ E →+* F) (s : σ → E) (n : ℕ)
    (P : MvPolynomial σ E) : Prop :=
  P ∈ RingHom.ker φ ⊔ thick s n

theorem Near.cancel {p q : MvPolynomial σ E} (h : Near φ s n (q*p))
    (hu : MvPolynomial.eval s q ≠ 0) : Near φ s n p := by
  induction n with
  | zero =>
    apply Ideal.mem_sup_right
    exact in_thick.mpr fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have h₀ := ih ((sup_le_sup_left (thick_anti s (Nat.le_succ n)) _) h)
    have hv : MvPolynomial.C (MvPolynomial.eval s q)-q ∈ thick s 1 := by
      rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
    obtain ⟨u,hu',v,hv',he⟩ := Submodule.mem_sup.mp h₀
    have h₁ : Near φ s (n+1) (p*(MvPolynomial.C (MvPolynomial.eval s q)-q)) := by
      rw [←he,add_mul]
      exact Submodule.mem_sup.mpr
        ⟨_,Ideal.mul_mem_right _ _ hu',_,thick_mul hv' hv,rfl⟩
    have h₂ := Ideal.mul_mem_left (RingHom.ker φ ⊔ thick s (n+1))
      (MvPolynomial.C ((MvPolynomial.eval s q)⁻¹)) (Ideal.add_mem _ h₁ h)
    rwa [mul_comm p,sub_mul,sub_add_cancel,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,
      map_one,one_mul] at h₂

theorem near_of_equal {p q : MvPolynomial σ E}
    (he : φ p = φ q) (h : q ∈ thick s n) : Near φ s n p := by
  have hh : p-q ∈ RingHom.ker φ := by rw [RingHom.mem_ker,map_sub,he,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,hh,_,h,sub_add_cancel _ _⟩

structure Common (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (D : MvPolynomial σ E)
    (P Q : Polynomial (MvPolynomial σ E)) (A B : Polynomial F) where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  unit : φ D ≠ 0
  capA : A.natDegree+k ≤ a
  capB : B.natDegree+k ≤ b
  c : F
  ne : c ≠ 0
  mul : ∀ N : Matrix (Fin k) (Col a b) E,
    φ (stackDet e (panel D P Q a b m) (N.map MvPolynomial.C)) =
      c * (N.map ρ * shifts A B a b k).det

theorem Primitive.common (p : Primitive V W d x n)
    (hφ : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (h : Presents φ D P Q V W r)
    (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hr : m ≤ r) (hk : 0 < k)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) :
    Nonempty (Common φ ρ e D P Q p.A p.B) := by
  obtain ⟨c,hc,H⟩ := p.multiplier hv ha hb hm hp hk e
  let g := ∏ i : Fin m, (φ D)^i.val
  have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ h.unit
  refine ⟨⟨hφ,h.unit,by have := p.capA;omega,by have := p.capB;omega,
    g*c,mul_ne_zero hg hc,fun N => ?_⟩⟩
  have hmap : (N.map (MvPolynomial.C (σ:=σ))).map φ = N.map ρ :=
    Matrix.ext fun i j => hφ _
  rw [h.stack_det hr,hmap,H,←mul_assoc]

namespace Common
variable (h : Common φ ρ e D P Q A B)

include h in
theorem jet (U V : Polynomial E) (u : E) :
    φ (stackDet e (panel D P Q a b m)
      ((completion U V (fun i : Fin k => jetRow u i) a b).map MvPolynomial.C)) =
      h.c * (eval (ρ u) (U.map ρ*A+V.map ρ*B))^k := by
  rw [h.mul,jet_map,jet_completion _ _ _ _ _ h.capA h.capB]

include h in
theorem value (U V : Polynomial E) (u : E) (G : Polynomial F)
    (hg : G.natDegree ≤ t)
    (hv : Polynomial.X^(t+k) ∣ U.map ρ*A+V.map ρ*B-G) :
    φ (D^baseWeight a b * witness e D P Q t U V u) =
      (φ D)^tailWeight t k * (h.c * (eval (ρ u) G)^k) := by
  rw [witness_scale,map_mul,map_pow,h.mul,stream_map,
    stream_det _ _ _ _ G _ h.capA h.capB (Nat.add_le_add_right hg _) hv]

include h in
theorem proper (U V : Polynomial E) (u : E) (G : Polynomial F)
    (hg : G.natDegree ≤ t) (hne : eval (ρ u) G ≠ 0)
    (hv : Polynomial.X^(t+k) ∣ U.map ρ*A+V.map ρ*B-G) :
    φ (witness e D P Q t U V u) ≠ 0 := by
  intro hh
  have he := h.value U V u G hg hv
  rw [map_mul,hh,mul_zero] at he
  exact mul_ne_zero (pow_ne_zero _ h.unit)
    (mul_ne_zero h.ne (pow_ne_zero _ hne)) he.symm

include h in
theorem at_miss (U V L M H : Polynomial E) (u : E) (G : Polynomial F)
    (hg : G.natDegree ≤ t)
    (hv : Polynomial.X^(t+k) ∣ U.map ρ*A+V.map ρ*B-G)
    (hz : Presents (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
    (hn : m ≤ n) (hd : Short L M a b d) (he : d+r ≤ m+k)
    {l : E} (hl : l ≠ 0)
    (ha : eval (ρ u) (L.map ρ*A+M.map ρ*B) = ρ l * eval (ρ u) G) :
    Near φ s r (witness e D P Q t U V u) := by
  apply Near.cancel (q:=MvPolynomial.C (l^k)*D^baseWeight a b) _
    (by rw [map_mul,MvPolynomial.eval_C,map_pow]
        exact mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hz.unit))
  rw [mul_assoc]
  refine near_of_equal ?_ (Ideal.mul_mem_left _ (D^tailWeight t k)
    (Trace.miss_order hz hn hd he e u))
  rw [map_mul,h.coeff,h.value U V u G hg hv,map_mul,map_pow,h.jet,ha,map_pow,mul_pow]
  ring

end Common

theorem witness_at_hit {L M H : Polynomial E} (U V : Polynomial E) (u : E)
    (hz : Presents (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
    (hn : m ≤ n) (hd : Short L M a b d) (he : d+r ≤ m) :
    witness e D P Q t U V u ∈ thick s r := by
  apply Koala73.Window.cancel (B:=D^baseWeight a b)
    (by rw [map_pow];exact pow_ne_zero _ hz.unit)
  rw [witness_scale]
  exact Ideal.mul_mem_left _ _ (Trace.stack_order hz hn hd he e _)

end FS16Aster71
end
end

/- AsterTransfer71 -/
section
/-! The short scalar series in the recovered basis can be formed by taking
an arbitrary finite jet of the inverse of the full grid locator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical

variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J] {x w : J → E}
  {s : Finset J} {D n t k : ℕ} {ρ : E →+* F} {A B : Polynomial F}

theorem locator_map (ρ : E →+* F) :
    (locator x s).map ρ = locator (ρ ∘ x) s := by
  rw [locator,locator,Polynomial.map_prod]
  exact prod_congr rfl fun i _ => by rw [Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Function.comp_apply]

theorem locator_unit (hx : ∀ i, x i ≠ 0) (n : ℕ) :
    ∃ H : Polynomial E, Polynomial.X^n ∣ H*locator x univ-1 := by
  have h0 : ¬ Polynomial.X ∣ locator x univ := by
    intro h
    obtain ⟨G,hY⟩ := h
    have hn : eval 0 (locator x univ) ≠ 0 := by
      rw [locator,eval_prod]
      exact prod_ne_zero_iff.mpr fun i _ => by rw [eval_sub,eval_X,eval_C,zero_sub];exact neg_ne_zero.mpr (hx _)
    exact hn (by rw [hY,eval_mul,eval_X,zero_mul])
  have h : IsCoprime (Polynomial.X^n) (locator x univ) :=
    ((prime_X.irreducible.isCoprime_or_dvd _).resolve_right h0).pow_left
  obtain ⟨U,H,he⟩ := h
  refine ⟨H,-U,?_⟩
  linear_combination he

namespace Duo

def functional (g : Duo x w s D) (i : J) (P Q : Polynomial E) :=
  C (eval (x i) g.Q)*(P*g.S-Q*g.R) + C (eval (x i) g.S)*(g.P*Q-g.Q*P)

namespace Residual
variable {d : Duo x w univ D} {g : Duo x w s D} (h : d.Residual g ρ A B t)

def scalar (i : J) : Polynomial F :=
  C (ρ (eval (x i) g.Q))*h.L + C (ρ (eval (x i) g.S))*h.M

theorem scalar_cap (i : J) : (h.scalar i).natDegree ≤ t :=
  (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h.capL)
    ((natDegree_C_mul_le ..).trans h.capM))

theorem at_site (i : J) :
    eval (ρ (x i)) (d.mixQ ρ A B) =
     ρ (eval (x i) (locator x sᶜ)) * eval (ρ (x i)) (h.scalar i) := by
  rw [h.den,eval_mul,←locator_map,eval_map_apply,scalar,eval_add,eval_add,eval_mul,eval_mul,
    eval_mul,eval_mul,eval_C,eval_C,eval_map_apply,eval_map_apply]
  ring

theorem live {i : J} (hi : i ∈ s) : eval (ρ (x i)) (h.scalar i) ≠ 0 := by
  intro he
  exact h.sites i hi (by rw [h.at_site i,he,mul_zero])

theorem identity (i : J) :
    (g.functional i d.P d.Q).map ρ*A+(g.functional i d.R d.S).map ρ*B =
      (locator x univ).map ρ * h.scalar i := by
  have hg : (locator x univ).map ρ =
      locator (ρ ∘ x) sᶜ * (g.P.map ρ*g.S.map ρ-g.Q.map ρ*g.R.map ρ) := by
    rw [←Polynomial.map_mul,←Polynomial.map_mul,←Polynomial.map_sub,g.det,
      ←locator_map,←Polynomial.map_mul]
    congr 1
    unfold locator
    rw [mul_comm,prod_mul_prod_compl]
  have hp : d.P.map ρ*A+d.R.map ρ*B = _ := h.num
  have hq : d.Q.map ρ*A+d.S.map ρ*B = _ := h.den
  rw [hg,scalar]
  simp only [functional,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C]
  linear_combination
    (C (ρ (eval (x i) g.Q))*g.S.map ρ-C (ρ (eval (x i) g.S))*g.Q.map ρ)*hp +
    (C (ρ (eval (x i) g.S))*g.P.map ρ-C (ρ (eval (x i) g.Q))*g.R.map ρ)*hq

theorem make (hx : ∀ i, x i ≠ 0) (i : J) (n : ℕ) :
    ∃ U V : Polynomial E, Polynomial.X^n ∣ U.map ρ*A+V.map ρ*B-h.scalar i := by
  obtain ⟨H,T,hT⟩ := locator_unit hx n
  refine ⟨H*g.functional i d.P d.Q,H*g.functional i d.R d.S, T.map ρ * h.scalar i,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_mul,mul_assoc,mul_assoc,←mul_add,h.identity,
    ←mul_assoc,←sub_one_mul,←Polynomial.map_mul,←Polynomial.map_one ρ,
    ←Polynomial.map_sub,hT,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,mul_assoc]

end Residual
end Duo
end FS16Aster71
end
end

/- AsterLive71 -/
section
/-! The shifted interpolation basis provides the short column factors,
and the true locator provides a matching minor at every miss. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {z : K} {ι : K →+* E} {u : E}
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s 132062}
  {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
  {j : σ → E} {A B : Polynomial F} {n t y a k m : ℕ}

theorem basic_order {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
    {H L M : Polynomial E} {j : σ → E} {n y d δ : ℕ}
    (h : Presents (MvPolynomial.eval j) D V W (H*L) (H*M) n)
    (hn : 2*y ≤ n) (hd : d ≤ δ) (hy : δ ≤ y)
    (hs : Short L M (y+d) (y-d) (y+δ)) :
    (FS16Aster71.square V W (y+d) (y-d)).det ∈ thick j (y-δ) := by
  exact Trace.square_order h (by omega) hs (by omega)

namespace Family.Basis

def Sample (b : f.Basis) (ι : K →+* E) (u : E) (D : MvPolynomial σ E)
    (V W : Polynomial (MvPolynomial σ E)) (n : ℕ) (z : K) (j : σ → E) : Prop :=
  Presents (MvPolynomial.eval j) D V W
    (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n

theorem Sample.present (h : b.Sample ι u D V W n z j) (l : b.Locator z) :
    Presents (MvPolynomial.eval j) D V W
      (translate ι u (f.hitLoc z)*translate ι u l.M)
      (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n := by
  rw [←translate_mul,←translate_mul,←l.splitL,←l.splitR]
  exact h

theorem Locator.short (l : b.Locator z) (ι : K →+* E) (u : E) (hy : b.d ≤ y) :
    Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18788) := by
  constructor
  · rw [translate_degree]
    have := l.heightM
    omega
  rw [translate_degree,natDegree_neg]
  have := l.heightL
  omega

theorem Sample.square (h : b.Sample ι u D V W n z j) (hz : z ∈ f.labels)
    {δ : ℕ} (hδ : 18788=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    (FS16Aster71.square V W (y+b.d) (y-b.d)).det ∈ thick j (y-δ) := by
  let l : b.Locator z := Classical.choice (b.exists_locator hz)
  have hb : b.d ≤ δ := b.range.trans_eq hδ
  have hd := hb.trans hy
  have hs := l.short ι u hd
  rw [hδ] at hs
  exact basic_order (Sample.present h l) hn hb hy hs

theorem Locator.matched (l : b.Locator z)
    (r : (b.shift ι u).Residual (g.shift ι u) ρ A B t)
    {i : I} (hi : i ∈ s) (hm : i ∈ f.misses z) :
    ∃ c : E, c ≠ 0 ∧
      eval (ρ (nodeAt ι u i)) ((translate ι u l.M).map ρ*A + (translate ι u (-l.L)).map ρ*B) =
        ρ c * eval (ρ (nodeAt ι u i)) (r.scalar i) := by
  obtain ⟨c,hc,hM,hL⟩ := l.miss_proportional hm
  have hne : eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ) ≠ 0 := by
    intro he
    exact (mem_compl.mp ((locator_eval _ _ (nodeAt_inj ι u) _).mp he)) hi
  refine ⟨ι c * eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ),
    mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
  rw [map_mul,mul_assoc]
  refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.at_site i))
  change _ = ρ (ι c) * eval (ρ (nodeAt ι u i))
    ((translate ι u b.Q).map ρ*A + (translate ι u b.S).map ρ*B)
  simp only [eval_add,eval_mul,eval_map_apply,nodeAt,translate_eval,eval_neg,hM,hL,map_mul]
  ring

end Family.Basis
end FS16Aster71
end
end

/- AsterGeneric71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

theorem moving_first {P Q : Polynomial E} (h : ∀ c, v ≠ ρ c)
    (hp : eval 0 Q = 0 → eval 0 P ≠ 0)
    (hv : eval 0 V = eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)) :
    ¬ Polynomial.X ∣ V := by
  intro hd
  obtain ⟨G,hG⟩ := hd
  rw [hG,eval_mul,eval_X,zero_mul] at hv
  have h₀ (U : Polynomial E) : eval 0 (U.map ρ) = ρ (eval 0 U) := by
    simpa only [map_zero] using eval_map_apply (p:=U) ρ 0
  rw [h₀,h₀] at hv
  by_cases hq : eval 0 Q = 0
  · rw [hq,map_zero,mul_zero,sub_zero] at hv
    exact (map_ne_zero_iff ρ ρ.injective).mpr (hp hq) hv.symm
  apply h (eval 0 P/eval 0 Q)
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq)]
  exact (sub_eq_zero.mp hv.symm).symm

structure Generic (b : f.Basis) (ι : K →+* E) (u : E)
    (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (V W : Polynomial F) (v : F) (n : ℕ) : Prop where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  fresh : ∀ i, nodeAt ι u i ≠ 0
  moving : ∀ c, v ≠ ρ c
  presents : Presents φ D P Q V W n
  left : eval 0 V = eval 0 ((b.shift ι u).P.map ρ) - v*eval 0 ((b.shift ι u).Q.map ρ)
  right : eval 0 W = eval 0 ((b.shift ι u).R.map ρ) - v*eval 0 ((b.shift ι u).S.map ρ)

namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)

include h in
theorem liveL : ¬ Polynomial.X ∣ V := by
  refine moving_first h.moving ?_ h.left
  intro hq hp
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hp,hq,zero_mul,zero_mul,sub_zero]

include h in
theorem liveR : ¬ Polynomial.X ∣ W := by
  refine moving_first h.moving ?_ h.right
  intro hs hr
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hs,hr,mul_zero,mul_zero,sub_zero]

end Generic
end FS16Aster71
end
end

/- AsterWitness71 -/
section
/-! A rectangular witness valid simultaneously for all weight assignments
and all samples. -/
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {z : K} {ι : K →+* E} {u : E}
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s 132062}
  {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {A B : Polynomial F} {n t y x : ℕ}

def Cost (D : MvPolynomial σ E) (V W : Polynomial (MvPolynomial σ E))
    (n r : ℕ) (P : MvPolynomial σ E) : Prop :=
  ∀ (w : σ → ℕ) (c : ℕ), WeightCap w c D → Budget w c c n V W → WeightCap w (r*c) P

theorem square_cost {d : ℕ} (hd : d ≤ x) (hn : 2*x ≤ n) :
    Cost D V W n (x*x-d*d+2*x) (square V W (x+d) (x-d)).det := by
  intro w c _ h
  rw [add_mul]
  exact h.square hd hn

namespace Family.Basis

/-- Extra hits lower the degree of the two locator coefficients. We only
need a bounded fraction of the improvement in the rectangular minor. -/
def saving (b : f.Basis) (z : K) : ℕ :=
  min (18788-b.d) (min 5000 ((f.hits z).card-178315))

def heightDiscount (b : f.Basis) (z : K) := 18788-b.saving z

theorem smallLocator (b : f.Basis) (hz : z ∈ f.labels) (ι : K →+* E) (u : E)
    (hy : b.d ≤ y) :
    ∃ l : b.Locator z, Short (translate ι u l.M) (translate ι u (-l.L))
      (y+b.d) (y-b.d) (y+b.heightDiscount z) := by
  have hmass : 178315 ≤ (f.hits z).card := f.mass z hz
  have hmiss : (f.missLoc z).natDegree + (f.hits z).card = 262144 := by
    rw [Family.missLoc, locator_degree, Family.misses, card_compl, IRSProfile.card_index]
    have h : (f.hits z).card ≤ 262144 := by rw [← IRSProfile.card_index]; exact card_le_univ _
    omega
  have hfit : Fit 132062 (215891-b.saving z) (f.g z*f.missLoc z) (f.missLoc z) := by
    have hd := f.degree hz
    unfold saving
    exact ⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
  obtain ⟨L,M,hL,hM,hp,hq⟩ := b.solve P1.node.injective (f.fits_matches z) hfit
  have hL' : Small b.a 215891 L := hL.imp_right (fun h => h.trans (Nat.sub_le ..))
  have hM' : Small b.b 215891 M := hM.imp_right (fun h => h.trans (Nat.sub_le ..))
  let l : b.Locator z := ⟨L,M,hL',hM',hp,hq⟩
  refine ⟨l,?_,?_⟩
  · rw [translate_degree]
    dsimp only [l,heightDiscount]
    have := b.rightSize
    have hr := b.range
    unfold Small at hM
    have hs : b.saving z ≤ 18788-b.d := min_le_left ..
    generalize b.saving z = k at hs hM ⊢
    rcases hM with e|e
    · rw [e,natDegree_zero];omega
    omega
  · rw [translate_degree,natDegree_neg]
    dsimp only [l,heightDiscount]
    have := b.leftSize
    unfold Small at hL
    have hs : b.saving z ≤ 18788-b.d := min_le_left ..
    generalize b.saving z = k at hs hL ⊢
    rcases hL with e|e
    · rw [e,natDegree_zero];omega
    omega

theorem rectangular_witness
    (r : (b.shift ι u).Residual (g.shift ι u) ρ A B t)
    (hnz : ∀ i, nodeAt ι u i ≠ 0)
    (hx : b.d ≤ x) (hxy : x < y) (hy : 18788 ≤ y) (hn : 2*y ≤ n)
    (e : (Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
    (h : Common φ ρ e D V W A B) {i : I} (hi : i ∈ s) :
    ∃ P, φ P ≠ 0 ∧ Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
      ∀ z ∈ f.labels, ∀ j, b.Sample ι u D V W n z j →
        Near φ j (if i ∈ f.hits z then x-b.heightDiscount z else y-b.heightDiscount z) P := by
  obtain ⟨L,M,hLM⟩ := r.make hnz i (t+(y-x))
  let v := nodeAt ι u i
  have hd : b.d ≤ y := hx.trans hxy.le
  refine ⟨witness e D V W t L M v,h.proper _ _ _ _ (r.scalar_cap i) (r.live hi) hLM,
    ?_,fun z hz j hj => ?_⟩
  · intro w c hD hB
    have hw := hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
      (by omega) (by omega) (by omega) hx (by omega)
    rw [←add_mul] at hw
    have he : tariff b.d x (y-x) t+(x+y) = x*x-b.d*b.d+2*x+(y-x)*(t+1) := by
      rw [tariff,mul_add (y-x) t 1,mul_one]
      omega
    rwa [he] at hw
  obtain ⟨l,ht⟩ := b.smallLocator hz ι u hd
  have hy0 : b.heightDiscount z ≤ y := (Nat.sub_le ..).trans hy
  have hh := hj.present l
  generalize hδ : b.heightDiscount z = δ at ht hy0 ⊢
  split_ifs with hm
  · apply Ideal.mem_sup_right
    by_cases hl : δ ≤ x
    · exact witness_at_hit L M v hh (by omega) ht (by omega)
    rw [show x-δ=0 by omega]
    exact in_thick.mpr fun _ h' => (Nat.not_lt_zero _ h').elim
  have hm' : i ∈ f.misses z := mem_compl.mpr hm
  obtain ⟨c,hc,hvalue⟩ := l.matched r hi hm'
  exact h.at_miss L M _ _ _ v _ (r.scalar_cap i) hLM hh (by omega) ht (by omega) hc hvalue

end Family.Basis
end FS16Aster71
end
end

end
