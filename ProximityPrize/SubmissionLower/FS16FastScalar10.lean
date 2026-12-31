import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import ProximityPrize.SubmissionLower.FS16FastScalar09
set_option Elab.async false

/- Arc012 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterRunUpper71 -/
section
/-! Extending runs, bounding consecutive intervals, and quotienting out a finite prefix. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}

variable {u : F}

theorem runSpace_le (h : ∀ i < n, ∀ x ∈ V,u^i*x ∈ W) :
    runSpace u V n ≤ W := by
  induction n with
  | zero => rw [runSpace];exact bot_le
  | succ n ih =>
    rw [runSpace]
    refine sup_le (ih (fun i hi => h i (by omega))) ?_
    intro a ha
    obtain ⟨x,hx,rfl⟩ := boost_iff.mp ha
    exact h n (by omega) x hx

theorem runSpace_add (u : F) (V : Submodule E F) (m n : ℕ) :
    runSpace u V (m+n) ≤ runSpace u V m ⊔ boost (u^m) (runSpace u V n) := by
  apply runSpace_le
  intro i hi z hz
  by_cases h : i < m
  · exact Submodule.mem_sup_left (runSpace_term hz h)
  rw [←Nat.add_sub_of_le (not_lt.mp h), pow_add, mul_assoc]
  exact Submodule.mem_sup_right (boost_mem _ (runSpace_term hz (by omega)))

theorem runSpace_bound (u : F) (V : Submodule E F)
    [FiniteDimensional E V] (m n : ℕ) :
    finrank E (runSpace u V (m+n)) ≤ finrank E (runSpace u V m) + finrank E (runSpace u V n) := by
  have h := Submodule.finrank_mono (runSpace_add u V m n)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V m)
    (boost (u^m) (runSpace u V n))
  have hi := boost_le (V:=runSpace u V n) (u^m)
  omega

theorem runSpace_mult (u : F) (V : Submodule E F) [FiniteDimensional E V] (m n : ℕ) :
    finrank E (runSpace u V (m*n)) ≤ m*finrank E (runSpace u V n) := by
  induction m with
  | zero => rw [zero_mul,runSpace,finrank_bot,zero_mul]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (runSpace_bound u V _ _).trans (Nat.add_le_add_right ih _)

theorem runSpace_next (hx : x ∈ runSpace u V n) : u*x ∈ runSpace u V (n+1) := by
  obtain ⟨v,hv,rfl⟩ := runSpace_sum hx
  rw [mul_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mul_comm (v i),←mul_assoc,←pow_succ']
  exact runSpace_term (hv _) (Nat.succ_lt_succ (mem_range.mp hi))

def Aff (E : Type) [Field E] [Algebra E F] (u a : F) :=
  ∃ c d : E, a = algebraMap E F c + algebraMap E F d * u

theorem Aff.step {a : F} (h : Aff E u a) (hx : x ∈ runSpace u V n) :
    a*x ∈ runSpace u V (n+1) := by
  obtain ⟨c,d,rfl⟩ := h
  rw [add_mul,mul_assoc,←Algebra.smul_def,←Algebra.smul_def]
  exact add_mem (Submodule.smul_mem _ _ (runSpace_mono u V (Nat.le_succ _) hx))
    (Submodule.smul_mem _ _ (runSpace_next hx))

theorem Aff.pow_step {a : F} (h : Aff E u a) (hx : x ∈ runSpace u V n) (m : ℕ) :
    a^m*x ∈ runSpace u V (n+m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact h.step ih

end FS16Aster71
end
end

/- AsterRunCompare71 -/
section
/-! A fractional-linear coordinate change preserves the asymptotic dimension increment. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}

variable {u : F}

variable {a b z : F} {D : Submodule E F}

theorem runSpace_boost (h : Aff E y a) (h' : Aff E y b) (hu : b*u = a)
    (hv : ∀ w ∈ V,z*w ∈ runSpace y W m) (n : ℕ) :
    boost (b^n*z) (runSpace u V n) ≤ runSpace y W (m+n) := by
  let P := (runSpace y W (m+n)).comap (LinearMap.mul E F (b^n*z))
  suffices hle : runSpace u V n ≤ P from Submodule.map_le_iff_le_comap.mpr hle
  apply runSpace_le
  intro i hi w hw
  change b^n*z*(u^i*w) ∈ runSpace y W (m+n)
  have h1 := h'.pow_step (h.pow_step (hv w hw) i) (n-i)
  rw [show m+i+(n-i) = m+n by omega,←hu,mul_pow] at h1
  rw [show b^n*z*(u^i*w) = b^(n-i)*(b^i*u^i*(z*w)) by
    rw [←mul_assoc _ _ (z*w),←mul_assoc _ _ (u^i),←pow_add,Nat.sub_add_cancel hi.le]
    ring]
  exact h1

theorem natural_scale {d a b c : ℕ} (h : (c+1)*a ≤ c + (c+1)*b+(c+1)*d) :
    a ≤ b+d := by
  by_contra! ha
  have hi := Nat.mul_le_mul_left (c+1) ha
  rw [Nat.mul_succ,mul_add] at hi
  omega

theorem Leading.compare [FiniteDimensional E V] [FiniteDimensional E W]
    [FiniteDimensional E D] {g : F} (hp : Leading u g V D) (hu : u ≠ 0)
    (h : Aff E y a) (h' : Aff E y b) (hbu : b*u = a) (hb : b ≠ 0)
    (hz : z ≠ 0) (hv : ∀ w ∈ V,z*w ∈ runSpace y W m) (q : ℕ) :
    q*finrank E V ≤ finrank E (runSpace y W q) + q*finrank E D := by
  let c := finrank E (runSpace y W m)
  let n := (c+1)*q
  have hl := hp.rank hu n
  have hi := Submodule.finrank_mono (runSpace_boost h h' hbu hv n)
  rw [boost_rank (mul_ne_zero (pow_ne_zero _ hb) hz)] at hi
  have hh := (runSpace_bound y W m n).trans (Nat.add_le_add_left (runSpace_mult y W (c+1) q) c)
  apply natural_scale (c:=c)
  rw [←mul_assoc,←mul_assoc (c+1) q]
  exact hl.trans (Nat.add_le_add_right (hi.trans hh) _)

end FS16Aster71
end
end

/- AsterFree71 -/
section
/-! The coefficient dimension increment is bounded by a short run in the value direction. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable (h : Fresh E F L H)

variable {A B : Polynomial F} {u a b y : H}

include h in
theorem compare (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : κ B*u = κ A)
    (h₁ : Aff L y a) (h₂ : Aff L y b) (he : b*u = a) (hb' : b ≠ 0) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ W : Submodule L H, [FiniteDimensional L W] →
      ∀ (m q : ℕ) (z : H), z ≠ 0 →
      (∀ w ∈ (Submodule.span L (lifted H '' entries A B))^(n+1), z*w ∈ runSpace y W m) →
      q*finrank E ↥((tableSpace E A B)^(n+1) : Submodule E F) ≤ finrank L (runSpace y W q) +
      q*finrank E ↥((tableSpace E A B)^n : Submodule E F) := by
  obtain ⟨l,hl⟩ := h.leading h1 hab hb hu
  refine ⟨l,?_⟩
  intro n hn W _ m q z hz hv
  have hu' : u ≠ 0 := by
    intro h'
    rw [h',mul_zero] at hu
    exact (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr ha hu.symm
  letI := table_finite E A B n
  letI := table_finite E A B (n+1)
  letI := h.finite (V:=((tableSpace E A B)^n : Submodule E F))
  letI := h.finite (V:=((tableSpace E A B)^(n+1) : Submodule E F))
  have hp : Leading u (κ B) (stretch L H ((tableSpace E A B)^(n+1)))
      (stretch L H ((tableSpace E A B)^n)) := hl n hn
  rw [←h.power] at hv
  have hh := hp.compare hu' h₁ h₂ he hb' hz hv q
  rw [h.rank,h.rank] at hh
  exact hh

end Fresh
end FS16Aster71
end
end

/- AsterImageSpace71 -/
section
/-! The ordinary filtered space is the image of an affine Hilbert layer. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise

variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}

def imageSpace (φ : MvPolynomial σ E →ₐ[E] F) (w : σ → ℕ) (m : ℕ) : Submodule E F where
  carrier := {x | Fits φ.toRingHom w m x}
  zero_mem' := Fits.zero
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨_,hp.add hq,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨p,hp,rfl⟩
    exact ⟨MvPolynomial.C c * p,hp.scal c,by
      rw [map_mul,Algebra.smul_def];exact congrArg (· * φ p) (φ.commutes c)⟩

theorem imageSpace_iff : x ∈ imageSpace φ w n ↔ Fits φ.toRingHom w n x := Iff.rfl

theorem imageSpace_mul (hx : x ∈ imageSpace φ w m) (hy : y ∈ imageSpace φ w n) :
    x*y ∈ imageSpace φ w (m+n) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  exact ⟨_,hp.mul hq,map_mul _ _ _⟩

theorem imageSpace_mono (φ : MvPolynomial σ E →ₐ[E] F) (w : σ → ℕ) :
    Monotone (imageSpace φ w) := by
  rintro m n h _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.mono h,rfl⟩

def ordinaryMap (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    quotientDegreeLE (RingHom.ker φ.toRingHom) m →ₗ[E] F :=
  (Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ h => h)).toLinearMap.domRestrict _

theorem ordinary_range (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    imageSpace φ (fun _ => 1) m = LinearMap.range (ordinaryMap φ m) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨Ideal.Quotient.mk _ p,mk_mem_quotientDegreeLE (total_of_cap hp)⟩,rfl⟩
  · rintro ⟨⟨v,hv⟩,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hv
    exact ⟨p,WeightCap.of_total hp,rfl⟩

instance ordinary_finite [Finite σ] :
    FiniteDimensional E (imageSpace φ (fun _ => 1) m) := by
  rw [ordinary_range]
  infer_instance

theorem ordinary_rank [Finite σ] (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    finrank E (imageSpace φ (fun _ => 1) m) ≤
      affineHilbertFunction (RingHom.ker φ.toRingHom) m := by
  rw [ordinary_range]
  exact LinearMap.finrank_range_le _

end FS16Aster71
end
end

/- AsterMultiply71 -/
section
/-! Iterating the common denominator of a coefficient block and padding by one. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise

variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}

theorem product_tuple {s : Set F} (hx : x ∈ s^k) :
    ∃ y : Fin k → F, (∀ i,y i ∈ s) ∧ ∏ i,y i = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact ⟨fun _ => 1,fun i => Fin.elim0 i,by simpa using (show x=1 from hx).symm⟩
  | succ k ih =>
    rw [pow_succ'] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := ih hb
    refine ⟨Fin.cons a v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using hv i
    · rw [Fin.prod_univ_succ]
      simp

theorem block_span {s : Set F} {z : F}
    (h : ∀ y : Fin k → F, (∀ i,y i ∈ s) → z * ∏ i,y i ∈ imageSpace φ w q) :
    ∀ x ∈ (Submodule.span E s)^k,z*x ∈ imageSpace φ w q := by
  rw [Submodule.span_pow]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := product_tuple hx
    exact h _ hv
  | zero => rw [mul_zero];exact zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add];exact add_mem ha hb
  | smul c _ _ ha =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ ha

theorem block_iterate {V : Submodule E F} {z : F}
    (h : ∀ x ∈ V, z*x ∈ imageSpace φ w q) (n : ℕ) :
    ∀ x ∈ V^n,z^n*x ∈ imageSpace φ w (n*q) := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,one_mul,zero_mul]
    rw [pow_zero] at hx
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hx
    exact ⟨_,WeightCap.const c,φ.commutes c⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on
      (C:=fun x => z^(n+1)*x ∈ imageSpace φ w ((n+1)*q)) hx ?_ ?_
    · intro a ha b hb
      rw [Nat.succ_mul,pow_succ,mul_mul_mul_comm]
      exact imageSpace_mul (ih _ ha) (h _ hb)
    · intro a b ha hb;rw [mul_add];exact add_mem ha hb

theorem block_pad {V : Submodule E F} {z : F} (h1 : 1 ∈ V) (hk : 0 < k)
    (h : ∀ x ∈ V^k, z*x ∈ imageSpace φ w (k*q)) (hz : z ≠ 0) (n : ℕ) :
    ∃ v : F,v ≠ 0 ∧ ∀ x ∈ V^n,v*x ∈ imageSpace φ w ((n+k)*q) := by
  let j := n/k+1
  have hlo : n ≤ k*j := by
    have h' := Nat.mod_add_div n k
    have hm := Nat.mod_lt n hk
    rw [show j=n/k+1 from rfl,Nat.mul_succ]
    omega
  have hhi : j*k ≤ n+k := by
    unfold j
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨z^j,pow_ne_zero _ hz,fun x hx => ?_⟩
  have hb := block_iterate h j
  rw [←pow_mul,←mul_assoc] at hb
  exact imageSpace_mono _ _ (Nat.mul_le_mul_right _ hhi) (hb _ (power_mono h1 hlo hx))

end FS16Aster71
end
end

/- AsterJetRun71 -/
section
/-! The first coordinate is free after the fiber comparison. All remaining
weights are positive, so one ordinary layer suffices. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise

variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}

theorem reduced_degree [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j) (a : σ →₀ ℕ) :
    (a.erase i).degree ≤ Finsupp.weight w a := by
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j=i
  · simp [h]
  rw [Finsupp.erase_ne h]
  exact Nat.mul_le_mul_left _ (hw _ h)

theorem run_monomial [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    (a : σ →₀ ℕ) (c : E) (ha : Finsupp.weight w a ≤ q) (hi : a i < m) :
    φ (monomial a c) ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  have h : φ (monomial (a.erase i) c) ∈ imageSpace φ (fun _ => 1) q := by
    exact ⟨_,WeightCap.of_total ((totalDegree_monomial_le _ _).trans
      ((reduced_degree hw a).trans ha)),rfl⟩
  have hs := runSpace_term (u:=φ (MvPolynomial.X i)) h hi
  rwa [←map_pow,←map_mul,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
    Finsupp.single_add_erase] at hs

theorem run_weighted [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    (hx : x ∈ imageSpace φ w q) :
    ∃ m, x ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  obtain ⟨p,hp,rfl⟩ := hx
  refine ⟨(p.support.sup (fun a => a i))+1,?_⟩
  change φ p ∈ _
  conv_rhs => rw [as_sum p,map_sum]
  refine Submodule.sum_mem _ fun a ha => run_monomial hw a _ (hp a ha) ?_
  exact Nat.lt_succ_of_le (le_sup (f:=fun a => a i) ha)

theorem runSpace_common {V W : Submodule E F} [FiniteDimensional E V] {u : F}
    (h : ∀ y ∈ V, ∃ m,y ∈ runSpace u W m) :
    ∃ m, V ≤ runSpace u W m := by
  obtain ⟨v,hv,he⟩ := Fresh.basis (V:=V)
  choose m hm using fun j => h (v j) (by rw [←he];exact Submodule.subset_span ⟨j,rfl⟩)
  refine ⟨univ.sup m,?_⟩
  conv_lhs => rw [←he]
  rw [Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact runSpace_mono _ _ (le_sup (f:=m) (mem_univ j)) (hm j)

theorem run_weighted_uniform [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    {V : Submodule E F} [FiniteDimensional E V]
    (h : ∀ y ∈ V,x*y ∈ imageSpace φ w q) :
    ∃ m, ∀ y ∈ V,x*y ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  have hc (z : F) (hz : z ∈ boost x V) :
      ∃ m, z ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
    obtain ⟨y,hy,rfl⟩ := boost_iff.mp hz
    exact run_weighted hw (h _ hy)
  obtain ⟨m,hm⟩ := runSpace_common hc
  exact ⟨m,fun _ hy => hm (boost_mem _ hy)⟩

theorem ordinary_run [Finite σ] (φ : MvPolynomial σ E →ₐ[E] F) (i : σ) (q m : ℕ) :
    finrank E (runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m) ≤
      affineHilbertFunction (RingHom.ker φ.toRingHom) (m+q) := by
  refine (Submodule.finrank_mono ?_).trans (ordinary_rank φ _)
  refine runSpace_le fun j hj x hx => ?_
  have hx' : φ (MvPolynomial.X i)^j ∈ imageSpace φ (fun _ => 1) j := by
    rw [←map_pow]
    exact ⟨_,((WeightCap.var _).pow j).mono (by simp),rfl⟩
  exact imageSpace_mono _ _ (Nat.add_le_add_right hj.le _) (imageSpace_mul hx' hx)

end FS16Aster71
end
end

/- AsterFreeRank71 -/
section
/-! Comparison of first differences to ordinary Hilbert growth at a new center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

namespace Fresh
variable (h : Fresh E F L H)

variable {A B : Polynomial F} {u a b : H}
  {σ : Type} [Fintype σ] {i : σ} {w : σ → ℕ}
  {φ : MvPolynomial σ L →ₐ[L] H} {k D : ℕ}

include h in
theorem upper (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : κ B*u = κ A)
    (h₁ : Aff L (φ (MvPolynomial.X i)) a) (h₂ : Aff L (φ (MvPolynomial.X i)) b)
    (he : b*u = a) (hb' : b ≠ 0)
    (hw : ∀ j,j ≠ i → 1 ≤ w j) (hk : 0 < k)
    (hblock : ∃ z : H, z ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ.toRingHom w (k*D)
        (z * ∏ i,(if y i then A.map (lifted H) else B.map (lifted H)).coeff (l i))) :
    ∃ l : ℕ, ∀ n ≥ l,
      let q := (n+1+k)*D
      q*finrank E ↥((tableSpace E A B)^(n+1) : Submodule E F) ≤
      MvPolynomial.affineHilbertFunction (RingHom.ker φ.toRingHom) (q+q) +
      q*finrank E ↥((tableSpace E A B)^n : Submodule E F) := by
  obtain ⟨l,hl⟩ := h.compare h1 hab ha hb hu h₁ h₂ he hb'
  let V := Submodule.span L (lifted H '' entries A B)
  have heV : V = stretch L H (tableSpace E A B) := (h.span _).symm
  have h1' : 1 ∈ V := by
    rw [heV]
    exact Submodule.subset_span ⟨1,h1,map_one _⟩
  obtain ⟨z,hz,hz'⟩ := hblock
  have hh : ∀ x ∈ V^k,z*x ∈ imageSpace φ w (k*D) := by
    apply block_span
    intro y hy
    have hi (i : Fin k) : ∃ t : Bool, ∃ j : ℕ,
        y i = (if t then A.map (lifted H) else B.map (lifted H)).coeff j := by
      obtain ⟨x,hx,he⟩ := hy i
      rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact ⟨true,j,he.symm.trans (coeff_map _ _).symm⟩
      · exact ⟨false,j,he.symm.trans (coeff_map _ _).symm⟩
    choose t j hej using hi
    simp_rw [hej]
    exact hz' t j
  refine ⟨l,fun n hn => ?_⟩
  let q := (n+1+k)*D
  have hfin := table_finite E A B (n+1)
  have hfin' : FiniteDimensional L ↥(V^(n+1) : Submodule L H) := by
    unfold V
    rw [←h.power]
    exact h.finite (V:=((tableSpace E A B)^(n+1):Submodule E F))
  obtain ⟨r,hr,hr'⟩ := block_pad h1' hk hh hz (n+1)
  obtain ⟨m,hm⟩ := run_weighted_uniform hw hr'
  exact (hl n hn _ m q r hr hm).trans (Nat.add_le_add_right (ordinary_run _ _ _ _) _)

end Fresh
end FS16Aster71
end
end

/- AsterIncrement71 -/
section
/-! Summing the finite fiber comparison with a fixed block padding. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Filter Koala73.Geometry
open scoped Classical

variable {d t : ℕ} {V F : ℕ → ℕ} {q c : ℚ}

variable {k D : ℕ} {b e : ℚ}

theorem cap_shift_monomial (d k : ℕ) (b : ℚ) :
    ∃ P : ℚ[X], P.natDegree ≤ d ∧ P.coeff d ≤ b ∧
      ∀ n : ℕ,P.eval (n:ℚ) = b*((n:ℚ)+(k:ℚ))^d := by
  let P := taylor (k:ℚ) (monomial d b)
  refine ⟨P,?_,?_,fun n => ?_⟩
  · unfold P
    rw [natDegree_taylor,natDegree_monomial]
    split <;> omega
  · by_cases hb : b=0
    · simp [P,hb]
    have he := coeff_taylor_natDegree (k:ℚ) (monomial d b)
    rw [natDegree_monomial_eq _ hb,leadingCoeff_monomial] at he
    exact he.le
  · unfold P
    rw [taylor_eval,eval_monomial]

theorem cap_from_increment (hD : 0 < D)
    (h : ∃ l : ℕ,∀ n ≥ l, let m := (n+1+k)*D
        m*V (n+1) ≤ F (m+m)+m*V n)
    (hf : Cap F (d+1) c) (he : c < e)
    (hb : e*2^(d+1)*(D:ℚ)^d ≤ ((d+1:ℕ):ℚ)*b) :
    Cap V (d+1) b := by
  let U := fun n => V n - V (n-1)
  refine FS16Aster71.accumulate (F:=U) (t:=1) (c:=e*2^(d+1)*(D:ℚ)^d)
    (fun n => by unfold U;rw [Nat.add_sub_cancel];omega) ?_ (by decide) (by omega) (by simpa using hb)
  obtain ⟨P,hP,hP',hp⟩ := cap_shift_monomial d k (e*2^(d+1)*(D:ℚ)^d)
  refine ⟨P,hP,hP',?_⟩
  obtain ⟨l,hl⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hf.strict he)
  filter_upwards [eventually_ge_atTop (l+1+a)] with n hn
  let m := (n+k)*D
  have hm : n ≤ m := (show n ≤ n+k by omega).trans (Nat.le_mul_of_pos_right _ hD)
  have hm' : 0 < m := by omega
  have hc : m*U n ≤ F (m+m) := by
    have hh := hl (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    change m*V n ≤ F (m+m)+m*V (n-1) at hh
    rw [show U n = V n - V (n-1) from rfl,Nat.mul_sub]
    omega
  rw [hp]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < m from by positivity)
  apply le_trans (show (m:ℚ)*U n ≤ F (m+m) from by exact_mod_cast hc)
  refine (ha _ (by omega : a ≤ m+m)).le.trans (le_of_eq ?_)
  unfold m
  push_cast
  rw [show (n+k : ℚ)*D+(n+k)*D = 2*((n+k)*D) by ring,pow_succ,mul_pow,mul_pow,pow_succ]
  ring

end FS16Aster71
end
end

/- AsterRatio71 -/
section
/-! The fixed fiber parameter is a fractional-linear coordinate in the initial jet. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}

local notation "β₀" => algebraMap E H

theorem Fresh.lift_entry (h : Fresh k F E H) (ρ : E →+* F)
    (hi : (algebraMap E H).comp ι = (lifted H).comp (ρ.comp ι))
    (R : Polynomial K) :
    κ (R.map (ρ.comp ι)) = β₀ (eval 0 (translate ι (ν Polynomial.X) R)) := by
  have he := shifted_value β₀ ι (ν Polynomial.X) R
  rw [h,map_X,hi,←Polynomial.map_map,fresh_eval] at he
  rw [←he]
  simpa only [map_zero] using eval_map_apply (p:=translate ι (ν Polynomial.X) R) β₀ 0

theorem aff_ratio (p q r t : E) (a b z : H)
    (hm : ∀ c, z ≠ β₀ c) (hp : p*q-r*t ≠ 0) (hb : b ≠ 0)
    (he : β₀ p*a + β₀ t*b = z*(β₀ r*a + β₀ q*b)) :
    ∃ x y : H,Aff E z x ∧ Aff E z y ∧ y*(a/b)=x ∧ y ≠ 0 := by
  refine ⟨z*β₀ q-β₀ t,β₀ p-z*β₀ r,⟨-t,q,?_⟩,⟨p,-r,?_⟩,?_,?_⟩
  · rw [map_neg];ring
  · rw [map_neg];ring
  · rw [←mul_div_assoc,div_eq_iff hb]
    linear_combination he
  · intro hy
    by_cases hr : r=0
    · rw [hr,map_zero,mul_zero,sub_zero] at hy
      have h := (map_eq_zero_iff β₀ (algebraMap E H).injective).mp hy
      exact hp (by rw [h,hr,zero_mul,zero_mul,sub_zero])
    apply hm (p/r)
    rw [map_div₀,eq_div_iff ((map_ne_zero_iff β₀ (algebraMap E H).injective).mpr hr)]
    exact (sub_eq_zero.mp hy).symm

theorem Reconstruction.ratio (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n) :
    ∃ x y : H,Aff E (θ (MvPolynomial.X M.value)) x ∧ Aff E (θ (MvPolynomial.X M.value)) y ∧
      y*(κ g.A/κ g.B) = x ∧ y ≠ 0 := by
  have hh : κ g.num = θ (MvPolynomial.X M.value)*κ g.den := by
    rw [hθ,div_mul_cancel₀ _ hQ]
  have hm := hg.moving
  rw [base_is] at hm
  unfold num den Duo.mixP Duo.mixQ at hh
  simp only [map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
  exact aff_ratio _ _ _ _ _ _ _ hm
    ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
    ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh

end FS16Aster71
end
end

/- AsterCoeffRank71 -/
section
/-! The normalized coefficient tuple has one fewer charged derivative
than direct elimination would give. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}

def coeffRank (k : Type) [Field k] [Algebra k F] (A B : Polynomial F) (n : ℕ) :=
  Module.finrank k ↥((tableSpace k A B)^n : Submodule k F)

variable {e a : ℚ}

theorem Reconstruction.rank [Infinite E] (g : Reconstruction φ b ι (ν Polynomial.X) M d n r.x)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
    (hr : r.Valid b.d) (hk : l = 1000000) (hn : 2*r.x+l ≤ n)
    (hW : M.Small W s) (hw : ∀ j,j ≠ M.value → 1 ≤ W j) (hs : 0 < s)
    (hp : RingHom.ker θ.toRingHom = RingHom.ker φ)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  obtain ⟨x,y,hx,hy,hxy,hy'⟩ := g.ratio h hc hi hQ hθ hg
  have hu : κ g.B*(κ g.A / κ g.B) = κ g.A :=
    mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
  have h1 : 1 ∈ tableSpace k g.A g.B :=
    Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
  have hi' := h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
    (show 0 < l by omega) (hg.block hr hk g.upper hn hW)
  rw [hp] at hi'
  have hh : Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
      (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff := by
    rw [←hm]
    exact ⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
      fun _ h => h.ge⟩
  exact cap_from_increment (k:=l) (D:=51000*s) (by positivity) hi' hh he ha

end FS16Aster71
end
end

/- AsterFreshPrime71 -/
section
/-! The fresh prime is contained in the original prime, so equality
follows from a matching dimension bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

open MvPolynomial
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}

theorem prime_antichain (hg : G.IsPrime) (hp : G ≤ D) (hd : 0 < dim D)
    (h : dim G ≤ dim D) : G = D := by
  refine le_antisymm hp ?_
  intro a ha
  by_contra hn
  have h' : G ⊔ Ideal.span {a} ≤ D :=
    sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hd' : dim D ≤ dim G - 1 :=
    (natDegree_affineHilbertPolynomial_le_of_le h').trans (cut_drop hg hn)
  omega

theorem prime_first (hg : G.IsPrime) (hr : R ≠ 0) (hR : R ∈ G) : dim G ≤ 3 := by
  have he : dim (⊥ : Ideal (MvPolynomial Coord E)) = 4 := by
    rw [dim,natDegree_affineHilbertPolynomial_bot];simp
  have hp : (⊥ : Ideal (MvPolynomial Coord E)).IsPrime := Ideal.isPrime_bot
  have hh : (⊥ : Ideal (MvPolynomial Coord E)) ⊔ Ideal.span {R} ≤ G :=
    sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  have hd : dim G ≤ dim (⊥ : Ideal (MvPolynomial Coord E))-1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hr)
  omega

theorem prime_second (hr : Prime R) (hR : R ∈ G)
    (hs : S ∉ Ideal.span {R}) (hS : S ∈ G) : dim G ≤ 2 := by
  have hp := Ideal.isPrime_span_singleton_of_prime hr
  have hh : Ideal.span {R} ⊔ Ideal.span {S} ≤ G :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
      ((Ideal.span_singleton_le_iff_mem _).mpr hS)
  have hd : dim G ≤ dim (Ideal.span {R})-1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hs)
  have he := prime_first hp hr.ne_zero (Ideal.mem_span_singleton_self R)
  omega

end FS16Aster71
end
end

/- AsterShort71 -/
section
/-! A short equation extends to a new independent Taylor centre.
The extra equation cutting to the desired dimension can instead
be a singular determinant on the same orbit. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

def ShortEq (k : Type) [Field k] [Algebra (Polynomial k) E]
    (R : MvPolynomial Coord E) : Prop :=
  ∃ (S : MvPolynomial Coord (Polynomial k)) (N g : ℕ),
    Sheet Fin.val N g S ∧ g + N*102332 < 2130706433 ∧
    R = MvPolynomial.map (algebraMap (Polynomial k) E) S

def ChartBound (k : Type) [Field k] [Algebra (Polynomial k) E]
    (D : Ideal (MvPolynomial Coord E)) (R : MvPolynomial Coord E) (m : ℕ) : Prop :=
  ∀ G : Ideal (MvPolynomial Coord E), G.IsPrime → G ≤ D →
    (∀ S ∈ D, ShortEq k S → S ∈ G) → R ∈ G → dim G ≤ m+1

theorem chart_three (h : R ∈ D) (hR : ShortEq k R) (hr : R ≠ 0) :
    ChartBound k D S 2 := fun _ hg _ h' _ => prime_first hg hr (h' _ h hR)

theorem chart_two {T : MvPolynomial Coord E} (h : R ∈ D)
    (hR : ShortEq k R) (hr : Prime R) (hs : S ∉ Ideal.span {R}) (hS : S ∈ D)
    (h' : ShortEq k S ∨ S = T) :
    ChartBound k D T 1 := by
  intro G _ _ hh ht
  refine prime_second hr (hh _ h hR) hs ?_
  rcases h' with h'|rfl
  · exact hh _ hS h'
  · exact ht

variable [Algebra k F] [Algebra E H]

theorem OldPoint.extend (h : OldPoint k φ δ₀ P Q) (hf : Fresh k F E H)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hR : R ∈ RingHom.ker φ) (hr : ShortEq k R) :
    R ∈ RingHom.ker (newPoint E H P Q).toRingHom := by
  obtain ⟨S,N',g',hs,hn,rfl⟩ := hr
  refine h.lift hf S hs hR ?_
  intro i hi
  have hh := (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
    (hchar i (by omega))
  rwa [map_add,map_natCast,map_one] at hh

end FS16Aster71
end
end

/- AsterRegular71 -/
section
/-! Local parameters for any surface with a nonzero last separant. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {H : MvPolynomial (Fin 4) E}

def lowShift (x : Fin 4 → E) : MvPolynomial (Fin 3) E →ₐ[E] MvPolynomial (Fin 4) E := aeval (fun i : Fin 3 => offset x i.castSucc)

theorem lowShift_X (x : Fin 4 → E) (i : Fin 3) :
    lowShift x (MvPolynomial.X i) = offset x i.castSucc := by
  simp [lowShift]

theorem low_nonzero [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (hx : x ∈ zeroLocus E P) (hH : H ∈ P) (hs : eval x (pderiv 3 H) ≠ 0) :
    ∃ p : MvPolynomial (Fin 3) E, p ≠ 0 ∧ p.coeff 0 = 0 ∧ lowShift x p ∈ P := by
  have hh : pderiv 3 H ∉ P := fun h =>
    hs (by rw [←aeval_eq_eval];exact hx _ h)
  have he := Projection.base_dim hp hd hH hh
  obtain ⟨f,hf,hg⟩ := Projection.prime_surface (Ideal.comap_isPrime _ _) he
  let y : Fin 3 → E := fun i => x i.castSucc
  have hc : (lowShift x).comp (around y) = Projection.lower E := by
    ext i
    simp [around,lowShift,y,offset,Projection.lower]
  have hm : lowShift x (around y f) ∈ P := by
    rw [show lowShift x (around y f) = Projection.lower E f from DFunLike.congr_fun hc f]
    change f ∈ Ideal.comap (Projection.lower E) P
    rw [hg]
    exact Ideal.mem_span_singleton_self _
  refine ⟨around y f,?_,?_,hm⟩
  · intro h
    apply hf.ne_zero
    have he : around (-y) (around y f) = f := by simpa using around_around (-y) f
    rw [←he,h,map_zero]
  have hh : (aeval x).comp (lowShift x) = aeval (0 : Fin 3 → E) := by
    ext i
    simp [lowShift,offset]
  rw [←constantCoeff_eq,←eval_zero,←aeval_eq_eval,←hh]
  exact hx _ hm

theorem regular_two [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (hx : x ∈ zeroLocus E P) (hH : H ∈ P)
    (hs : eval x (pderiv 3 H) ≠ 0) : ∃ e,ReducedBy P x 2 e := by
  obtain ⟨p,hp',h0,hm⟩ := low_nonzero hp hd hx hH hs
  obtain ⟨e,v,hv,hv',hl,hr⟩ := initial_form hp' h0 2
  let D := thick x 1
  let z := offset x 2 * C ((v 2)⁻¹)
  have hz : z ∈ D := Ideal.mul_mem_right _ _ (offset_mem _ _)
  let w (i : Fin 3) := offset x i.castSucc - z*C (v i)
  let L := [w 0,w 1]
  let B := cutList L
  have hw (i : Fin 3) : w i ∈ B := by
    fin_cases i
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    · have hh : w 2 = 0 := by
        change offset x 2-offset x 2*C ((v 2)⁻¹)*C (v 2) = 0
        rw [mul_assoc,←map_mul,inv_mul_cancel₀ hv,map_one,mul_one,sub_self]
      change w 2 ∈ B
      rw [hh];exact Ideal.zero_mem _
  have hd' (i : Fin 3) : w i ∈ D := Ideal.sub_mem _ (offset_mem _ _)
    (Ideal.mul_mem_right _ _ hz)
  refine ⟨e,L,rfl,?_,?_⟩
  · simp only [L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨hd' _,hd' _,bot_le⟩
  refine remove_direction hz ?_ (direction_force (fun i => by
    rw [lowShift_X];exact offset_mem _ _) hm hz (fun i => by
    rw [lowShift_X];exact hw i) hv' hl hr)
  apply regular_point hx hH hs (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right
  intro i
  have hu : offset x i.castSucc ∈ B ⊔ Ideal.span {z} := by
    exact Submodule.mem_sup.mpr ⟨_,hw i,_,
      Ideal.mul_mem_right (C (v i)) _ (Ideal.mem_span_singleton_self _),sub_add_cancel _ _⟩
  exact Ideal.mem_sup_left ((sup_le_sup (le_sup_right : B ≤ P ⊔ B) le_rfl) hu)

end FS16Aster71
end
end

/- AsterForms71 -/
section
/-! Coefficient forms and the ideals they generate.  Passing from
ideal generation to linear generation costs a single point factor. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}

def forms (V : Submodule E (MvPolynomial σ E)) := Ideal.span (↑V : Set (MvPolynomial σ E))

theorem forms_mem (h : g ∈ V) : g ∈ forms V := Ideal.subset_span h

theorem forms_le : forms V ≤ J ↔ V ≤ J.restrictScalars E :=
  Ideal.span_le

theorem forms_mono (h : V ≤ W) : forms V ≤ forms W :=
  forms_le.mpr fun _ hv => forms_mem (h hv)

theorem forms_mul (V W : Submodule E (MvPolynomial σ E)) :
    forms (V*W) = forms V * forms W := by
  refine le_antisymm (forms_le.mpr ?_) ?_
  · intro p hp
    change p ∈ forms V * forms W
    exact Submodule.mul_induction_on hp
      (fun a ha b hb => Ideal.mul_mem_mul (forms_mem ha) (forms_mem hb))
      (fun a b ha hb => Ideal.add_mem _ ha hb)
  · change Submodule.span (MvPolynomial σ E) (↑V : Set (MvPolynomial σ E)) *
      Submodule.span (MvPolynomial σ E) (↑W : Set (MvPolynomial σ E)) ≤ _
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact forms_mem (Submodule.mul_mem_mul ha hb)

theorem forms_pow (V : Submodule E (MvPolynomial σ E)) (n : ℕ) :
    forms (V^n) = forms V ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top]
    exact (Ideal.eq_top_iff_one _).mpr (forms_mem (Submodule.one_le.mp le_rfl))
  | succ n ih => rw [pow_succ,pow_succ,forms_mul,ih]

theorem forms_lift (x : σ → E) (h : g ∈ forms V) :
    ∃ v ∈ V,g-v ∈ thick x 1 * forms V := by
  induction h using Submodule.span_induction with
  | mem p hp => exact ⟨p,hp,by simp⟩
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨a,ha,hpa⟩ := hp
    obtain ⟨b,hb,hqb⟩ := hq
    exact ⟨a+b,add_mem ha hb,by rw [add_sub_add_comm];exact add_mem hpa hqb⟩
  | smul r p hp ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨eval x r • a,V.smul_mem _ ha,?_⟩
    have hr : r-C (eval x r) ∈ thick x 1 := by rw [thick_one,aeval_eq_eval];simp
    rw [smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq,
      show r*p-C (eval x r)*a=(r-C (eval x r))*p+C (eval x r)*(p-a) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hr hp) (Ideal.mul_mem_left _ _ he)

end FS16Aster71
end
end

/- AsterApprox71 -/
section
/-! Congruences of ideal generators modulo a point. Multiplication
preserves the order, so a fixed reserve suffices for all layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}

variable {A' B' C' : Ideal (MvPolynomial σ E)}

structure LocalGen (P D A J : Ideal (MvPolynomial σ E)) : Prop where
  first : A ≤ P ⊔ J ⊔ D*A
  sub : J ≤ P ⊔ A

theorem below_mul (h : J ≤ P ⊔ A) (D : Ideal (MvPolynomial σ E)) :
    D*J ≤ P ⊔ D*A := by
  have hh := Ideal.mul_mono (le_refl D) h
  rw [Ideal.mul_sup] at hh
  exact hh.trans (sup_le_sup Ideal.mul_le_right le_rfl)

theorem LocalGen.refl (P D A : Ideal (MvPolynomial σ E)) : LocalGen P D A A :=
  ⟨le_sup_right.trans le_sup_left,le_sup_right⟩

theorem LocalGen.trans (h : LocalGen P D A' B') (g : LocalGen P D B' C') :
    LocalGen P D A' C' := by
  refine ⟨h.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
    (g.first.trans (sup_le le_sup_left ?_))) le_sup_right),
    g.sub.trans (sup_le le_sup_left h.sub)⟩
  exact (below_mul h.sub D).trans (sup_le_sup le_sup_left le_rfl)

theorem LocalGen.left (h : LocalGen P D A' B') (I : Ideal (MvPolynomial σ E)) :
    LocalGen P D (I*A') (I*B') := by
  have hh := Ideal.mul_mono (le_refl I) h.first
  rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm I D] at hh
  exact ⟨hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right le_rfl) le_rfl),
    below_mul h.sub I⟩

theorem LocalGen.right (h : LocalGen P D A' B') (I : Ideal (MvPolynomial σ E)) :
    LocalGen P D (A'*I) (B'*I) := by
  rw [mul_comm _ I,mul_comm _ I]
  exact h.left I

theorem LocalGen.mul (h : LocalGen P D A' B') (g : LocalGen P D I J) :
    LocalGen P D (A'*I) (B'*J) :=
  (h.right _).trans (g.left _)

theorem LocalGen.pow (h : LocalGen P D A' B') (r : ℕ) :
    LocalGen P D (A'^r) (B'^r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact LocalGen.refl ..
  | succ r ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem LocalGen.layer (h : LocalGen P D (D*J^(l+1)) (A*J^l))
    (hn : l ≤ n) (r : ℕ) :
    LocalGen P D (D^r * J^(n+r)) (A^r * J^n) := by
  induction r with
  | zero => simp;exact LocalGen.refl ..
  | succ r ih =>
    have hr := h.right (D^r*J^(n+r-l))
    have e₁ : D*J^(l+1)*(D^r*J^(n+r-l)) = D^(r+1)*J^(n+r.succ) := by
      rw [mul_mul_mul_comm,←pow_succ',←pow_add,show l+1+(n+r-l)=n+r.succ by omega]
    have e₂ : A*J^l*(D^r*J^(n+r-l)) = A*(D^r*J^(n+r)) := by
      rw [mul_mul_mul_comm,←pow_add,show l+(n+r-l)=n+r by omega,mul_assoc]
    rw [e₁,e₂] at hr
    rw [pow_succ' A,mul_assoc A]
    exact hr.trans (ih.left A)

theorem LocalGen.lift (h : LocalGen P (thick x 1) A (forms W)) (hg : g ∈ A) :
    ∃ v ∈ W, g-v ∈ P ⊔ thick x 1 * A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (h.first hg)
  obtain ⟨p,hp,u,hu,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,hv,he⟩ := forms_lift x hu
  refine ⟨v,hv,?_⟩
  rw [show p+u+b-v=p+(u-v)+b by ring]
  exact add_mem (add_mem (Ideal.mem_sup_left hp) (below_mul h.sub _ he))
    (Ideal.mem_sup_right hb)

end FS16Aster71
end
end

/- AsterLayer71 -/
section
/-! Degree-one point conditions plus a block of squarefree site
products suffice to interpolate arbitrary thick local conditions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}

variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}

theorem below_product (h : I ≤ P ⊔ A') (h' : J ≤ P ⊔ B') :
    I * J ≤ P ⊔ A'*B' := by
  refine (below_mul h' _).trans (sup_le le_sup_left ?_)
  rw [mul_comm I,mul_comm A']
  exact below_mul h _

theorem below_power (h : I ≤ P ⊔ A') (r : ℕ) : I^r ≤ P ⊔ A'^r := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact le_sup_right
  | succ r ih => rw [pow_succ,pow_succ];exact below_product ih h

structure Layered (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset ι) (u : ι → σ → E) (z : ι) (l : ℕ)
    (U B : Submodule E (MvPolynomial σ E)) : Prop where
  small : U ≤ V
  large : B ≤ V^159810
  point : LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
  block : LocalGen P (thick (u z) 1) (forms V^159810) (forms B)
  rest : ∀ y ∈ T,y ≠ z → forms B ≤ lands P (forms V^159810) (u y) 26635

variable (h : Layered P V T u z l U B)
include h

theorem Layered.approx (hn : l + i + 159810*k ≤ n) :
    LocalGen P (thick (u z) 1) (thick (u z) 1 ^ i * forms V^n)
      (forms (U^i * V^(n-i-159810*k) * B^k)) := by
  have hh := (h.point.layer (n:=n-i-159810*k) (by omega) i).mul (h.block.pow k)
  rw [←pow_mul,mul_assoc,←pow_add,show n-i-159810*k+i+159810*k=n by omega] at hh
  rw [forms_mul,forms_mul,forms_pow,forms_pow,forms_pow]
  exact hh

theorem Layered.sub (hn : l + i + 159810*k ≤ n) :
    U^i * V^(n-i-159810*k) * B^k ≤ V^n := by
  have hh := mul_le_mul' (mul_le_mul' (pow_le_pow_left' h.small i)
    (le_refl (V^(n-i-159810*k)))) (pow_le_pow_left' h.large k)
  rwa [←pow_mul,←pow_add,←pow_add,show i+(n-i-159810*k)+159810*k=n by omega] at hh

theorem Layered.other (hn : l + i + 159810*k ≤ n) (ht : t ≤ 26635*k)
    (y : ι) (hy : y ∈ T) (h' : y ≠ z) :
    forms (U^i * V^(n-i-159810*k) * B^k) ≤ lands P (forms V^n) (u y) t := by
  have hb := below_power (h.rest y hy h') k
  rw [mul_pow,←pow_mul,thick_eq_pow (u y),←pow_mul,←thick_eq_pow] at hb
  have hs := forms_mono (mul_le_mul' (pow_le_pow_left' h.small i)
    (le_refl (V^(n-i-159810*k))))
  rw [←pow_add,forms_pow] at hs
  rw [forms_mul,forms_pow B]
  have hh := below_product (hs.trans (le_sup_right (a:=P))) hb
  rw [mul_left_comm,←pow_add,show i+(n-i-159810*k)+159810*k=n by omega] at hh
  exact hh.trans (sup_le_sup le_rfl (Ideal.mul_mono (thick_anti _ ht) le_rfl))

end FS16Aster71
end
end

/- AsterSeparation71 -/
section
/-! Lift the homogeneous layers successively. The separation cost is
at most six degrees per unit of precision, up to a fixed padding. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}

variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}

theorem Layered.lift (h : Layered P V T u z l U B)
    (hn : l + t + 159810*k ≤ n) (ht : t ≤ 26635*k)
    (j : ℕ) (hi : i+j=t)
    (hg : g ∈ thick (u z) 1 ^ i * forms V^n) :
    ∃ p ∈ V^n,g-p ∈ lands P (forms V^n) (u z) t ∧
      ∀ y ∈ T,y ≠ z → p ∈ lands P (forms V^n) (u y) t := by
  induction j generalizing i g with
  | zero =>
    have he : i = t := by omega
    rw [he,←thick_eq_pow] at hg
    exact ⟨0,zero_mem _,by rw [sub_zero];exact Ideal.mem_sup_right hg,
      fun _ _ _ => zero_mem _⟩
  | succ j ih =>
    have hl : l+i+159810*k ≤ n := by omega
    obtain ⟨p,hp,he⟩ := (h.approx hl).lift hg
    rw [←mul_assoc,←pow_succ'] at he
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp he
    obtain ⟨w,hw,he',hy⟩ := ih (i:=i+1) (by omega) hb
    refine ⟨p+w,add_mem (h.sub hl hp) hw,?_,?_⟩
    · rw [←sub_sub,←hab,add_sub_assoc]
      exact add_mem (Ideal.mem_sup_left ha) he'
    · intro y hyt hyz
      exact add_mem (h.other hl ht y hyt hyz (forms_mem hp)) (hy y hyt hyz)

theorem Layered.separate (h : ∀ z ∈ T,∃ l U B,Layered P V T u z l U B) :
    ∃ L : ℕ,∀ t n : ℕ,7*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  choose! l U B h' using h
  let a := T.sup l
  refine ⟨a+159810,fun t n hn => ⟨forms_le.mp (forms_pow V n).le,?_⟩⟩
  intro z hz p hp
  let k := t/26635+1
  have ht : t ≤ 26635*k := by unfold k;omega
  have hl : l z ≤ a := le_sup hz
  have hk : l z+t+159810*k ≤ n := by
    have hv : 159810*k ≤ 6*t+159810 := by
      unfold k
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right ((show 159810*(t/26635) = 6*(26635*(t/26635))
        by rw [←mul_assoc,show 6*26635=159810 by decide]).trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))) _
    generalize (159810*k) = b at hv ⊢
    generalize (159810:ℕ) = c at hv hn
    omega
  have hh : p ∈ thick (u z) 1 ^ 0 * forms V ^ n := by simpa using hp
  exact (h' z hz).lift hk ht t (zero_add _) hh

end FS16Aster71
end
end

/- AsterPicks71 -/
section
/-! Homogeneous products of distinct members of a family of forms. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}

variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}

variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}

theorem forms_span (f : Set (MvPolynomial σ E)) :
    forms (Submodule.span E f) = Ideal.span f := by
  exact le_antisymm (forms_le.mpr (Submodule.span_le.mpr Ideal.subset_span))
    (Ideal.span_le.mpr fun _ hp => forms_mem (Submodule.subset_span hp))

def picked (F : κ → MvPolynomial σ E) (s : Finset κ) (n : ℕ) :=
  {p | ∃ b ⊆ s,b.card=n ∧ (∏ i ∈ b,F i)=p}

def picks (F : κ → MvPolynomial σ E) (s : Finset κ) (n : ℕ) :=
  Submodule.span E (picked F s n)

theorem picks_sub (hF : ∀ i,F i ∈ V) (s : Finset κ) (n : ℕ) :
    picks F s n ≤ V^n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl,rfl⟩
  clear hb
  induction b using Finset.induction_on with
  | empty => simp [Submodule.one_le.mp (le_refl (1 : Submodule E (MvPolynomial σ E)))]
  | @insert i b hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Submodule.mul_mem_mul (hF _) ih

theorem picks_insert (he : e ∈ s) (n : ℕ) :
    Ideal.span {F e} * forms (picks F (s.erase e) n) ≤ forms (picks F s (n+1)) := by
  rw [picks,forms_span,picks,forms_span]
  change Submodule.span (MvPolynomial σ E) {F e} *
    Submodule.span (MvPolynomial σ E) _ ≤ _
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,p,⟨b,hb,rfl,rfl⟩,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp ha
  have hn : e ∉ b := fun h => notMem_erase _ _ (hb h)
  exact Ideal.subset_span ⟨insert e b,insert_subset he (hb.trans (erase_subset ..)),
    card_insert_of_notMem hn,prod_insert hn⟩

theorem pick_unit (F : κ → MvPolynomial σ E) (s : Finset κ) :
    forms (picks F s 0) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  exact forms_mem (Submodule.subset_span ⟨∅,empty_subset _,card_empty,prod_empty⟩)

end FS16Aster71
end
end

/- AsterPickGen71 -/
section
/-! As long as every sufficiently large subset generates the original
ideal locally, products of distinct sites generate its powers locally. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}

variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}

variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}

def siteIdeal (F : κ → MvPolynomial σ E) (s : Finset κ) := Ideal.span (F '' (s : Set κ))

theorem siteIdeal_mul (h : ∀ e ∈ s,Ideal.span {F e} * J ≤ A) :
    siteIdeal F s * J ≤ A := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    exact h i hi (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul];exact add_mem hp hq
  | smul r p _ hp => rw [smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hp

theorem picks_generate (hF : ∀ i,F i ∈ V)
    (h : ∀ c ⊆ s,s.card < c.card+n → forms V ≤ P ⊔ siteIdeal F c ⊔ D*forms V) :
    LocalGen P D (forms V ^ n) (forms (picks F s n)) := by
  refine ⟨?_,((forms_mono (picks_sub hF _ _)).trans (forms_pow V n).le).trans le_sup_right⟩
  induction n generalizing s with
  | zero => rw [pick_unit];simp
  | succ n ih =>
    have hh := Ideal.mul_mono (h s (Subset.refl _) (by omega)) (le_refl (forms V^n))
    rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_succ'] at hh
    refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
      (le_sup_left.trans le_sup_left)) ?_) le_sup_right)
    apply siteIdeal_mul
    intro i hi
    have hs : ∀ c ⊆ s.erase i,(s.erase i).card < c.card+n →
        forms V ≤ P ⊔ siteIdeal F c ⊔ D*forms V := by
      intro c hc hn
      rw [card_erase_of_mem hi] at hn
      exact h c (hc.trans (erase_subset ..)) (by omega)
    have hm := Ideal.mul_mono (le_refl (Ideal.span {F i})) (ih hs)
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm _ D] at hm
    refine hm.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right (picks_insert hi n)) ?_)
    rw [pow_succ']
    exact Ideal.mul_mono le_rfl (Ideal.mul_mono
      ((Ideal.span_singleton_le_iff_mem _).mpr (forms_mem (hF i))) le_rfl)

end FS16Aster71
end
end

/- AsterPickVanish71 -/
section
/-! Every product meeting a miss set many times has high order at
the corresponding coefficient point. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}

variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}

variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}

theorem product_vanish (hF : ∀ i,F i ∈ V) (h : ∀ i ∈ c,F i ∈ P ⊔ D * forms V)
    (b : Finset κ) :
    Ideal.span {∏ i ∈ b,F i} ≤ P ⊔ D^(b ∩ c).card * forms V^b.card := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert i b hi ih =>
    rw [prod_insert hi,←Ideal.span_singleton_mul_span_singleton,card_insert_of_notMem hi]
    by_cases hic : i ∈ c
    · have hn : i ∉ b ∩ c := fun h => hi (mem_inter.mp h).1
      rw [insert_inter_of_mem hic,card_insert_of_notMem hn,pow_succ',pow_succ' (forms V),
        mul_mul_mul_comm]
      exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr (h i hic)) ih
    · rw [insert_inter_of_notMem hic,pow_succ',mul_left_comm]
      exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_sup_right (forms_mem (hF _)))) ih

theorem picks_vanish (hF : ∀ i,F i ∈ V) (h : ∀ i ∈ c,F i ∈ P ⊔ D * forms V)
    (hb : ∀ b ⊆ s,b.card=n → t ≤ (b ∩ c).card) :
    forms (picks F s n) ≤ P ⊔ D^t * forms V^n := by
  rw [picks,forms_span,Ideal.span_le]
  rintro _ ⟨b,hs,rfl,rfl⟩
  apply (Ideal.span_singleton_le_iff_mem _).mp
  exact (product_vanish hF h b).trans (sup_le_sup le_rfl
    (Ideal.mul_mono (Ideal.pow_le_pow_right (hb b hs rfl)) le_rfl))

theorem siteIdeal_union (F : κ → MvPolynomial σ E) (s c : Finset κ) :
    siteIdeal F (s ∪ c) = siteIdeal F s ⊔ siteIdeal F c := by
  rw [siteIdeal,siteIdeal,siteIdeal,coe_union,Set.image_union,Ideal.span_union]

theorem omit_sites (h : forms V ≤ P ⊔ siteIdeal F (s ∪ c) ⊔ D*forms V)
    (hc : ∀ i ∈ c,F i ∈ P ⊔ D*forms V) :
    forms V ≤ P ⊔ siteIdeal F s ⊔ D*forms V := by
  have hh : siteIdeal F c ≤ P ⊔ D*forms V := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hc _ hi
  rw [siteIdeal_union,←sup_assoc] at h
  exact h.trans (sup_le (sup_le le_sup_left (hh.trans (sup_le_sup le_sup_left le_rfl)))
    le_sup_right)

end FS16Aster71
end
end

end
end

/- Arc013 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.




set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterSites71 -/
section
/-! The actual grid yields a deterministic separator. Every 159810
distinct hits of one decoder include over 26635 misses of any other. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}

structure Sites (f : Family) (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset K) (u : K → σ → E) (F : I → MvPolynomial σ E) : Prop where
  labels : T ⊆ f.labels
  entry : ∀ i,F i ∈ V
  generate : ∀ z ∈ T,∀ c : Finset I,102333 ≤ c.card →
    forms V ≤ P ⊔ siteIdeal F c ⊔ thick (u z) 1*forms V
  dead : ∀ z ∈ T,∀ i ∈ f.misses z,F i ∈ P ⊔ thick (u z) 1*forms V
  point : ∀ z ∈ T,∃ l U,U ≤ V ∧
    LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)

theorem Family.many_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hn : y ≠ z)
    (b : Finset I) (hb : b ⊆ f.hits z) (he : b.card=159810) :
    26635 ≤ (b ∩ f.misses y).card := by
  have hu : b ∩ f.hits y ⊆ f.hits z ∩ f.hits y := inter_subset_inter hb (Subset.refl _)
  have hh := (card_le_card hu).trans (f.pair_hits hz hy hn.symm)
  have ha := card_inter_add_card_sdiff b (f.hits y)
  rw [Family.misses,←sdiff_eq_inter_compl]
  omega

theorem Family.large_set (f : Family) (z : K) (c : Finset I) (hc : c ⊆ f.hits z)
    (hs : (f.hits z).card < c.card+159810) : 102333 ≤ (c ∪ f.misses z).card := by
  have hd : Disjoint c (f.hits z)ᶜ := Finset.disjoint_left.mpr fun _ hi hi' =>
    mem_compl.mp hi' (hc hi)
  rw [Family.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
  omega

theorem Sites.separate (h : Sites f P V T u F) :
    ∃ L : ℕ,∀ t n : ℕ,7*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  apply Layered.separate
  intro z hz
  obtain ⟨l,U,hu,hg⟩ := h.point z hz
  obtain ⟨n,hn⟩ : ∃ n : ℕ,n=159810 := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℕ,t=26635 := ⟨_,rfl⟩
  refine ⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
  · rw [←hn]
    exact picks_sub h.entry (f.hits z) n
  · rw [←hn]
    exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs =>
      omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa [←hn]))) (h.dead z hz)
  · intro y hy h'
    rw [←hn,←ht,lands,thick_eq_pow]
    exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
      (fun b hb he => by
        rw [ht]
        exact Family.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))

end FS16Aster71
end
end

/- AsterKnock71 -/
section
/-! A triangular reduction for homogeneous ideal products. If a
smaller coefficient ideal already works, the next coefficient can be
added one row at a time using a bounded number of extra factors. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R]
  {A B C D F J Z₀ : Ideal R} {q h : ℕ → R} {i j m n : ℕ}

def Kills (J C A Z₀ : Ideal R) : Prop := ∃ r : ℕ,A^(r+1)*Z₀ ≤ C*J^r

theorem Kills.mono (h : Kills J C A Z₀) (hF : F ≤ Z₀) : Kills J C A F := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩

theorem knock (hA : A ≤ J) (hB : B ≤ J) (hZ : A*Z₀ ≤ C ⊔ B*Z₀ ⊔ J*F)
    (hF : A^(n+1)*F ≤ C*J^n) (m : ℕ) :
    A^(n+1+m)*Z₀ ≤ C*J^(n+m) ⊔ B^m*(A^(n+1)*Z₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : A^(n+1+m.succ)*Z₀ = (A^(n+1+m))*(A*Z₀) := by
      rw [show n+1+m.succ=n+1+m+1 by omega,←mul_assoc,←pow_succ]
    rw [hv]
    have hh := Ideal.mul_mono (le_refl (A^(n+1+m))) hZ
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_comm _ C,mul_left_comm _ B,mul_left_comm _ J] at hh
    have h1 : A^(n+1+m) ≤ J^(n+m.succ) := by
      rw [show n+1+m=n+m.succ by omega]
      exact Ideal.pow_right_mono hA _
    refine hh.trans (sup_le (sup_le ((Ideal.mul_mono le_rfl h1).trans le_sup_left)
      ?_) ?_)
    · have h' := Ideal.mul_mono (le_refl B) ih
      rw [Ideal.mul_sup,mul_left_comm B C,←mul_assoc B (B^m),←pow_succ'] at h'
      rw [show n+m.succ=n+m+1 by omega,pow_succ' J]
      exact h'.trans (sup_le_sup (Ideal.mul_mono le_rfl (Ideal.mul_mono hB le_rfl)) le_rfl)
    · rw [pow_add A (n+1) m,mul_comm (A^(n+1)),mul_assoc (A^m)]
      have ht := Ideal.mul_mono (Ideal.pow_right_mono hA m) hF
      rw [mul_left_comm (J^m) C,mul_comm (J^m) (J^n),←pow_add] at ht
      have hu := Ideal.mul_mono (le_refl J) ht
      rw [mul_left_comm J C,←pow_succ'] at hu
      exact hu.trans le_sup_left

theorem Kills.add (hA : A ≤ J) (hB : B ≤ J) (hZ : A*Z₀ ≤ C ⊔ B*Z₀ ⊔ J*F)
    (hF : Kills J C A F) (hb : Kills J C B Z₀) : Kills J C A Z₀ := by
  obtain ⟨n,hn⟩ := hF
  obtain ⟨m,hm⟩ := hb
  refine ⟨n+(m+1),?_⟩
  rw [show n+(m+1)+1=n+1+(m+1) by omega]
  refine (knock hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
  have hh := Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
  rw [mul_assoc,mul_comm Z₀,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
  exact hh

end FS16Aster71
end
end

/- AsterFoldKills71 -/
section
/-! Each successive coefficient may be eliminated modulo the lower
ones. Repack a whole block of rows as a single homogeneous condition. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R]
  {A B C D F J Z₀ : Ideal R} {q h : ℕ → R} {i j m n : ℕ}

theorem Kills.zero (J C A : Ideal R) : Kills J C A ⊥ :=
  ⟨0,by simp⟩

theorem Kills.bot (J C Z₀ : Ideal R) : Kills J C ⊥ Z₀ :=
  ⟨0,by simp⟩

theorem Kills.row (hA : A ≤ J) (h : A*Z₀ ≤ C ⊔ J*F) (hF : Kills J C A F) :
    Kills J C A Z₀ :=
  Kills.add hA (bot_le : (⊥ : Ideal R) ≤ J) (by simpa using h) hF (Kills.bot ..)

theorem Kills.of_linear (hA : A ≤ J) (hB : B ≤ J)
    (h : A*Z₀ ≤ C ⊔ B*Z₀) (hb : Kills J C B Z₀) : Kills J C A Z₀ :=
  Kills.add hA hB (by simpa using h) (Kills.zero ..) hb

theorem Kills.fold (hA : A ≤ J) (hB : B ≤ J)
    (h : Kills J (C ⊔ B*Z₀) A Z₀) (hb : Kills J C B Z₀) : Kills J C A Z₀ := by
  obtain ⟨r,hr⟩ := h
  have hA' : A^(r+1) ≤ J^(r+1) := Ideal.pow_right_mono hA _
  have hB' : B*J^r ≤ J^(r+1) := by rw [pow_succ'];exact Ideal.mul_mono hB le_rfl
  have hb' : Kills (J^(r+1)) (C*J^r) (B*J^r) Z₀ := by
    obtain ⟨n,hn⟩ := hb
    refine ⟨n,?_⟩
    rw [mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
    have hh := Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
    rw [mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
      simp [mul_add,add_mul,add_comm,add_left_comm]] at hh
    exact hh
  rw [Ideal.sup_mul,mul_right_comm B] at hr
  obtain ⟨n,hn⟩ := Kills.of_linear hA' hB' hr hb'
  rw [←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
  refine ⟨r+(r+1)*n,?_⟩
  rw [show r+(r+1)*n+1=(r+1)*(n+1) by rw [mul_add,mul_one];omega]
  exact hn

end FS16Aster71
end
end

/- AsterConvolution71 -/
section
/-! A low vanishing convolution supplies a triangular system of
relations on each chart selected by the first nonzero coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R]
  {A B C D F J Z₀ : Ideal R} {q h : ℕ → R} {i j m n : ℕ}

def rows (q : ℕ → R) (n : ℕ) := Ideal.span (q '' (Set.Iio n))

theorem row_mem (q : ℕ → R) (hi : i < n) : q i ∈ rows q n :=
  Ideal.subset_span ⟨i,hi,rfl⟩

theorem rows_le (hh : ∀ i,h i ∈ D) (n : ℕ) : rows h n ≤ D := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact hh i

theorem rows_zero (q : ℕ → R) : rows q 0 = ⊥ := by
  simp [rows]

def convolution (q h : ℕ → R) (n : ℕ) := ∑ i ∈ range (n+1),q i*h (n-i)

theorem edge (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hc : convolution q h (i+j) ∈ C) :
    q i*h j ∈ C ⊔ rows q i * D ⊔ J * rows h j := by
  let A := C ⊔ rows q i * D ⊔ J * rows h j
  have hs : ∑ a ∈ (range (i+j+1)).erase i,q a*h (i+j-a) ∈ A := by
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    have hm := mem_range.mp ha
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_mul
        (row_mem q hl) (hh _)))
    · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
  have hu : convolution q h (i+j) ∈ A := Ideal.mem_sup_left (Ideal.mem_sup_left hc)
  rw [convolution,←sum_erase_add _ _ (show i ∈ range (i+j+1) from mem_range.mpr (by omega)),
    Nat.add_sub_cancel_left] at hu
  exact (add_mem_cancel_left hs).mp hu

theorem row_product (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hc : convolution q h (i+j) ∈ C) :
    rows q (i+1)*rows h (j+1) ≤ C ⊔ rows q i * D ⊔ J * rows h j := by
  change Submodule.span R (q '' (Set.Iio _)) * Submodule.span R (h '' (Set.Iio _)) ≤ _
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change a < i+1 at ha
  change b < j+1 at hb
  by_cases h1 : a = i
  · subst a
    by_cases h2 : b = j
    · subst b
      exact edge hq hh hc
    · exact Ideal.mem_sup_right (Ideal.mul_mem_mul (hq _) (row_mem h (by omega)))
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right
      (Ideal.mul_mem_mul (row_mem q (by omega)) (hh _)))

end FS16Aster71
end
end

/- AsterRowKill71 -/
section
/-! The low convolution controls a power of the entire coefficient
ideal, even at a base point of the projective presentation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Finset
open scoped Classical Pointwise

variable {R : Type} [CommRing R]
  {A B C D F J Z₀ : Ideal R} {q h : ℕ → R} {i j m n : ℕ}

theorem Kills.extend (hA : A ≤ J) (hD : D ≤ Z₀ ⊔ F) (hF : J*F ≤ C)
    (h : Kills J C A Z₀) : Kills J C A D := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,(Ideal.mul_mono le_rfl hD).trans ?_⟩
  rw [Ideal.mul_sup]
  refine sup_le hr ?_
  have hh := Ideal.mul_mono (Ideal.pow_right_mono hA (r+1)) (le_refl F)
  rw [pow_succ' J,mul_right_comm J] at hh
  exact hh.trans (Ideal.mul_mono hF le_rfl)

theorem rows_kill (hq : ∀ i,q i ∈ J) (hh : ∀ i,h i ∈ D)
    (hd : D ≤ rows h m ⊔ F) (hf : J*F ≤ C)
    (hc : ∀ i<n,∀ j<m,convolution q h (i+j) ∈ C) :
    Kills J C (rows q n) D := by
  induction n with
  | zero => rw [rows_zero];exact Kills.bot ..
  | succ n ih =>
    have hN := ih (fun i hi => hc i (by omega))
    apply Kills.fold (rows_le hq _) (rows_le hq _) _ hN
    apply Kills.extend (rows_le hq _) hd (hf.trans le_sup_left)
    suffices ∀ j ≤ m,Kills J (C ⊔ rows q n*D) (rows q (n+1)) (rows h j)
        from this m le_rfl
    intro j hj
    induction j with
    | zero => rw [rows_zero];exact Kills.zero ..
    | succ j ih =>
      exact Kills.row (rows_le hq _) (row_product hq hh (hc _ (by omega) _ hj))
        (ih (by omega))

end FS16Aster71
end
end

/- AsterContactPoint71 -/
section
/-! Closing the first-order generation argument. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}

variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}

variable {Q H : ℕ → MvPolynomial σ E}

theorem contact_point (hq : ∀ i,Q i ∈ J) (hh : ∀ i,H i ∈ D)
    (hd : D ≤ rows H 4 ⊔ (P ⊔ D^2)) (hj : J ≤ P ⊔ rows Q n ⊔ D*J)
    (hi : I ≤ P ⊔ D*J)
    (hc : ∀ i<n,∀ j<4,convolution Q H (i+j) ∈ P ⊔ I ⊔ D^2*J) :
    ∃ l : ℕ, LocalGen P D (D*J^(l+1)) (I*J^l) := by
  have hf : J*(P ⊔ D^2) ≤ P ⊔ I ⊔ D^2*J := by
    rw [Ideal.mul_sup,mul_comm J (D^2)]
    exact sup_le_sup (Ideal.mul_le_right.trans le_sup_left) le_rfl
  obtain ⟨l,hl⟩ := rows_kill hq hh hd hf hc
  have hgen : LocalGen P D J (rows Q n) :=
    ⟨hj,(rows_le hq _).trans le_sup_right⟩
  have he := (hgen.pow (l+1)).left D
  rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc (D^2),←pow_succ',sq D,
    mul_assoc D,mul_comm _ D] at hl
  refine ⟨l,?_,?_⟩
  · refine he.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) le_sup_right)
    exact hl.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) le_rfl)
  · have hv := below_mul hi (J^l)
    rw [mul_comm _ I,mul_left_comm _ D,←pow_succ] at hv
    exact hv

end FS16Aster71
end
end

/- AsterEvalCoeff71 -/
section
/-! Point evaluations at field scalars generate the coefficient space
of polynomials even when the coefficients belong to a larger ring. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}

variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}

theorem eval_in_space (h : ∀ i,p.coeff i ∈ V) (c : E) :
    eval (MvPolynomial.C c) p ∈ V := by
  rw [eval_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  rw [←map_pow,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
  exact V.smul_mem _ (h _)

theorem eval_in_ideal (h : ∀ i,p.coeff i ∈ J) (c : E) :
    eval (MvPolynomial.C c) p ∈ J := by
  rw [eval_eq_sum_range]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (h _)

theorem eval_generates {κ : Type} {a : κ → E} {s : Finset κ}
    (ha : Function.Injective a) (hs : p.natDegree < s.card) (i : ℕ) :
    p.coeff i ∈ siteIdeal (fun j => eval (MvPolynomial.C (a j)) p) s := by
  let W := (siteIdeal (fun j => eval (MvPolynomial.C (a j)) p) s).restrictScalars E
  change p.coeff i ∈ W
  by_contra hi
  obtain ⟨L,hL,hL'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  let Q := ofFn s.card (fun j => L (p.coeff j))
  have hQ : Q.natDegree < s.card := ofFn_natDegree_lt (by omega) _
  have hco (j : ℕ) (hj : j < s.card) : Q.coeff j = L (p.coeff j) :=
    ofFn_coeff_eq_val_of_lt _ hj
  have hv (j : κ) (hj : j ∈ s) : eval (a j) Q = 0 := by
    have hx : eval (MvPolynomial.C (a j)) p ∈ W := Ideal.subset_span ⟨j,hj,rfl⟩
    have he : L (eval (MvPolynomial.C (a j)) p) = 0 := by
      rw [←Submodule.mem_bot (R:=E),←hL']
      exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
    rw [eval_eq_sum_range' hs,map_sum] at he
    rw [eval_eq_sum_range' hQ,←he]
    apply sum_congr rfl
    intro l hl
    rw [hco l (mem_range.mp hl),←map_pow,mul_comm (p.coeff _),
      ←MvPolynomial.algebraMap_eq,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have hne : Q ≠ 0 := by
    intro he
    apply hL
    have hi' : i < s.card := by
      by_contra! h
      exact hL (by rw [coeff_eq_zero_of_natDegree_lt (hs.trans_le h),map_zero])
    rw [←hco i hi',he,coeff_zero]
  exact hQ.not_ge (card_le_natDegree_of_injOn_of_eval_eq_zero hne ha.injOn hv)

theorem convolution_coeff {R : Type} [CommRing R] (P Q : Polynomial R) (i : ℕ) :
    (P*Q).coeff i = convolution P.coeff Q.coeff i := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

end FS16Aster71
end
end

/- AsterPalette71 -/
section
/-! Linear homogeneous coordinate forms of a numerator and denominator,
and of their error relative to a fixed decoder. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}

variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}

def pool (p q : Polynomial (MvPolynomial σ E)) :=
  Submodule.span E (Set.range p.coeff ∪ Set.range q.coeff)

def wrong (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :=
  p-q*w.map MvPolynomial.C

def palette (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :=
  Submodule.span E (Set.range (wrong p q w).coeff)

theorem pool_left (p q : Polynomial (MvPolynomial σ E)) (i : ℕ) :
    p.coeff i ∈ pool p q := Submodule.subset_span (Or.inl ⟨i,rfl⟩)

theorem pool_right (p q : Polynomial (MvPolynomial σ E)) (i : ℕ) :
    q.coeff i ∈ pool p q := Submodule.subset_span (Or.inr ⟨i,rfl⟩)

theorem wrong_mem (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) (i : ℕ) :
    (wrong p q w).coeff i ∈ pool p q := by
  rw [wrong,coeff_sub,coeff_mul]
  apply sub_mem (pool_left _ _ _)
  apply Submodule.sum_mem
  intro a _
  rw [coeff_map,mul_comm,←MvPolynomial.algebraMap_eq,←Algebra.smul_def]
  exact (pool p q).smul_mem _ (pool_right _ _ _)

theorem wrong_sub (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E) :
    palette p q w ≤ pool p q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact wrong_mem p q w i

theorem palette_le {w : Polynomial E} :
    forms (palette p q w) ≤ J ↔ ∀ i,(wrong p q w).coeff i ∈ J := by
  rw [palette,forms_span,Ideal.span_le,Set.range_subset_iff]
  rfl

theorem pool_generate (hp : ∀ i,(wrong p q w).coeff i ∈ J)
    (hq : ∀ i,q.coeff i ∈ A) : forms (pool p q) ≤ J ⊔ A := by
  rw [pool,forms_span,Ideal.span_le,Set.union_subset_iff,Set.range_subset_iff,Set.range_subset_iff]
  refine ⟨fun i => ?_,fun i => Ideal.mem_sup_right (hq i)⟩
  refine Submodule.mem_sup.mpr ⟨_,hp i, (q*w.map MvPolynomial.C).coeff i,?_,?_⟩
  · rw [coeff_mul]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hq _)
  · rw [wrong,coeff_sub,sub_add_cancel]

theorem pool_residue (hp : ∀ i,(wrong p q w).coeff i ∈ P ⊔ D*forms (pool p q))
    (hq : ∀ i,q.coeff i ∈ A) : forms (pool p q) ≤ P ⊔ A ⊔ D*forms (pool p q) := by
  rw [sup_right_comm]
  exact pool_generate hp hq

end FS16Aster71
end
end

/- AsterLocalData71 -/
section
/-! A common denominator clears the full convolution. At a regular
sample the denominator is a unit to first order relative to any ideal. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}

variable {p q : Polynomial (MvPolynomial σ E)} {w : Polynomial E}
  {i : ℕ} {c : E} {φ : MvPolynomial σ E →+* E} {m : ℕ}

variable {L : MvPolynomial σ E} {H : ℕ → MvPolynomial σ E}

structure LocalData (P : Ideal (MvPolynomial σ E)) (x : σ → E)
    (p q : Polynomial (MvPolynomial σ E)) (w : Polynomial E)
    (L : MvPolynomial σ E) (H : ℕ → MvPolynomial σ E) (n : ℕ) : Prop where
  small : q.natDegree ≤ 102332
  bound : (wrong p q w).natDegree < n
  long : 102336 ≤ n
  live : MvPolynomial.eval x L ≠ 0
  vanish : ∀ i,H i ∈ thick x 1
  cover : thick x 1 ≤ rows H 4 ⊔ (P ⊔ (thick x 1)^2)
  clear : ∀ i<n,L*(wrong p q w).coeff i - convolution q.coeff H i ∈ P

theorem cancel_at (hL : MvPolynomial.eval x L ≠ 0)
    (hg : g ∈ J) (he : L*g ∈ P ⊔ thick x 1 * J) :
    g ∈ P ⊔ thick x 1 * J := by
  let c : MvPolynomial σ E := MvPolynomial.C ((MvPolynomial.eval x L)⁻¹)
  have hc : 1-c*L ∈ thick x 1 := by
    rw [thick_one,MvPolynomial.aeval_eq_eval]
    simp [c,hL]
  have hh := add_mem (Ideal.mul_mem_left _ c he)
    (Ideal.mem_sup_right (Ideal.mul_mem_mul hc hg))
  rwa [sub_mul,one_mul,mul_assoc,add_comm,sub_add_cancel] at hh

section
variable (h : LocalData P x p q w L H n)
include h

theorem LocalData.inside (i : ℕ) :
    (wrong p q w).coeff i ∈ P ⊔ thick x 1 * forms (pool p q) := by
  by_cases hi : i<n
  · apply cancel_at h.live (forms_mem (wrong_mem p q w i))
    have hc : convolution q.coeff H i ∈ thick x 1 * forms (pool p q) := by
      rw [mul_comm]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul
        (forms_mem (pool_right p q j)) (h.vanish _)
    exact Submodule.mem_sup.mpr ⟨_,h.clear i hi,_,hc,sub_add_cancel _ _⟩
  rw [coeff_eq_zero_of_natDegree_lt (h.bound.trans_le (le_of_not_gt hi))]
  exact zero_mem _

theorem LocalData.point :
    ∃ l U,U ≤ pool p q ∧ LocalGen P (thick x 1)
      (thick x 1*forms (pool p q)^(l+1)) (forms U*forms (pool p q)^l) := by
  have hr (i : ℕ) : q.coeff i ∈ rows q.coeff 102333 := by
    by_cases hi : i < 102333
    · exact row_mem _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by have := h.small;omega)]
    exact zero_mem _
  have hh := pool_residue h.inside hr
  obtain ⟨l,hl⟩ := contact_point (fun i => forms_mem (pool_right p q i))
    h.vanish h.cover hh (palette_le.mpr h.inside)
    (fun i hi j hj => by
      have ht : i+j<n := by have := h.long;omega
      apply Ideal.mem_sup_left
      have hm : (wrong p q w).coeff (i+j) ∈ forms (palette p q w) :=
        forms_mem (Submodule.subset_span ⟨_,rfl⟩)
      have he : L*(wrong p q w).coeff (i+j) - (L*(wrong p q w).coeff (i+j)-convolution q.coeff H (i+j)) ∈ P ⊔ forms (palette p q w) := sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ L hm))
        (Ideal.mem_sup_left (h.clear _ ht))
      rwa [sub_sub_cancel] at he)
  exact ⟨l,_,wrong_sub p q w,hl⟩

end
variable {ρ : K →+* E} {v : E}

def gridValue (ρ : K →+* E) (v : E) (q : Polynomial (MvPolynomial σ E)) (i : I) :=
  eval (MvPolynomial.C (nodeAt ρ v i)) q

theorem local_dead
    (h : LocalData P x p q (translate ρ v (f.g z)) L H n)
    (i : I) (hi : i ∈ f.misses z)
    (hc : gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    gridValue ρ v q i ∈ P ⊔ thick x 1*forms (pool p q) := by
  let a := ρ (f.r i)-ρ (eval (P1.node i) (f.g z))
  have ha : a ≠ 0 := sub_ne_zero.mpr fun h' =>
    f.mem_misses.mp hi (ρ.injective h'.symm)
  have he := eval_in_ideal h.inside (nodeAt ρ v i)
  rw [wrong,eval_sub,eval_mul,eval_map_apply,nodeAt,translate_eval] at he
  have hh : gridValue ρ v q i * MvPolynomial.C a ∈ P ⊔ thick x 1*forms (pool p q) := by
    have ht := sub_mem he (Ideal.mem_sup_left hc)
    simp only [gridValue,nodeAt] at ht ⊢
    unfold a
    rw [map_sub MvPolynomial.C (ρ (f.r i)),mul_sub]
    rwa [sub_sub_sub_cancel_left] at ht
  have hu := Ideal.mul_mem_right (MvPolynomial.C (a⁻¹)) _ hh
  rwa [mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,mul_one] at hu

theorem local_sites (ht : T ⊆ f.labels)
    (hh : ∀ z ∈ T,∃ L H,LocalData P (u z) p q (translate ρ v (f.g z)) L H n)
    (hc : ∀ i,gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ P) :
    Sites f P (pool p q) T u (gridValue ρ v q) := by
  refine ⟨ht,fun i => eval_in_space (pool_right p q) _,?_,?_,?_⟩
  · intro z hz c hc
    obtain ⟨L,H,h⟩ := hh z hz
    have hd : q.natDegree < c.card := lt_of_le_of_lt h.small hc
    exact pool_residue h.inside (eval_generates (nodeAt_inj ρ v) hd)
  · intro z hz i hi
    obtain ⟨L,H,h⟩ := hh z hz
    exact local_dead h i hi (hc i)
  · intro z hz
    obtain ⟨L,H,h⟩ := hh z hz
    exact h.point

variable [Fintype σ] {G : Type} [Field G] {π : MvPolynomial σ E →+* G}
  {M : Motion E σ} {d : Derivation ℤ E E}

def rawError (M : Motion E σ) (d : Derivation ℤ E E) (w : Polynomial E)
    (n i : ℕ) : MvPolynomial σ E :=
  if i < n then M.D^(n-i) * M.flow d i - M.D^n * MvPolynomial.C (w.coeff i) else 0

theorem rawError_zero (hw : ∀ i<n,
    MvPolynomial.eval x (M.flow d i) = (MvPolynomial.eval x M.D)^i * w.coeff i)
    (i : ℕ) : rawError M d w n i ∈ thick x 1 := by
  unfold rawError
  split_ifs with hi
  · rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,map_mul,map_mul,map_pow,map_pow,
      MvPolynomial.eval_C,hw i hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,sub_self]
  · exact zero_mem _

theorem rawError_image (hd : π M.D ≠ 0) (w : Polynomial E)
    (i : ℕ) (hi : i < n) :
    π (rawError M d w n i) = (π M.D)^n *
      ((unwind π M.D (M.flow d) n).coeff i - π (MvPolynomial.C (w.coeff i))) := by
  rw [rawError,ite_eq_left hi,map_sub,map_mul,map_pow,map_mul,map_pow,
    unwind_coeff hd (M.flow d) _ hi,←mul_assoc,←pow_add,Nat.sub_add_cancel hi.le,mul_sub]

theorem cleared_convolution (hd : π M.D ≠ 0) (w : Polynomial E) (i : ℕ) (hi : i < n)
    (h : π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i) :
    M.D^n * (wrong p q w).coeff i -
      convolution q.coeff (rawError M d w n) i ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,sub_eq_zero,map_mul,map_pow,wrong,coeff_sub,map_sub,h,
    convolution_coeff,convolution_coeff,convolution,convolution,convolution,map_sum,map_sum,
    ←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_mul,map_mul,rawError_image hd w _ (by omega : i-j<n),coeff_map,coeff_map]
  ring

structure CoveredRows (P : Ideal (MvPolynomial σ E)) (x : σ → E)
    (M : Motion E σ) (d : Derivation ℤ E E) (w : Polynomial E) (n : ℕ) : Prop where
  enough : thick x 1 ≤ rows (rawError M d w n) 4 ⊔ (P ⊔ (thick x 1)^2)

theorem at_regular (hM : M.Regular d x) (hd : π M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i * w.coeff i)
    (hc : CoveredRows (RingHom.ker π) x M d w n)
    (h : ∀ i<n,π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i)
    (hp : p.natDegree ≤ 234368) (hq : q.natDegree ≤ 102332) (hw' : w.natDegree ≤ 132062)
    (hn : 234441 < n) :
    LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n := by
  refine ⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi =>
    cleared_convolution hd w i hi (h i hi)⟩
  · have h' : (w.map (MvPolynomial.C (σ:=σ))).natDegree ≤ 132062 := (natDegree_map_le ..).trans hw'
    exact (natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
      ((natDegree_mul_le ..).trans_lt (by omega)))
  · rw [map_pow]
    exact pow_ne_zero _ hM.unit

end FS16Aster71
end
end

/- AsterObserve71 -/
section
/-! The lower Taylor errors generate the coordinate differences in
the first infinitesimal neighbourhood, with one common clearing factor. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

variable {δ : Derivation ℤ G G} {a₀ : Fin 4}

theorem Orbit.recovers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (i : ℕ) (hi : i<n) :
    δ^[i] (π (MvPolynomial.X M.value)) =
      (i.factorial:G)*(unwind π M.D (M.flow d) n).coeff i := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply,coeff_zero_eq_eval_zero,unwind_value _ _ _ hi,
      Motion.flow,Nat.factorial_zero,Nat.cast_one,one_mul]
  | succ i ih =>
    have hh := Horizontal.recurrence.mp (h.horizontal hc) i (by omega)
    rw [Function.iterate_succ_apply',ih (by omega),Derivation.leibniz,
      Derivation.map_natCast,hh,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
    ring

theorem Orbit.observed (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hi : a₀.val < n)
    (ho : π (MvPolynomial.X a₀) = δ^[a₀.val] (π (MvPolynomial.X M.value)))
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i) :
    offset x a₀ ∈ rows (rawError M d w n) 4 ⊔ (RingHom.ker π ⊔ (thick x 1)^2) := by
  let c := MvPolynomial.C (σ:=Fin 4) (a₀.val.factorial:E)
  let p := M.D^n * MvPolynomial.X a₀ - c*(M.D^(n-a₀.val)*M.flow d a₀.val)
  have hp : p ∈ RingHom.ker π := by
    have he : π c = (a₀.val.factorial:G) := by
      unfold c
      rw [map_natCast,map_natCast]
    rw [RingHom.mem_ker]
    unfold p
    rw [map_sub,map_mul,map_pow,map_mul,he,map_mul,map_pow,
      unwind_coeff h.denom (M.flow d) _ hi,←mul_assoc ((π M.D)^(n-a₀.val)),
      ←pow_add,Nat.sub_add_cancel hi.le,ho,h.recovers hc _ hi,sub_eq_zero]
    ring
  have hv : MvPolynomial.eval x p = 0 := by
    rw [←MvPolynomial.aeval_eq_eval];exact hx p hp
  have he : x a₀ = (a₀.val.factorial:E)*w.coeff a₀.val := by
    unfold p c at hv
    rw [map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,MvPolynomial.eval_X,
      MvPolynomial.eval_C,hw _ hi,←mul_assoc ((MvPolynomial.eval x M.D)^(n-a₀.val)),
      ←pow_add,Nat.sub_add_cancel hi.le,mul_left_comm (a₀.val.factorial:E),sub_eq_zero] at hv
    exact mul_left_cancel₀ (pow_ne_zero _ hu) hv
  rw [←sup_assoc,sq]
  apply cancel_at (L:=M.D^n) (by rw [map_pow];exact pow_ne_zero _ hu) (offset_mem _ _)
  apply Ideal.mem_sup_left
  rw [show M.D^n * offset x a₀ = c*rawError M d w n a₀.val+p by
    unfold offset p c; rw [rawError,ite_eq_left hi,he,map_mul];ring]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (row_mem _ a₀.isLt)))
    (Ideal.mem_sup_right hp)

def Sees (π : MvPolynomial (Fin 4) E →+* G) (M : Motion E (Fin 4))
    (δ : Derivation ℤ G G) (x : Fin 4 → E) : Prop :=
  ∀ A : Ideal (MvPolynomial (Fin 4) E), RingHom.ker π ≤ A → (thick x 1)^2 ≤ A →
    (∀ i : Fin 4,π (MvPolynomial.X i) = δ^[i.val] (π (MvPolynomial.X M.value)) →
      offset x i ∈ A) → thick x 1 ≤ A

theorem Orbit.covers (h : Orbit π M d δ)
    (hc : ∀ i,i+1<n → (i+1:E) ≠ 0) (hn : 4 ≤ n)
    (hx : x ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hu : MvPolynomial.eval x M.D ≠ 0)
    (hw : ∀ i<n,MvPolynomial.eval x (M.flow d i) =
      (MvPolynomial.eval x M.D)^i*w.coeff i)
    (hs : Sees π M δ x) : CoveredRows (RingHom.ker π) x M d w n :=
  ⟨hs _ (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
    (fun i hi => h.observed hc (i.isLt.trans_le hn) hi hx hu hw)⟩

end FS16Aster71
end
end

/- AsterLiftPair71 -/
section
/-! Degree-preserving polynomial lifts with a single common denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}

theorem Fractions.finite_set (h : Fractions π) (s : Finset G) :
    ∃ c : G,c ≠ 0 ∧ ∀ a ∈ s,∃ p,π p=c*a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,hc,hs⟩ := ih
    obtain ⟨p,q,hq,hp⟩ := h a
    obtain ⟨e,b,hb,he⟩ := h c
    refine ⟨π b*c*π q,mul_ne_zero (mul_ne_zero hb hc) hq,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨e*p,by rw [map_mul,he,hp];ring⟩
    obtain ⟨r,hr⟩ := hs x hx
    exact ⟨b*r*q,by rw [map_mul,map_mul,hr];ring⟩

theorem lift_poly (h : ∀ a ∈ A₀.support.image A₀.coeff, ∃ p, π p = c₀*a) :
    ∃ p : Polynomial (MvPolynomial (Fin 4) E), p.natDegree ≤ A₀.natDegree ∧
      p.map π = C c₀*A₀ := by
  choose! q hq using h
  let p := ∑ i ∈ A₀.support, monomial i (q (A₀.coeff i))
  refine ⟨p,?_,?_⟩
  · unfold p
    apply natDegree_sum_le_of_forall_le
    exact fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp _ hi)
  ext i
  rw [coeff_map,coeff_C_mul]
  unfold p
  rw [finsetSum_coeff]
  by_cases hi : i ∈ A₀.support
  · rw [sum_eq_single_of_mem i hi]
    · rw [coeff_monomial,Finsupp.single_apply,ite_eq_left rfl,hq _ (mem_image_of_mem _ hi)]
    · exact fun j _ hj => by rw [coeff_monomial,Finsupp.single_apply,ite_eq_right hj]
  · rw [sum_eq_zero,notMem_support_iff.mp hi,mul_zero,map_zero]
    intro j hj
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (fun he : j = i => hi (he ▸ hj))]

structure LiftsPair (π : MvPolynomial (Fin 4) E →+* G)
    (p q : Polynomial (MvPolynomial (Fin 4) E)) (A B : Polynomial G) (c : G) : Prop where
  unit : c ≠ 0
  left : p.map π = C c * A
  right : q.map π = C c * B
  psize : p.natDegree ≤ A.natDegree
  qsize : q.natDegree ≤ B.natDegree

theorem Fractions.lifts_pair (h : Fractions π) (A B : Polynomial G) :
    ∃ p q c,LiftsPair π p q A B c := by
  obtain ⟨c,hc,he⟩ := h.finite_set (A.support.image A.coeff ∪ B.support.image B.coeff)
  obtain ⟨p,hp,hp'⟩ := lift_poly (A₀:=A) (fun _ hx => he _ (mem_union_left _ hx))
  obtain ⟨q,hq,hq'⟩ := lift_poly (A₀:=B) (fun _ hx => he _ (mem_union_right _ hx))
  exact ⟨p,q,c,hc,hp',hq',hp,hq⟩

namespace Reconstruction
variable (r : Reconstruction π b ρ v M d n s)
def tp := taylor (baseMap π v) r.num
def tq := taylor (baseMap π v) r.den

theorem shifted_contact :
    Polynomial.X^n ∣ r.tp - r.tq * unwind π M.D (M.flow d) n := by
  let U := unwind π M.D (M.flow d) n
  have hh : r.tp - r.tq * U = C r.pair.A.leadingCoeff⁻¹ *
      (row π ρ v U b.P b.Q*r.pair.A + row π ρ v U b.R b.S*r.pair.B) := by
    simp only [tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
      map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
      Polynomial.map_map]
    ring
  exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.contact _

theorem shifted_grid (i : I) :
    eval (baseMap π (nodeAt ρ v i)) r.tp =
      eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) := by
  simp only [tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
  change eval (((baseMap π).comp ρ) (P1.node i)) _ =
    eval (((baseMap π).comp ρ) (P1.node i)) _ * ((baseMap π).comp ρ) (f.r i)
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
    b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
  ring

theorem lifted_contact (h : LiftsPair π p q r.tp r.tq c₀) (i : ℕ) (hi : i < n) :
    π (p.coeff i) = ((q.map π)*unwind π M.D (M.flow d) n).coeff i := by
  have he := Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
  rw [coeff_sub,sub_eq_zero] at he
  rw [←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]

theorem lifted_grid (h : LiftsPair π p q r.tp r.tq c₀) (i : I) :
    gridValue ρ v p i - gridValue ρ v q i * MvPolynomial.C (ρ (f.r i)) ∈ RingHom.ker π := by
  rw [RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
    h.left,h.right,eval_mul,eval_mul,eval_C]
  change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
    c₀*eval (baseMap π (nodeAt ρ v i)) r.tq * baseMap π (ρ (f.r i)) = 0
  rw [r.shifted_grid,mul_assoc,sub_self]

theorem sites {a₀ : Fin 4} (h : LiftsPair π p q r.tp r.tq c₀)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 37236) (hn : 234441 < n) :
    Sites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q) := by
  have hphy := r.physical hjet.constant hjet.unit hjet.fresh (by omega : 0<n) hs
  have hp : p.natDegree ≤ 234368 := h.psize.trans (by rw [tp,natDegree_taylor];exact hphy.num)
  have hq : q.natDegree ≤ 102332 := h.qsize.trans (by rw [tq,natDegree_taylor];exact hphy.den)
  apply local_sites (n:=n) hjet.inside _ (r.lifted_grid h)
  intro z hz
  have hw := (hreg z hz).run (fun i => (translate ρ v (f.g z)).coeff i)
    (by rw [hval];exact hjet.init _ hz)
    (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
  have ho := r.orbit.covers hjet.char (by omega : 4 ≤ n) (hx _ hz)
    (hreg z hz).unit hw (hsee _ hz)
  have hw' : (translate ρ v (f.g z)).natDegree ≤ 132062 := by
    rw [translate,natDegree_taylor]
    exact (natDegree_map_le ..).trans (f.degree (hjet.inside hz))
  exact ⟨_,_,at_regular (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩

end Reconstruction
end FS16Aster71
end
end

/- AsterWidth71 -/
section
/-! Linear coefficient rank after extending scalars to the Taylor base. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}

variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {W : Submodule E G}

theorem coeff_rank_tower (k E : Type) [Field k] [Field E] [Algebra k E]
    [Algebra k G] [Algebra E G] [IsScalarTower k E G] (A B : Polynomial G) (n : ℕ) :
    Module.finrank E ↥(tableSpace E A B ^ n : Submodule E G) ≤ coeffRank k A B n := by
  rw [coeffRank,tableSpace,tableSpace,Submodule.span_pow,Submodule.span_pow]
  apply Submodule.finrank_span_le_finrank_span
  induction n with
  | zero => rw [pow_zero];exact Set.finite_singleton _
  | succ n ih => rw [pow_succ];exact ih.mul (finite_entries A B)

theorem powered_image
    (θ : MvPolynomial (Fin 4) E →ₐ[E] G) (c : G)
    (h : ∀ p ∈ V,c*θ p ∈ W) (n : ℕ) :
    ∀ p ∈ V^n,c^n*θ p ∈ W^n := by
  induction n with
  | zero =>
    intro p hp
    rw [pow_zero] at hp
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hp
    rw [pow_zero,pow_zero,one_mul,θ.commutes]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | succ n ih =>
    intro p hp
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [pow_succ,pow_succ,map_mul,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (ih _ ha) (h _ hb)
    · rw [map_add,mul_add];exact add_mem ha hb

theorem holds_mix (h : ∀ i,A₀.coeff i ∈ W)
    (v : Polynomial E) (i : ℕ) :
    ((v.map (algebraMap E G))*A₀).coeff i ∈ W := by
  rw [coeff_mul]
  apply Submodule.sum_mem
  intro j _
  rw [coeff_map,←Algebra.smul_def]
  exact W.smul_mem _ (h _)

theorem holds_taylor (h : ∀ i,A₀.coeff i ∈ W) (v : E) (i : ℕ) :
    (taylor (algebraMap E G v) A₀).coeff i ∈ W := by
  rw [taylor_coeff,eval_eq_sum_range]
  apply Submodule.sum_mem
  intro j _
  rw [hasseDeriv_coeff,←map_pow,mul_comm,←Algebra.smul_def]
  apply W.smul_mem
  rw [←map_natCast (algebraMap E G),←Algebra.smul_def]
  exact W.smul_mem _ (h _)

theorem mix_in_table (A B : Polynomial G) (p q : Polynomial K)
    (ρ : K →+* E) (v : E) (i : ℕ) :
    (taylor (algebraMap E G v)
      (p.map ((algebraMap E G).comp ρ)*A + q.map ((algebraMap E G).comp ρ)*B)).coeff i ∈
      tableSpace E A B := by
  apply holds_taylor
  intro j
  rw [coeff_add,←Polynomial.map_map,←Polynomial.map_map]
  exact add_mem (holds_mix (fun l => Submodule.subset_span (Or.inl ⟨l,rfl⟩)) _ _)
    (holds_mix (fun l => Submodule.subset_span (Or.inr ⟨l,rfl⟩)) _ _)

end FS16Aster71
end
end

/- AsterCover71 -/
section
/-! Degree-bounded separation by the actual continued numerator and
denominator. The common multiplier drops out independently in each degree. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E : Type} [Field E]
  {P J D A : Ideal (MvPolynomial (Fin 4) E)} {g : MvPolynomial (Fin 4) E}
  {x : Fin 4 → E} {q t n d : ℕ} {a b : ℚ}

variable {f : Family} {T : Finset K} {u : K → Fin 4 → E}
  {V U : Submodule E (MvPolynomial (Fin 4) E)} {z y : K} {F : I → MvPolynomial (Fin 4) E}

variable {p q : Polynomial (MvPolynomial (Fin 4) E)} {w : Polynomial E}
  {i : ℕ} {c : E}  {m : ℕ}

variable {L : MvPolynomial (Fin 4) E} {H : ℕ → MvPolynomial (Fin 4) E}

variable {G : Type} [Field G] {π : MvPolynomial (Fin 4) E →+* G}
  {M : Motion E (Fin 4)} {d : Derivation ℤ E E} {ρ : K →+* E} {v : E}

variable {A₀ B₀ : Polynomial G} {s : ℕ} {b : f.Basis} {c₀ : G}

section
variable {k : Type} [Field k] [Algebra k E] [Algebra k G] [Algebra E G]
  [IsScalarTower k E G] {θ : MvPolynomial (Fin 4) E →ₐ[E] G}
  {a₀ : Fin 4}

theorem Sites.cover (h : Sites f (RingHom.ker θ.toRingHom) V T u F)
    (h0 : ∃ p ∈ V,θ p ≠ 0)
    (hc : c₀ ≠ 0) (hw : ∀ p ∈ V,c₀*θ p ∈ tableSpace E A₀ B₀) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k A₀ B₀) := by
  obtain ⟨l,hl⟩ := h.separate
  refine ⟨l,fun t n hn => ?_⟩
  let L := (LinearMap.mul E G (c₀^n)).comp θ.toLinearMap
  have hk : LinearMap.ker L ≤ (RingHom.ker θ.toRingHom).restrictScalars E := by
    intro p hp
    change c₀^n * θ p = 0 at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hc)
  have hr : FiniteDimensional E ↥(tableSpace E A₀ B₀ ^ n : Submodule E G) :=
    Fresh.table_finite _ _ _ _
  obtain ⟨W,hW,hb,hh⟩ := (hl t n hn).smaller hk (powered_image θ c₀ hw n)
  refine ⟨_,W,?_,hW,hb.trans (coeff_rank_tower k E _ _ n),hh⟩
  obtain ⟨p,hp,he⟩ := h0
  intro h'
  exact he ((RingHom.ker_isPrime θ.toRingHom).mem_of_pow_mem n
    (h' (Ideal.pow_mem_pow (forms_mem hp) _)))

namespace Reconstruction

variable (r : Reconstruction θ.toRingHom b ρ v M d n s)

theorem lifted_span (h : LiftsPair θ.toRingHom p q r.tp r.tq c₀) :
    ∀ g ∈ pool p q,c₀⁻¹*θ g ∈ tableSpace E r.A r.B := by
  let L := (LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
  change pool p q ≤ (tableSpace E r.A r.B).comap L
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · change c₀⁻¹*θ.toRingHom (p.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tp,num,Duo.mixP,base_is]
    exact mix_in_table _ _ _ _ _ _ _
  · change c₀⁻¹*θ.toRingHom (q.coeff i) ∈ tableSpace E r.A r.B
    rw [←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
    rw [tq,den,Duo.mixQ,base_is]
    exact mix_in_table _ _ _ _ _ _ _

theorem cover_theta (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees θ.toRingHom M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
    (hs : s ≤ 37236) (hn : 234441 < n) :
    Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B) := by
  obtain ⟨p,q,c,h⟩ := r.clear.lifts_pair r.tp r.tq
  apply (r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
  refine ⟨q.coeff 0,pool_right p q 0,?_⟩
  change θ.toRingHom (q.coeff 0) ≠ 0
  rw [←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
  exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))

end Reconstruction
end

section
variable {a₀ : Fin 4}
variable {k₀ : Type} [Field k₀] [Algebra k₀ G]

theorem Reconstruction.covered (r : Reconstruction π b ρ v M d n s)
    (κ : k₀ →+* E)
    (hκ : ∀ c : k₀,baseMap π (κ c) = algebraMap k₀ G c)
    (hjet : JetData f ρ v d u T a₀ n) (hval : M.value = 0)
    (hreg : ∀ z ∈ T,M.Regular d (u z))
    (hsee : ∀ z ∈ T,Sees π M r.deriv (u z))
    (hx : ∀ z ∈ T,u z ∈ MvPolynomial.zeroLocus E (RingHom.ker π))
    (hs : s ≤ 37236) (hn : 234441 < n) :
    Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B) := by
  letI := κ.toAlgebra
  letI := (baseMap π).toAlgebra
  letI : IsScalarTower k₀ E G := IsScalarTower.of_algebraMap_eq fun a => (hκ a).symm
  let θ₀ : MvPolynomial (Fin 4) E →ₐ[E] G := {π with commutes' := fun _ => rfl}
  exact Reconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end

end FS16Aster71
end
end

/- AsterScalarRank71 -/
section
/-! The scalar coefficient bound at arbitrary dimension, assuming the
physical equations, plus the singular determinant, cut out a component. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable [Algebra k F] [Infinite E]

theorem Reconstruction.scalar_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (scalarMotion d R).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : ChartBound k (RingHom.ker φ)
      ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((51000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ := newPoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.old hd hc hι hf hp hr.bounds.2.2.1
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ,ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hsep : φ (MvPolynomial.pderiv 3 R) ≠ 0 := by
    have h0 : φ (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 := g.orbit.denom
    rw [map_mul] at h0
    exact left_ne_zero_of_mul h0
  have hor := ho.orbit h hd hδ (hgen _ hR hR') hsep
  have hθ : θ (MvPolynomial.X (scalarMotion d R).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (MvPolynomial.X 0) = _
    rw [newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))

end FS16Aster71
end
end

/- AsterGrow71 -/
section
/-! A monomial tile containing a full ordinary simplex yields a
uniform lower bound on its leading affine coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable {E σ : Type} [Field E] [Fintype σ] [Nonempty σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}

variable {B : Box σ}

theorem Box.grow_rank (hq : ∀ i,q*B.S i ≤ B.a) (hv : ∀ i,q*B.T i ≤ B.b)
    (n : ℕ) (P : Ideal (MvPolynomial σ E)) :
    affineHilbertFunction P (n*q) ≤ affineHilbertFunction ((B.chart E).pull P) n := by
  let L := ((B.chart E).factor P).toLinearMap.domRestrict
    (quotientDegreeLE ((B.chart E).pull P) n)
  have he : quotientDegreeLE P (n*q) ≤ LinearMap.range L := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_quotientDegreeLE.mp hp
    have hw (W : σ → ℕ) (c : ℕ) (h : ∀ i,q*W i ≤ c) :
        WeightCap W (c*n) g := by
      let m := univ.sup W
      apply (weight_ordinary (k:=m) (fun i => le_sup (f:=W) (mem_univ i)) g).mono
      have hm : q*m ≤ c := by
        obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup univ univ_nonempty W
        unfold m
        rw [hj]
        exact h j
      exact (Nat.mul_le_mul_right m hg).trans (by
        rw [mul_assoc,mul_comm n];exact Nat.mul_le_mul_right _ hm)
    obtain ⟨Q,hQ,hh⟩ := B.lift (hw _ _ hq) (hw _ _ hv)
    exact ⟨⟨Ideal.Quotient.mk _ Q,mk_mem_quotientDegreeLE hQ⟩,by
      change Ideal.Quotient.mk P ((B.chart E).tile Q) = _
      rw [hh]⟩
  exact (Submodule.finrank_mono he).trans L.finrank_range_le

theorem Box.grow_coeff (hp : 0 < q) (hq : ∀ i,q*B.S i ≤ B.a) (hv : ∀ i,q*B.T i ≤ B.b)
    (hd : dim P = d) :
    (affineHilbertPolynomial P).leadingCoeff * (q:ℚ)^d ≤ coeff (B.chart E) P d := by
  by_contra! ht
  obtain ⟨c,hc,hc'⟩ := exists_between ht
  have hl : c/(q:ℚ)^d < (affineHilbertPolynomial P).coeff d := by
    rw [div_lt_iff₀ (by positivity)]
    rwa [Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = d from hd] at hc'
  let U := (B.chart E).pull P
  have hh : Cap (affineHilbertFunction U) d (coeff (B.chart E) P d) :=
    ⟨_,((B.chart E).dimension P).trans_le hd.le,le_rfl,
      (eventually_eval_affineHilbertPolynomial U).mono fun _ h => h.ge⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lower_eventual hd hl)
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (hh.strict hc)).exists
  have h' := hN (n*q) (hn.trans (Nat.le_mul_of_pos_right n hp))
  rw [Nat.cast_mul,mul_pow,←mul_assoc,mul_right_comm,div_mul_cancel₀ _ (by positivity)] at h'
  have hs : (affineHilbertFunction P (n*q):ℚ) ≤ affineHilbertFunction U n := by
    exact_mod_cast Box.grow_rank hq hv n P
  exact h'.not_ge (hs.trans he.le)

end FS16Aster71
end
end

end
end
