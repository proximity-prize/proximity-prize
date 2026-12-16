import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import Mathlib.Algebra.Polynomial.Expand

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ProximityPrize.SubmissionBinaryLower.B6402LocalInput.Sharp
open Polynomial P64Found P64LineOrder B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402MixedDegree
noncomputable section
variable {K : Type*} [Field K] [CharP K 2]
local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing
local notation (priority := high) "X" => Polynomial.X
local notation "A" => Polynomial K
local notation "U" => LocalPoly (Polynomial K)

/-- In the ordinary spatial coordinate, one power of slope is paid by
one power of the spatial displacement. -/
def Paid (p:U) : Prop := ∀ j,WtLE 1 0 0 j (p.coeff j)

lemma Paid.add {p q:U} (a : Paid p) (b : Paid q) : Paid (p+q) := by
  intro j u v l h
  rw [coeff_add,c3_add] at h
  by_cases z : c3 (p.coeff j) u v l = 0
  · rw [z,zero_add] at h; exact b j u v l h
  exact a j u v l z

lemma Paid.mul {p q:U} (a : Paid p) (b : Paid q) : Paid (p*q) := by
  intro j u v l h
  rw [coeff_mul,c3_sum] at h
  by_contra ht
  apply h
  apply Finset.sum_eq_zero
  intro r hr
  have ht' := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
  by_contra hn
  exact ht (((a r.1).mul (b r.2) u v l hn).trans ht'.le)

lemma paidC (a:A) : Paid (locC a) := by
  intro j u v l h
  by_cases hz : u=0
  · simp [hz]
  exfalso
  apply h
  by_cases hj : j=0 <;> by_cases hv : v=0 <;> simp [locC,c3,coeff_C,hj,hv,hz]

lemma paidW : Paid (locW : U) := by
  intro j u v l h
  by_cases hz : u=0
  · simp [hz]
  exfalso
  apply h
  by_cases hj : j=0 <;> by_cases hv : 1=v <;> simp [locW,c3,coeff_C,coeff_X,coeff_one,hj,hv,hz]

lemma paidX : Paid (X : U) := by
  intro j u v l h
  by_cases hz : u=0
  · simp [hz]
  exfalso
  apply h
  by_cases hj : 1=j <;> by_cases hv : v=0 <;> simp [c3,coeff_one,coeff_X,hj,hv,hz]

lemma paidXR : Paid (X * locR : U) := by
  intro j u v l h
  have eq : (X * locR : U).coeff j = if j=1 then C X else 0 := by
    rw [mul_comm];exact coeff_C_mul_X _ _
  rw [eq] at h
  split_ifs at h with hj
  · by_cases hv : v=0
    · by_cases hu : 1=u
      · simp [hj,←hu]
      simp [c3,coeff_C,coeff_X,hv,hu] at h
    simp [c3,coeff_C,hv] at h
  simp [c3] at h

lemma Paid.pow {p:U} (a : Paid p) (n:ℕ) : Paid (p^n) := by
  induction n with
  | zero => simpa [locC] using paidC (1:A)
  | succ n ih => rw [pow_succ]; exact ih.mul a

lemma paid_poly {R:Type*} [CommRing R] (f : R →+* U) (x:U)
    (h : ∀u,Paid (f u)) (hx : Paid x) (g : R[X]) :
    Paid (eval₂RingHom f x g) := by
  induction g using Polynomial.induction_on with
  | C a => simpa using h a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a _ =>
    rw [map_mul,map_pow]
    simpa using (h a).mul (hx.pow (n+1))

def bi (x:K) (y:A) : BiPoly A →+* U :=
  eval₂RingHom (eval₂RingHom ((C.comp C).comp C) (locC (C x)+X)) (locC y+locW+X*locR)
def contact (x:K) (y:A) : ContactPoly A →+* U :=
  eval₂RingHom (bi x y) locR

lemma paid_bi (x:K) (y:A) (p:BiPoly A) : Paid (bi x y p) := by
  unfold bi
  apply paid_poly
  · intro u
    apply paid_poly
    · intro v
      exact paidC v
    exact (paidC (C x)).add paidX
  exact ((paidC y).add paidW).add paidXR

lemma paid_contact (x:K) (y:A) (F:ContactPoly A)
    (slope:F.natDegree=1) (bad:evalXAt (F.coeff 1) x=0) :
    Paid (contact x y F) := by
  have div : C (X-C (C x)) ∣ F.coeff 1 := by
    rw [C_dvd_iff_dvd_coeff]
    intro k
    apply Polynomial.dvd_iff_isRoot.mpr
    have hh := congrArg (fun p : Polynomial A => p.coeff k) bad
    simpa [evalXAt,coeff_map,IsRoot.def] using hh
  obtain ⟨p,hp⟩ := div
  have cv : bi x y (C (X-C (C x))) = X := by
    simp [bi,locC]
  have eq : contact x y F = bi x y (F.coeff 0) + bi x y p * (X*locR) := by
    unfold contact
    rw [coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<2 by omega)]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
    rw [hp,map_mul,cv]
    ring
  rw [eq]
  exact (paid_bi _ _ _).add ((paid_bi _ _ _).mul paidXR)

lemma expand_basis (x:K) (y:A) (e:ℕ×ℕ×ℕ×ℕ) :
    expand (Fibre K) 2 (kerDLocalPoly (C x) y e) = contact x y (kerDBasisPoly e) := by
  have xc : contact x y cX=locC (C x)+X := by simp [contact,bi,cX]
  have yc : contact x y cY=locC y+locW+X*locR := by simp [contact,bi,cY]
  have rc : contact x y cR=locR := by simp [contact,cR]
  have twice : (2:U)=0 := CharP.cast_eq_zero _ 2
  have h1 : contact x y (cY+cX*cR) = locC y + locC (C x)*locR + locW := by
    rw [map_add,map_mul,yc,xc,rc,add_mul]
    calc
      _ = locC y+locC (C x)*locR+locW+2*(X*locR) := by ring
      _ = _ := by rw [twice,zero_mul,add_zero]
  have h2 : contact x y (cX^2)=locC (C x ^ 2)+X^2 := by
    rw [map_pow,xc,add_sq,twice,zero_mul,zero_mul,add_zero]
    simp [locC]
  have h3 : contact x y (cY^2)=locC (y ^ 2)+(locW^2+X^2*locR^2) := by
    rw [map_pow,yc,add_sq,twice,zero_mul,zero_mul,add_zero,add_sq,twice,
      zero_mul,zero_mul,add_zero,mul_pow,add_assoc]
    simp [locC]
  unfold kerDBasisPoly kerDLocalPoly
  conv_rhs => rw [map_mul,map_mul,map_mul,map_pow,rc,map_pow,h1,map_pow,h2,map_pow,h3]
  simp only [localU,locT,locR,locW,locC,map_add,map_mul,map_pow,expand_C,expand_X]

lemma expanded {w WF:ℕ} (x:K) (y:A) (fc:KerDIdx w WF 1→ A) :
    expand (Fibre K) 2 (localized x y fc) = contact x y (∑ e,cC (fc e)*kerDBasisPoly e.1) := by
  unfold localized
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul,map_mul,expand_basis]
  simp [locC,cC,contact,bi]

theorem shifted_factor49 {w WF q H:ℕ} (hw:0< w) (x:K) (y:A) (hy:y.natDegree≤ q)
    (fc:KerDIdx w WF 1 → A) (F:ContactPoly A)
    (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
    (ordeg:∀i,(F.coeff i).natDegree≤5) (slope:F.natDegree=1)
    (bad:evalXAt (F.coeff 1) x=0) (j:ℕ) :
    Bounds ((localized x y fc).coeff (j+1)) (2*(j+1)) 5 H := by
  have h := shifted_factor hw x y hy fc F heq height ordeg j
  refine ⟨?_,h.ordinate,h.seed⟩
  have hh := paid_contact x y F slope bad (2*(j+1))
  rw [heq,←expanded,coeff_expand_mul' (by decide : 0<2)] at hh
  exact hh

end
end ProximityPrize.SubmissionBinaryLower.B6402LocalInput.Sharp
