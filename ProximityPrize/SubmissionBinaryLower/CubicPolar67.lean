import ProximityPrize.SubmissionBinaryLower.B6401KerD2
set_option Elab.async false

set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ProximityPrize.SubmissionBinaryLower.CubicPolar67
open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {K : Type*} [Field K] [CharP K 2]

/- At a fitted point allow the slope to vary by (X - x) S. Both local
coordinates remain divisible by (X - x)^2. The polar of a cubic scales
by the cube of the slope multiplier under this substitution. -/
def slope (x : K) (P : K[X]) : K[X][X] :=
 C P.derivative + C (X - C x) * X

def lineMap (P : K[X]) (R : K[X][X]) : ContactPoly K →+* K[X][X] :=
 eval₂RingHom (C.comp (evalRingHom P)) R

def locMap (x y : K) (P : K[X]) (R : K[X][X]) : LocalPoly K →+* K[X][X] :=
 eval₂RingHom
  (eval₂RingHom (eval₂RingHom (C.comp C) R)
   (C (P - C y) - C (X - C x) * R))
  (C (X - C x) ^ 2)

private theorem ceq {L : Type*} [CommRing L] [CharP L 2] (a b : L) :
    (a-b)^2 = a^2+b^2 := by
 calc
  _ = a^2+b^2-2*a*b := by ring
  _ = _ := by rw [show (2:L)=0 from CharTwo.two_eq_zero]; ring

private theorem plusSelf {L : Type*} [CommRing L] [CharP L 2] (a : L) : a + a = 0 := by
 rw [← two_mul, CharTwo.two_eq_zero, zero_mul]

private theorem loc_basis (x y : K) (P : K[X]) (R : K[X][X]) (e : ℕ × ℕ × ℕ × ℕ) :
    locMap x y P R (kerDLocalPoly x y e) = lineMap P R (kerDBasisPoly e) := by
 have lC (a : K) : locMap x y P R (locC a) = C (C a) := by simp [locMap,locC]
 have lR : locMap x y P R locR = R := by simp [locMap,locR]
 have lW : locMap x y P R locW = C (P-C y)- C (X-C x)*R := by simp [locMap,locW]
 have lT : locMap x y P R locT = C (X - C x) ^ 2 := by simp [locMap,locT]
 have a : locMap x y P R (locC (x^2)+locT) = C X ^ 2 := by
  rw [map_add,lC,lT,map_sub,ceq,map_pow,map_pow]
  rw [add_comm (C X ^ 2),← add_assoc,plusSelf,zero_add]
 have b : locMap x y P R (locC (y^2)+localU) = C P ^ 2 := by
  unfold localU
  rw [map_add,lC,map_add,map_pow (locMap x y P R),map_mul,map_pow (locMap x y P R),lW,lT,lR,ceq,mul_pow,add_assoc,
    plusSelf,add_zero,map_sub,ceq,map_pow,map_pow,add_comm (C P ^ 2),←add_assoc,plusSelf,zero_add]
 have c : locMap x y P R (locC y+locC x*locR+locW) = C P+C X*R := by
  rw [map_add,map_add,lC,map_mul,lC,lR,lW,map_sub,map_sub]
  have h2 : (2:K[X][X])=0 := CharTwo.two_eq_zero
  linear_combination (C (C x) - C X) * R * h2
 have r : lineMap P R cR = R := by simp [lineMap,cR]
 have u : lineMap P R cX = C X := by simp [lineMap,cX]
 have v : lineMap P R cY = C P := by simp [lineMap,cY]
 unfold kerDBasisPoly kerDLocalPoly
 rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,lR,c,a,b]
 simp only [map_mul,map_pow,map_add,r,v,u]

theorem loc_div {x y : K} {P : K[X]} (fit : P.eval x = y)
    {k : ℕ} {H : LocalPoly K} (ord : twOrdGE H k) :
    C (X-C x) ^ (2*k) ∣ locMap x y P (slope x P) H := by
 have hd : C (X-C x) ^ 2 ∣ C (P-C y) - C (X-C x) * slope x P := by
  have hh := map_dvd (C : K[X] →+* K[X][X]) (sq_dvd_contact_w x P)
  rw [map_pow,map_sub _ (P-C (P.eval x)),map_mul,fit] at hh
  rw [slope,mul_add,← sub_sub,← mul_assoc,← sq]
  exact dvd_sub hh (dvd_mul_right _ _)
 rw [locMap]
 change C (X-C x) ^ (2*k) ∣ eval₂ _ _ H
 rw [eval₂_eq_sum_range]
 apply Finset.dvd_sum; intro p _
 change C (X-C x) ^ (2*k) ∣ eval₂ _ _ (H.coeff p)*_
 rw [eval₂_eq_sum_range,Finset.sum_mul]
 apply Finset.dvd_sum; intro q _
 by_cases h : p+q<k
 ·have hz : (H.coeff p).coeff q = 0 := ord p q h
  simp [hz]
 ·have h1 : C (X-C x)^(2*q)∣(C (P-C y)-C (X-C x)*slope x P)^q := by
   rw [pow_mul]; exact pow_dvd_pow_of_dvd hd q
  have h2 : C (X-C x)^(2*p)=(C (X-C x)^2)^p := by rw [pow_mul]
  have h3 : C (X-C x)^(2*k)∣C (X-C x)^(2*q)*C (X-C x)^(2*p) := by
   rw [←pow_add]; exact pow_dvd_pow _ (by omega)
  rw [←h2,mul_assoc]
  exact h3.trans (dvd_mul_of_dvd_right (mul_dvd_mul h1 dvd_rfl) _)

theorem slope_div {x y : K} {P : K[X]} {w W k : ℕ} (fit : P.eval x = y)
    (f : KerDIdx w W 3 → K)
    (ord : twOrdGE (∑ e,locC (f e) * kerDLocalPoly x y e.1) k) :
    C (X-C x) ^ (2*k) ∣ lineMap P (slope x P) (∑ e,cC (f e)*kerDBasisPoly e.1) := by
 have h := loc_div fit ord
 have lc (a : K) : locMap x y P (slope x P) (locC a) = lineMap P (slope x P) (cC a) := by
  simp [lineMap,locMap,cC,locC]
 simpa only [map_sum,map_mul,lc,loc_basis] using h

section
variable {L : Type*} [CommRing L]

def polar (Q : L[X]) : L := Q.coeff 0 * Q.coeff 3 - Q.coeff 1 * Q.coeff 2

theorem four (Q : L[X]) (hd : Q.natDegree ≤ 3) :
    Q = C (Q.coeff 0) + C (Q.coeff 1)*X + C (Q.coeff 2)*X^2 + C (Q.coeff 3)*X^3 := by
 conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < 4 by omega)]
 simp [Finset.sum_range_succ]

private theorem polar_four (a b c d : L) :
    polar (C a + C b*X + C c*X^2 + C d*X^3) = a*d - b*c := by
 simp [polar,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]

theorem polar_ne [IsDomain L] (Q : L[X])
    (hi : Irreducible Q) (hd : Q.natDegree = 3) (pr : Prime Q) : polar Q ≠ 0 := by
 intro hz
 let a := Q.coeff 0
 let b := Q.coeff 1
 let c := Q.coeff 2
 let d := Q.coeff 3
 have de : d ≠ 0 := by
  change Q.coeff 3 ≠ 0
  rw [←hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hi.ne_zero
 have he : a*d = b*c := sub_eq_zero.mp hz
 have hp : Q ∣ (C c + C d*X)*(C b + C d*X^2) := by
  refine ⟨C d, ?_⟩
  have eq : C a * C d = C b * C c := by rw [← map_mul,he,map_mul]
  conv_rhs => rw [four Q hd.le]
  change (C c + C d*X)*(C b + C d*X^2) =
    (C a + C b*X + C c*X^2 + C d*X^3) * C d
  linear_combination -eq
 have h1 : (C c + C d*X).natDegree = 1 := by
  rw [add_comm,natDegree_add_eq_left_of_natDegree_lt]
  ·simp [de]
  ·simp [de]
 have h2 : (C b + C d*X^2).natDegree = 2 := by
  rw [add_comm,natDegree_add_eq_left_of_natDegree_lt]
  ·simp [de]
  ·simp [de]
 rcases pr.dvd_or_dvd hp with h|h
 ·have := natDegree_le_of_dvd h (by intro z; rw [z,natDegree_zero] at h1; omega)
  omega
 ·have := natDegree_le_of_dvd h (by intro z; rw [z,natDegree_zero] at h2; omega)
  omega

theorem change_slope [CharP L 2] (a b c d u v : L) :
   polar (C a + C b * (C u + C v*X) + C c * (C u + C v*X)^2 + C d * (C u + C v*X)^3)
    = v^3 * (a*d-b*c) := by
 have hs : (C u + C v*X)^2 = C u ^ 2 + (C v * X)^2 := by
  rw [add_sq, show (2:L[X])=0 from CharTwo.two_eq_zero]
  ring
 have eq : C a + C b * (C u + C v*X) + C c * (C u + C v*X)^2 + C d * (C u + C v*X)^3 =
    C (a+b*u+c*u^2+d*u^3) + C (v*(b+d*u^2))*X + C (v^2*(c+d*u))*X^2 + C (v^3*d)*X^3 := by
  rw [show (C u + C v*X)^3 = (C u + C v*X)^2*(C u + C v*X) from pow_succ _ 2,hs]
  simp only [map_add,map_mul,map_pow]; ring
 rw [eq,polar_four]; ring
end

theorem order_of_fit {x y : K} {P : K[X]} {w W k : ℕ} (fit : P.eval x = y)
    (f : KerDIdx w W 3 → K) (Q : ContactPoly K)
    (eq : Q = ∑ e,cC (f e)*kerDBasisPoly e.1) (hd : Q.natDegree ≤ 3)
    (ord : twOrdGE (∑ e,locC (f e) * kerDLocalPoly x y e.1) k) :
    (X-C x)^(4*k-3) ∣ (polar Q).eval P := by
 have hh := slope_div fit f ord
 rw [←eq] at hh
 let H := lineMap P (slope x P) Q
 have e : polar H = (X-C x)^3 * (polar Q).eval P := by
  change polar (lineMap P (slope x P) Q) = _
  conv_lhs => rw [four Q hd]
  have c (g:BiPoly K) : lineMap P (slope x P) (C g) = C (g.eval P) := by simp [lineMap]
  have r : lineMap P (slope x P) X = slope x P := by simp [lineMap]
  simp only [map_add,map_mul,map_pow,c,r]
  unfold slope
  rw [change_slope]
  simp only [polar,eval_mul,eval_sub]
 have hdv (j:ℕ) : (X-C x)^(2*k) ∣ H.coeff j := by
  change C (X-C x) ^ (2*k) ∣ H at hh
  rw [← map_pow] at hh
  obtain ⟨G,hG⟩ := hh
  rw [hG,coeff_C_mul]; exact dvd_mul_right _ _
 have h : (X-C x)^(4*k) ∣ polar H := by
  rw [show 4*k=2*k+2*k by omega,pow_add]
  exact dvd_sub (mul_dvd_mul (hdv 0) (hdv 3)) (mul_dvd_mul (hdv 1) (hdv 2))
 by_cases hk : k=0
 ·simp [hk]
 rw [e,show 4*k=3+(4*k-3) by omega,pow_add] at h
 exact (mul_dvd_mul_iff_left (pow_ne_zero 3 (X_sub_C_ne_zero x))).mp h

open B6401KerD2
private theorem evbound {Q : ContactPoly K} {w W : ℕ} (hw : wdeg w Q ≤ W)
    {P : K[X]} (hp : P.natDegree ≤ w) (j : ℕ) :
    ((Q.coeff j).eval P).natDegree ≤ W-j*(w-1) := by
 rw [eval_eq_sum_range]
 refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
 by_cases hc : (Q.coeff j).coeff i=0
 ·simp [hc]
 ·refine natDegree_mul_le.trans ?_
  have h := (wdegBi_le_iff _ _ _).mp (wdegBi_coeff_le hw j) i _
    (leadingCoeff_ne_zero.mpr hc)
  have hpj : (P^i).natDegree ≤ i*w := natDegree_pow_le.trans (Nat.mul_le_mul_left i hp)
  omega

theorem hit_bound {ι : Type*} [DecidableEq ι] [Fintype ι] {w W : ℕ}
    (x : ι ↪ K) (y : ι → K) (S : Finset ι) {P : K[X]} (hp : P.natDegree ≤ w)
    (fit : ∀ i∈S, P.eval (x i) = y i)
    (f : KerDIdx w W 3 → K) (Q : ContactPoly K)
    (eq : Q = ∑ e,cC (f e)*kerDBasisPoly e.1) (hd : Q.natDegree ≤ 3)
    (hw : wdeg w Q ≤ W) (lo : 3*(w-1) ≤ W)
    (ne : (polar Q).eval P ≠ 0)
    (k : ι → ℕ) (ord : ∀ i,twOrdGE (∑ e,locC (f e) * kerDLocalPoly (x i) (y i) e.1) (k i)) :
    (∑ i, if i∈S then 4*k i-3 else 0) ≤ 2*W-3*(w-1) := by
 refine (sum_ord_univariate_le x Finset.univ _ ne _ ?_).trans ?_
 ·intro i _
  split_ifs with h
  ·exact order_of_fit (fit i h) f Q eq hd (ord i)
  ·simp
 ·rw [polar,eval_sub,eval_mul,eval_mul]
  have h0 := evbound hw hp 0
  have h1 := evbound hw hp 1
  have h2 := evbound hw hp 2
  have h3 := evbound hw hp 3
  apply (natDegree_sub_le _ _).trans
  apply max_le <;> apply natDegree_mul_le.trans <;> omega

theorem y_bound {L : Type*} [CommRing L] [IsDomain L] (Q : ContactPoly L)
    {w W B : ℕ} (hw : wdeg w Q ≤ W) (bound : W < (B+1)*w) :
    (polar Q).natDegree ≤ B+B := by
 have h (j:ℕ) : (Q.coeff j).natDegree ≤ B := by
  by_cases hz : Q.coeff j=0
  ·simp [hz]
  have htop := (wdeg_le_iff _ _ _).mp hw j _ _
    (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hz))
  by_contra! hl
  have hh : (B+1)*w ≤ (Q.coeff j).natDegree*w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hl)
  omega
 exact (natDegree_sub_le _ _).trans (max_le
  (natDegree_mul_le.trans (Nat.add_le_add (h 0) (h 3)))
  (natDegree_mul_le.trans (Nat.add_le_add (h 1) (h 2))))

theorem seed_bound (Q : ContactPoly K[X]) {H : ℕ} (hw : wYZ 1 Q ≤ H) (j i : ℕ) :
    (((polar Q).coeff j).coeff i).natDegree ≤ H+H := by
 have h (a b:ℕ) : (((Q.coeff a * Q.coeff b).coeff j).coeff i).natDegree ≤ H+H := by
  rw [coeff_mul,finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
  simp only [Function.comp_apply, coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_Z_le_of_wYZ hw a r.1 s.1)
    (natDegree_Z_le_of_wYZ hw b r.2 s.2))
 rw [polar,coeff_sub,coeff_sub]
 exact (natDegree_sub_le _ _).trans (max_le (h 0 3) (h 1 2))

theorem special (Q : ContactPoly K[X]) (P : K[X]) (z : K) :
    (polar (evalZContact Q z)).eval P =
     ((polar Q).map (Polynomial.mapRingHom (evalRingHom z))).eval P := by
 simp [polar,evalZContact,coeff_map]

end
end ProximityPrize.SubmissionBinaryLower.CubicPolar67
