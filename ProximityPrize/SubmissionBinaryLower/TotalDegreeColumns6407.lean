import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import Mathlib.Algebra.BigOperators.Intervals

section Batch68GroupOfGradedShearLine6407
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinate
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402Cofactor
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
noncomputable def ydeg {A:Type*} [CommRing A] (P:ContactPoly A):ℕ:=
 (Polynomial.Bivariate.swap P).natDegree
private theorem swap_coeff {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
theorem ydeg_le_iff {A:Type*} [CommRing A] (P:ContactPoly A) (d:ℕ):
  ydeg P≤ d↔∀ k,(P.coeff k).natDegree≤ d:=by
 constructor
 ·intro h k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw[←swap_coeff P j k]
  rw[coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
 ·intro h
  unfold ydeg
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro k
  rw[swap_coeff,coeff_eq_zero_of_natDegree_lt ((h k).trans_lt hj),coeff_zero]
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinate
section
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open Polynomial B6401ContactKerD B6407RectangularOrdinate B6407ScaledShearPullback
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
theorem homogeneous_sum {ι:Type*} (s:Finset ι) (p:ι→ PP R) (d:ℕ)
  (h: ∀ i∈s,Homogeneous d (p i)):Homogeneous d (∑ i∈s,p i):=by
 intro k j ne
 simp only[finsetSum_coeff]
 exact Finset.sum_eq_zero fun i hi=> h i hi k j ne
theorem homogeneous_monomial (a:R) (k j:ℕ):
  Homogeneous (k+j) (monomial k (monomial j a)):=by
 intro l i ne
 by_cases h:k=l
 ·subst l
  have e:j≠i:=by omega
  simp[coeff_monomial,Finsupp.single_apply,e]
 ·simp[coeff_monomial,Finsupp.single_apply,h]
theorem homogeneous_pow {p:PP R} {d:ℕ} (h:Homogeneous d p) (n:ℕ):
  Homogeneous (n*d) (p^n):=by
 induction n with
 | zero=>
  rw[pow_zero,zero_mul]
  simpa only [monomial_zero_left,C_1,Nat.zero_add] using homogeneous_monomial (1:R) 0 0
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact homogeneous_mul ih h
noncomputable def shift (r:R):(PP R)→+*(PP R):=
 (taylorAlgHom (C r*X)).toRingHom
theorem homogeneous_shift {p:PP R} {d:ℕ} (hp:Homogeneous d p) (r:R):
  Homogeneous d (shift r p):=by
 have pform:homogenize d (dehom p)=p:=
  dehom_inj_on (homogeneous_homogenize _ _) hp (dehom_homogenize _ _ (dehom_degree hp))
 have lx:Homogeneous 1 ((X:PP R)+C (C r*X)):=by
  intro k j ne
  have h₁:=homogeneous_monomial (1:R) 1 0 k j
  have h₂:=homogeneous_monomial r 0 1 k j ne
  have e₁:monomial 1 (monomial 0 (1:R))=(X:PP R):=by simp[monomial_one_one_eq_X]
  have e₂:monomial 0 (monomial 1 r:R[X])=C (C r*X):=by
   simp[←C_mul_X_pow_eq_monomial]
  rw[e₁] at h₁
  rw[e₂] at h₂
  rw[coeff_add,coeff_add,h₁ (by omega),h₂,add_zero]
 rw[←pform]
 unfold homogenize
 rw[map_sum]
 apply homogeneous_sum
 intro k hk
 have kh:k≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 have ee:shift r (monomial k (monomial (d-k) ((dehom p).coeff k)))=
   C (monomial (d-k) ((dehom p).coeff k))*((X:PP R)+C (C r*X))^k:=by
  simp[shift,←C_mul_X_pow_eq_monomial]
 rw[ee]
 have h₀:Homogeneous (d-k) (C (monomial (d-k) ((dehom p).coeff k)):PP R):=by
  simpa only [zero_add,monomial_zero_left] using homogeneous_monomial ((dehom p).coeff k) 0 (d-k)
 have h₁:Homogeneous k (((X:PP R)+C (C r*X))^k):=by
  simpa only [Nat.mul_one] using homogeneous_pow lx k
 simpa only [Nat.sub_add_cancel kh] using homogeneous_mul h₀ h₁
theorem dehom_shift (r:R) (p:PP R):dehom (shift r p)=taylor r (dehom p):=by
 change ((p.comp (X+C (C r*X))).map (evalRingHom 1))=
  (p.map (evalRingHom 1)).comp (X+C r)
 rw[map_comp]
 simp
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
theorem homogeneous_univariate_cap {R:Type*} [CommRing R] {p:PP R} {d J:ℕ}
  (h:Homogeneous d p):
  (∀ k,(p.coeff k).natDegree≤ J)↔(X:R[X])^(d-J)∣dehom p:=by
 rw[X_pow_dvd_iff]
 constructor
 ·intro bound k hk
  rw[eval_coeff_of_homogeneous h,if_pos (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  have le:=bound k
  omega
 ·intro bound k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e:k+j=d
  ·have z:=bound k (by omega)
   rw[eval_coeff_of_homogeneous h,if_pos (by omega),show d-k=j by omega] at z
   exact z
  ·exact h k j e
end Field
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open Polynomial B6401ContactKerD B6401QuotInterp B6407RectangularOrdinate B6407ScaledShearPullback
open scoped Classical BigOperators
set_option maxHeartbeats 1200000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6407HomogeneousShear
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)
variable {R F:Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
 [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]
noncomputable def line (a b:R):R[X]:=C a*X+C b
private noncomputable abbrev loc:R→+*F:=algebraMap R F
noncomputable def baseChange:(PP R)→+*(PP F):=
 mapRingHom (mapRingHom (algebraMap R F))
theorem homogeneous_baseChange {p:PP R} {d:ℕ} (h:Homogeneous d p):
  Homogeneous d (baseChange (F:=F) p):=by
 intro k j ne
 simp only[baseChange,coe_mapRingHom,coeff_map,h k j ne,map_zero]
theorem dehom_baseChange (p:PP R):
  dehom (baseChange (F:=F) p)=(dehom p).map (algebraMap R F):=by
 ext k
 simp[dehom,baseChange,coeff_map,eval_map,eval_map_apply]
theorem primitive_line_power {a b:R} (an:a≠0) (hab:(line a b).IsPrimitive)
  (P:R[X]) (ell:ℕ):
  line a b^ell∣P ↔
   (X:F[X])^ell∣taylor (loc b/loc a) (P.map loc):=by
 letI:NormalizedGCDMonoid R:=Classical.choice inferInstance
 have ae:(loc a:F)≠0:=fun h=> an ((IsFractionRing.injective R F)
  (h.trans (map_zero _).symm))
 have prim:(line a b^ell).IsPrimitive:=by
  induction ell with
  | zero=> simpa only [pow_zero] using (isPrimitive_one:(1:R[X]).IsPrimitive)
  | succ n ih=> rw[pow_succ];exact ih.mul hab
 rw[prim.dvd_iff_fraction_map_dvd_fraction_map F,Polynomial.map_pow]
 let e:F[X] ≃ₐ[F] F[X]:=taylorEquiv (loc b/loc a)
 have moved:e ((line a b).map loc)=C (loc a)*X:=by
  change taylor (loc b/loc a) ((line a b).map loc)=_
  simp only[line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
  rw[mul_add,←C_mul,mul_div_cancel₀ (loc b) ae,add_assoc,←map_add,CharTwo.add_self_eq_zero,
   map_zero,add_zero]
 change _↔X^ell∣e (P.map loc)
 have ee:=map_dvd_iff (a:=((line a b).map loc)^ell) (b:=P.map loc) e
 rw[←ee,map_pow]
 change e ((line a b).map loc)^ell∣_↔_
 rw[moved,mul_pow]
 rw[mul_comm]
 exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ae)).pow ell).mul_right_dvd
noncomputable def nativeLinear (a b:R):PP R:=
 C (C a)*X+C (C b*X)
theorem nativeLinear_homogeneous (a b:R):Homogeneous 1 (nativeLinear a b):=by
 have e:nativeLinear a b=monomial 1 (monomial 0 a)+monomial 0 (monomial 1 b):=by
  simp[nativeLinear,←C_mul_X_pow_eq_monomial,monomial_zero_left]
 rw[e]
 intro k j h
 rw[coeff_add,coeff_add,homogeneous_monomial a 1 0 k j (by omega),
  homogeneous_monomial b 0 1 k j (by omega),add_zero]
theorem dehom_nativeLinear (a b:R):dehom (nativeLinear a b)=line a b:=by
 simp[nativeLinear,dehom,line]
theorem line_slope {a b:R} (an:a≠0):(line a b).natDegree=1:=by
 apply Nat.le_antisymm
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp[line]))
 ·apply le_natDegree_of_ne_zero
  simpa [line,coeff_mul_X]
theorem primitive_homogeneous_factor {a b:R} (an:a≠0) (ab:(line a b).IsPrimitive)
  {P:PP R} (d J:ℕ) (H:Homogeneous d P)
  (cap: ∀ k,((shift (algebraMap R F b/algebraMap R F a)
   (baseChange (F:=F) P)).coeff k).natDegree≤ J):
  ∃ Q:PP R,Homogeneous (d-(d-J)) Q ∧
   P=nativeLinear a b^(d-J)*Q:=by
 let ell:=d-J
 let r:=algebraMap R F b/algebraMap R F a
 have dv:=(homogeneous_univariate_cap (homogeneous_shift (homogeneous_baseChange (F:=F) H) r)).mp cap
 rw[dehom_shift,dehom_baseChange] at dv
 obtain ⟨q,e⟩:=(primitive_line_power (F:=F) an ab (dehom P) ell).mpr dv
 have qd:q.natDegree≤ d-ell:=by
  by_cases qn:q=0
  ·rw[qn,natDegree_zero]
   exact Nat.zero_le _
  have ne:line a b≠0:=by
   intro z
   have h:=line_slope (b:=b) an
   rw[z,natDegree_zero] at h
   contradiction
  have bnd:=dehom_degree H
  rw[e,natDegree_mul (pow_ne_zero _ ne) qn,natDegree_pow,line_slope an,mul_one] at bnd
  omega
 let Q:=homogenize (d-ell) q
 have hQ:Homogeneous (d-ell) Q:=homogeneous_homogenize _ _
 refine ⟨Q,hQ,?_⟩
 apply dehom_inj_on H
 ·have hN:=homogeneous_mul (homogeneous_pow (nativeLinear_homogeneous a b) ell) hQ
  simpa only [Nat.mul_one,Nat.add_sub_of_le (show ell≤ d from Nat.sub_le d J)] using hN
 ·rw[map_mul,map_pow,dehom_nativeLinear]
  change dehom P=line a b^ell*dehom (homogenize (d-ell) q)
  rw[dehom_homogenize _ _ qd,e]
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
variable {A:Type*} [CommRing A] [IsDomain A] [CharP A 2]
theorem second_derivative_zero (p:A[X]):p.derivative.derivative=0:=by
 ext n
 rw[coeff_derivative,coeff_derivative,coeff_zero]
 rcases Nat.mod_two_eq_zero_or_one n with even | odd
 ·have h:((n+1+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
 ·have h:((n+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only[Nat.cast_add,Nat.cast_one] at h
  simp[h]
theorem exists_primitive_denominator [IsGCDMonoid A[X]] (a:A[X]) (an:a≠0):
  ∃ g d:A[X],g≠0∧d≠0∧g.derivative=0∧a=g*d ∧
   a.derivative=g*d.derivative∧(line d d.derivative).IsPrimitive:=by
 letI:NormalizedGCDMonoid A[X]:=Classical.choice inferInstance
 let g:=gcd a a.derivative
 obtain ⟨d,e,ad,ae,ude⟩:=extract_gcd a a.derivative
 change a=g*d at ad
 change a.derivative=g*e at ae
 have gn:g≠0:=fun z=> an (by rw[ad,z,zero_mul])
 have dn:d≠0:=fun z=> an (by rw[ad,z,mul_zero])
 have gd:g∣g.derivative*d:=by
  have h:=congrArg derivative ad
  rw[derivative_mul,ae] at h
  have hh:g.derivative*d=g*e-g*d.derivative:=eq_sub_of_add_eq h.symm
  rw[hh]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
 have ge:g∣g.derivative*e:=by
  have h:=congrArg derivative ae
  rw[second_derivative_zero,derivative_mul] at h
  have hh:g.derivative*e=0-g*e.derivative:=eq_sub_of_add_eq h.symm
  rw[hh]
  exact dvd_sub (dvd_zero _) (dvd_mul_right _ _)
 have rel:g∣g.derivative:=by
  have h:=(dvd_gcd gd ge).trans (gcd_mul_left' g.derivative d e).dvd
  exact (ude.dvd_mul_right).mp h
 have zg:g.derivative=0:=by
  by_cases h:g.natDegree=0
  ·exact derivative_of_natDegree_zero h
  by_contra nz
  exact (Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd rel nz)
 have de:d.derivative=e:=by
  have h:=congrArg derivative ad
  rw[derivative_mul,zg,zero_mul,zero_add,ae] at h
  exact mul_left_cancel₀ gn h.symm
 refine ⟨g,d,gn,dn,zg,ad,by rwa [de],?_⟩
 rw[de,isPrimitive_iff_isUnit_of_C_dvd]
 intro q hq
 obtain ⟨f,hf⟩:=hq
 have all (n:ℕ):q∣(line d e).coeff n:=⟨f.coeff n,by rw[hf,coeff_C_mul]⟩
 have he:q∣e:=by simpa [line,coeff_mul_X] using all 0
 have hd:q∣d:=by simpa [line,coeff_mul_X] using all 1
 exact isUnit_of_dvd_unit (dvd_gcd hd he) ude
example (K:Type*) [Field K] [CharP K 2] (a:K[X][X]) (an:a≠0):
  ∃ g d:K[X][X],g≠0∧d≠0∧g.derivative=0∧a=g*d ∧
   a.derivative=g*d.derivative∧(line d d.derivative).IsPrimitive:=
 exists_primitive_denominator a an
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)
noncomputable def seedDegree (a:R):ℕ:=mixed 0 (C (C a):CP)
theorem seedDegree_le (a:R) (h:ℕ):
  seedDegree a≤ h↔∀ i,(a.coeff i).natDegree≤ h:=by
 rw[seedDegree,mixed_le_iff]
 constructor
 ·intro h i
  by_cases z:a.coeff i=0
  ·simp[z]
  ·simpa using h 0 0 i (by simpa using z)
 ·intro h k j i non
  by_cases k0:k=0
  ·subst k
   by_cases j0:j=0
   ·subst j
    simpa using h i
   ·simp[coeff_C,j0] at non
  ·simp[coeff_C,k0] at non
theorem seedDegree_mul {a b:R} (an:a≠0) (bn:b≠0):
  seedDegree (a*b)=seedDegree a+seedDegree b:=by
 unfold seedDegree
 rw[map_mul,map_mul,mixed_mul _ (C_ne_zero.mpr (C_ne_zero.mpr an)) (C_ne_zero.mpr (C_ne_zero.mpr bn))]
theorem seedDegree_derivative (a:R):seedDegree a.derivative≤ seedDegree a:=by
 apply (seedDegree_le _ _).mpr
 intro i
 rw[coeff_derivative]
 have n:((i:K[X])+1).natDegree=0:=by rw[←Nat.cast_succ,←C_eq_natCast,natDegree_C]
 exact natDegree_mul_le.trans (by rw[n,add_zero];exact (seedDegree_le _ _).mp le_rfl (i+1))
theorem linear_coeffs (a b:R) (k j:ℕ):
  ((nativeLinear a b).coeff k).coeff j =
   if k=1∧j=0 then a else if k=0∧j=1 then b else 0:=by
 unfold nativeLinear
 simp only[coeff_add,coeff_C_mul_X,coeff_C]
 split_ifs<;>simp_all [coeff_C,coeff_C_mul_X,coeff_X]<;>(intro eq;omega)
theorem linear_slope {a b:R} (an:a≠0):(nativeLinear a b).natDegree=1:=by
 apply Nat.le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  ext j
  rw[linear_coeffs,coeff_zero]
  split_ifs with h h'
  ·omega
  ·omega
  ·rfl
 ·apply le_natDegree_of_ne_zero
  intro z
  have t:=linear_coeffs a b 1 0
  rw[z,coeff_zero] at t
  exact an (by simpa using t.symm)
theorem linear_weight (w:ℕ) (hw:1≤ w) {a:R} (an:a≠0):
  wdeg w (nativeLinear a a.derivative)=w-1+a.natDegree:=by
 apply Nat.le_antisymm
 ·apply (wdeg_le_iff _ _ _).mpr
  intro k j i nz
  rw[linear_coeffs] at nz
  split_ifs at nz with h h'
  ·rcases h with ⟨rfl,rfl⟩
   have u:=le_natDegree_of_ne_zero nz
   omega
  ·rcases h' with ⟨rfl,rfl⟩
   have u:=(le_natDegree_of_ne_zero nz).trans (natDegree_derivative_le a)
   have h0:a.natDegree≠0:=fun hz=> nz (by rw[derivative_of_natDegree_zero hz,coeff_zero])
   omega
  ·simp at nz
 ·have c:(((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0:=by
   rw[linear_coeffs]
   simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr an
  have h:=(wdeg_le_iff w _ _).mp le_rfl 1 0 a.natDegree c
  omega
theorem linear_mixed (q:ℕ) {a:R} (an:a≠0):
  mixed q (nativeLinear a a.derivative)=q+seedDegree a:=by
 apply Nat.le_antisymm
 ·apply (mixed_le_iff _ _ _).mpr
  intro k j i nz
  rw[linear_coeffs] at nz ⊢
  split_ifs at nz ⊢ with h h'
  ·rcases h with ⟨rfl,rfl⟩
   have v:=(seedDegree_le a _).mp le_rfl i
   omega
  ·rcases h' with ⟨rfl,rfl⟩
   have v:=(seedDegree_le _ _).mp (seedDegree_derivative a) i
   omega
  ·simp at nz
 ·have h:seedDegree a≤ mixed q (nativeLinear a a.derivative)-q:=by
   apply (seedDegree_le _ _).mpr
   intro i
   by_cases z:a.coeff i=0
   ·simp[z]
   ·have v:=(mixed_le_iff q _ _).mp le_rfl 1 0 i
     (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff i≠0 by simpa [linear_coeffs] using z)
    simpa [linear_coeffs] using (Nat.le_sub_of_add_le (by simpa [linear_coeffs] using v))
  have z:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr an
  have qle:=(mixed_le_iff q _ _).mp le_rfl 1 0 a.natDegree
   (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0 by simpa [linear_coeffs] using z)
  simp only[Nat.zero_add,Nat.mul_one] at qle
  omega
private theorem contact_constant (p:R):
  contactDeriv (C (C p):CP)=C (C p.derivative):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 rcases k with _|(_|k)<;>rcases j with _|j <;>
  simp[coeff_contactDeriv,coeff_dXBi,coeff_C,Finsupp.single_apply]
theorem linear_contact (a:R):contactDeriv (nativeLinear a a.derivative)=0:=by
 have eq:nativeLinear a a.derivative=C (C a)*cR+C (C a.derivative)*cY:=by
  simp[nativeLinear,cR,cY,C_mul]
 rw[eq,contactDeriv_add,contactDeriv_mul,contactDeriv_mul,contact_constant,contact_constant,
  second_derivative_zero,contactDeriv_cR,contactDeriv_cY]
 simpa only [map_zero,mul_zero,zero_mul,add_zero,zero_add] using
  (CharTwo.add_self_eq_zero (C (C a.derivative)*cR:CP))
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
namespace ProximityPrize.SubmissionBinaryLower.B6402MissWitness
open Polynomial B6401ContactKerD B6401QuotInterp B6402PrimarySystem
open B6402ExceptionalSystem B6402ExceptionalFibres
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
noncomputable def evAt (x:K) (y:K[X]) (z:K) (P:K[X]):
  LocalPoly (Polynomial K) →+* K[X]:=
 (evalLocal x (y.eval z) P).comp
  (mapRingHom (mapRingHom (mapRingHom (evalRingHom z))))
theorem ev_localized {w W s:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X]) (fc:KerDIdx w W s→K[X]):
  evAt x y z P (localized x y fc)=
   evalContact (evalZContact (∑ e,cC (fc e)*kerDBasisPoly e.1) z) P:=by
 have hZ: ∀ f g:ContactPoly (Polynomial K),evalZContact (f*g) z=evalZContact f z*evalZContact g z:=by
  intro f g;unfold evalZContact;rw[Polynomial.map_mul]
 rw[show evalZContact (∑ e:KerDIdx w W s,cC (fc e)*kerDBasisPoly e.1) z =
    ∑ e:KerDIdx w W s,evalZContact (cC (fc e)*kerDBasisPoly e.1) z by
    unfold evalZContact;rw[Polynomial.map_sum],evalContact_sum]
 unfold localized
 rw[map_sum];apply Finset.sum_congr rfl;intro e _
 change evalLocal x (y.eval z) P (evalZLocal _ z)=_
 rw[evalZLocal_mul,evalZLocal_locC,evalZLocal_kerDLocalPoly,map_mul,evalLocal_locC,evalLocal_kerDLocalPoly,
  hZ,evalZContact_cC,evalZContact_kerDBasisPoly,evalContact_mul,evalContact_cC]
theorem exceptional_miss {w WF W s d:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X])
  (fc:KerDIdx w WF d→K[X]) (gc:KerDIdx w W s→K[X]) (h b:ℕ) (L:Fibre K)
  (hF:(localized x y fc).coeff 0=(Polynomial.X:Fibre K)^h*L)
  (rows:remainderConditions (localized x y fc) ((Polynomial.X:Fibre K)^h) L b (localized x y gc))
  (onF:evalContact (evalZContact (∑ e,cC (fc e)*kerDBasisPoly e.1) z) P=0)
  (miss:P.eval x≠y.eval z):
  ((Polynomial.X:K[X])-C x)^(2*b)∣evalContact (evalZContact (∑ e,cC (gc e)*kerDBasisPoly e.1) z) P:=by
 let ev:=evAt x y z P
 have hw:ev locW=P-C (y.eval z)-(Polynomial.X-C x)*P.derivative:=by
  change evalLocal x (y.eval z) P (evalZLocal locW z)=_
  rw[evalZLocal_locW,evalLocal_locW]
 have he:ev (Polynomial.X:(Fibre K)[X])=(Polynomial.X-C x)^2:=by
  change evalLocal x (y.eval z) P (evalZLocal locT z)=_
  rw[evalZLocal_locT,evalLocal_locT]
 have hunit:IsCoprime ((Polynomial.X:K[X])-C x) (ev locW):=by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro hd
  have hz:=dvd_iff_isRoot.mp hd
  change (ev locW).eval x=0 at hz
  rw[hw] at hz
  exact miss (by simpa [sub_eq_zero] using hz)
 have hpow:ev (C ((Polynomial.X:Fibre K)^h))=(ev locW)^h:=by
  calc
   _=ev ((C (Polynomial.X:Fibre K))^h):=congrArg ev (map_pow _ _ _)
   _=_:=map_pow ev _ _
 rw[←ev_localized x y z P gc]
 exact miss_dvd ev _ _ _ ((Polynomial.X:Fibre K)^h) L hF b rows
  ((ev_localized x y z P fc).trans onF) he (hpow ▸ hunit.pow_right)
end ProximityPrize.SubmissionBinaryLower.B6402MissWitness
namespace ProximityPrize.SubmissionBinaryLower.B6402WitnessRootLoad
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402PrimarySystem
open B6402MissWitness B6402MissedFibres BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K I:Type*} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]
theorem specialize_degree (w W:ℕ) (G:ContactPoly (Polynomial K)) (hw:wdeg w G≤ W) (z:K):
  wdeg w (evalZContact G z)≤ W:=by
 rw[wdeg_le_iff] at hw ⊢
 intro k j i hn
 apply hw k j i
 intro h
 apply hn
 simp[evalZContact,coeff_map,h]
theorem fitted {w W WF s d:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X])
  (fc:KerDIdx w WF d→K[X]) (gc:KerDIdx w W s→K[X]) (V:LocalPoly (Polynomial K))
  (m:ℕ) (hc:twOrdGE (localized x y gc-localized x y fc*V) m)
  (onF:evalContact (evalZContact (∑ e,cC (fc e)*kerDBasisPoly e.1) z) P=0) (fit:P.eval x=y.eval z):
  (Polynomial.X-C x)^(2*m)∣evalContact (evalZContact (∑ e,cC (gc e)*kerDBasisPoly e.1) z) P:=by
 have h:=pow_two_mul_dvd_evalLocal_of_twOrdGE x (y.eval z) P fit (twOrdGE_evalZLocal hc z)
 change (Polynomial.X-C x)^(2*m)∣evAt x y z P (localized x y gc-localized x y fc*V) at h
 rwa [map_sub,map_mul,ev_localized,ev_localized,onF,zero_mul,sub_zero] at h
end ProximityPrize.SubmissionBinaryLower.B6402WitnessRootLoad
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402MissedFibres P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
local notation (priority := high) "X" => Polynomial.X
theorem zero_of_root_orders (x:I↪K) (Q:K[X]) (n:I→ℕ)
  (root: ∀ i,(X-C (x i))^(n i)∣Q) (load:Q.natDegree<∑ i,n i):Q=0:=by
 have dv:(∏ i:I,(X-C (x i))^(n i))∣Q:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ ne
   apply IsCoprime.pow
   exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun e=> ne (x.injective e))))
  ·exact fun i _=> root i
 by_contra q
 have d:=natDegree_le_of_dvd dv q
 rw[natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at d
 omega
end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
end
end Batch68GroupOfGradedShearLine6407

section Batch68TotalDegreeColumns6407
set_option linter.all false

section
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
section
open Polynomial B6401ContactKerD B6401QuotInterp B6407ScaledShearPullback
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial B6401ContactKerD
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
local notation "PP" R => Polynomial (Polynomial R)
section Ring
variable {R:Type*} [CommRing R]
noncomputable def piece (d:ℕ) (P:PP R):PP R:=
 homogenize d (∑ k∈Finset.range (d+1),monomial k ((P.coeff k).coeff (d-k)))
theorem piece_coeff (d k j:ℕ) (P:PP R):
  ((piece d P).coeff k).coeff j=if k+j=d then (P.coeff k).coeff j else 0:=by
 unfold piece
 rw[homogenize_coeff]
 split_ifs with h
 ·simp only[finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  rw[Finset.sum_eq_single k]
  ·simp[show d-k=j by omega]
  ·intro i _ ne
   simp[ne]
  ·intro hn
   exact False.elim (hn (Finset.mem_range.mpr (by omega)))
 ·rfl
theorem piece_homogeneous (d:ℕ) (P:PP R):Homogeneous d (piece d P):=
 homogeneous_homogenize _ _
theorem piece_of_homogeneous {P:PP R} {d:ℕ} (h:Homogeneous d P):
  piece d P=P:=by
 ext k j
 rw[piece_coeff]
 split_ifs with e
 ·rfl
 ·exact (h k j e).symm
theorem piece_sum (P:PP R) (T:ℕ)
  (bound: ∀ k j,k+j> T→(P.coeff k).coeff j=0):
  (∑ d∈Finset.range (T+1),piece d P)=P:=by
 ext k j
 simp only[finsetSum_coeff,piece_coeff]
 by_cases h:k+j≤ T
 ·rw[Finset.sum_eq_single (k+j)]
  ·simp
  ·intro i _ ne
   simp[Ne.symm ne]
  ·intro hn
   exact False.elim (hn (Finset.mem_range.mpr (by omega)))
 ·rw[bound k j (by omega)]
  apply Finset.sum_eq_zero
  intro d hd
  have le:d≤ T:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  simp[show k+j≠d by omega]
end Ring
section Contact
variable {K:Type*} [CommRing K]
theorem piece_contact (P:ContactPoly K) (d:ℕ):
  contactDeriv (piece d P)=piece d (contactDeriv P):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 rw[piece_coeff]
 cases k with
 | zero=>
  simp only[coeff_contactDeriv,ite_true,add_zero,coeff_dXBi,piece_coeff,zero_add]
  split_ifs<;>simp[*]
 | succ k=>
  simp only[coeff_contactDeriv,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,
   coeff_add,coeff_dXBi,coeff_derivative,piece_coeff]
  have e:k+(j+1)=d↔k+1+j=d:=by omega
  by_cases h:k+1+j=d
  ·have he:=e.mpr h
   rw[if_pos h,if_pos h,if_pos he]
  ·have he: ¬ k+(j+1)=d:=fun hh=> h (e.mp hh)
   rw[if_neg h,if_neg h,if_neg he,derivative_zero,zero_mul,add_zero]
theorem piece_weight (w:ℕ) (P:ContactPoly K) (d:ℕ):
  wdeg w (piece d P)≤ wdeg w P:=by
 apply (wdeg_le_iff _ _ _).mpr
 intro k j i ne
 apply (wdeg_le_iff _ _ _).mp le_rfl k j i
 rw[piece_coeff] at ne
 split_ifs at ne
 ·exact ne
 ·exact (ne (coeff_zero i)).elim
theorem piece_slope (P:ContactPoly K) (d:ℕ):
  (piece d P).natDegree≤ P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro k hk
 ext j
 rw[piece_coeff,coeff_eq_zero_of_natDegree_lt hk,coeff_zero]
 simp
end Contact
end
section
open Polynomial B6401ContactKerD B6401QuotInterp
section
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
local notation "PP" R => Polynomial (Polynomial R)
local notation (priority := high) "X" => Polynomial.X
section Ring
variable {R:Type*} [CommRing R]
theorem piece_homogeneous_eq {P:PP R} {d:ℕ} (h:Homogeneous d P) (e:ℕ):
  piece e P=if e=d then P else 0:=by
 by_cases eq:e=d
 ·subst e
  rw[if_pos rfl,piece_of_homogeneous h]
 ·rw[if_neg eq]
  ext k j
  rw[piece_coeff]
  split_ifs with a
  ·rw[h k j (by omega)]
   simp
  ·simp
theorem piece_map_sum {ι:Type*} (S:Finset ι) (f:ι→ PP R) (d:ℕ):
  piece d (∑ i∈S,f i)=∑ i∈S,piece d (f i):=by
 ext k j
 by_cases h:k+j=d<;>simp[piece_coeff,finsetSum_coeff,h]
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
end Field
end
section
open scoped Classical BigOperators
section
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K] [CharP K 2]
def grade (e:ℕ×ℕ×ℕ×ℕ):ℕ:=e.1+(2*e.2.2.1+e.2.1)
end
section
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
def cut (J d:ℕ):ℕ:=d-J
def tax (w t J d:ℕ):ℕ:=cut J d*(w-1+t)
abbrev Diagonal (w W s J t d:ℕ):=
 KerDIdx w (W-tax w t J d) (s-cut J d)
end
end
end
section
open Polynomial B6401ContactKerD B6401QuotInterp B6407ScaledShearPullback
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
def legal (w W s J t d:ℕ) (e:Diagonal w W s J t d):Prop:=
 grade e.val=d-cut J d∧tax w t J d≤ W∧cut J d≤ s
abbrev ShearSlots (w W s J t:ℕ):=
 Σ d:Fin (W+1),{e:Diagonal w W s J t d.val // legal w W s J t d.val e}
noncomputable instance (w W s J t:ℕ):Fintype (ShearSlots w W s J t):=inferInstance
end
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6402JointMissSystem
open Polynomial B6401ContactKerD B6401QuotInterp
open B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6402ExceptionalSupport B6402ExceptionalInterpolation
set_option maxHeartbeats 1800000
variable {K Reg Bad V:Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
variable {w W s q T:ℕ}
abbrev Targets (Reg Bad:Type*) (s m b J T H:ℕ):=
 (Reg × B6402RegularSystem.Tests m s b J (T+s*H)) ⊕
  (Σ _i:Bad,Σ a:Fin b, ↥(testBox s J T H a.val))
variable (F:ContactPoly (Polynomial K)) (rx:Reg→K) (ry:Reg→K[X])
variable (bx:Bad→K) (byv:Bad→K[X]) (bf:Bad→(Fibre K)[X]) (a L:Bad→Fibre K)
variable (m b J H:ℕ) (d:Bad→ℕ)
end ProximityPrize.SubmissionBinaryLower.B6402JointMissSystem
namespace ProximityPrize.SubmissionBinaryLower.B6402MissedInterpolation
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402CombinedInterpolation B6402ExceptionalSystem B6402ExceptionalSupport
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open scoped BigOperators
set_option maxHeartbeats 2200000
variable {K I R B:Type*} [Field K] [CharP K 2] [Fintype I] [Fintype R] [Fintype B]
variable {w W WF s q T H:ℕ}
end ProximityPrize.SubmissionBinaryLower.B6402MissedInterpolation
namespace ProximityPrize.SubmissionBinaryLower.B6402LocalMoments
open B6401ContactKerD B6401QuotInterp B6402FilteredJets
open scoped BigOperators
set_option maxHeartbeats 1600000
def tri (n:ℕ):=(Finset.range n).biUnion fun a=> (Finset.range (n-a)).image fun b=> (a,b)
private theorem even_sum (n:ℕ):(∑ i∈Finset.range n,2*i)=n*(n-1):=by
 rw[←Finset.mul_sum,mul_comm,Finset.sum_range_id_mul_two]
private theorem cubic (n:ℕ):
  3*(∑ a∈Finset.range n, ∑ b∈Finset.range (n-a),2*b)+n=n^3:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ']
  simp only[Nat.add_sub_add_right,Nat.sub_zero,even_sum (n+1),Nat.add_sub_cancel]
  nlinarith only[ih]
theorem tri_sum (n j:ℕ):
  (∑ p∈tri n,(j+2*p.2))=j*(n*(n+1)/2)+(n^3-n)/3:=by
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,show (tri n).card=n*(n+1)/2 from card_tri n,mul_comm _ j]
 congr 1
 unfold tri
 rw[Finset.sum_biUnion]
 ·trans ∑ a∈Finset.range n, ∑ b∈Finset.range (n-a),2*b
  ·apply Finset.sum_congr rfl;intro a _
   rw[Finset.sum_image (by intro x _ y _ h;exact (Prod.mk.inj h).2)]
  ·have hc:=cubic n;omega
 ·intro a _ b _ h
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left]
  rintro u huv hv
  obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp huv
  obtain ⟨r,_,e⟩:=Finset.mem_image.mp hv
  exact h (Prod.mk.inj e).1.symm
def basic (q n:ℕ):=q*(n*(n+1)/2)+(n^3-n)/3
def high (q n k:ℕ):=n*(k*(q+2)+k*(k-1)/2)+k*(n*(n-1))
theorem high_sum (q n endJ:ℕ):
  (∑ j∈Finset.Ico 2 endJ,∑ b∈Finset.range n,(q+j+2*b))=high q n (endJ-2):=by
 rw[Finset.sum_Ico_eq_sum_range]
 simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,even_sum]
 simp[high,Finset.sum_const,smul_eq_mul,←Finset.mul_sum,Finset.sum_range_id]
 <;> ring_nf
 rw[← Finset.mul_sum,Finset.sum_range_id]
def localMoment (m s:ℕ):=
 ∑ q∈Finset.range (min (s+1) m),
  let n:=m-q
  basic q n+(if q+1≤ s then basic (q+1) n else 0) +
   (if q+2≤ s then high q n (s-q+1-2) else 0)
theorem local_moment (m s:ℕ):(∑ i:LocalBasisIdx m s,localWeight i.1)=localMoment m s:=by
 rw[Finset.sum_coe_sort]
 unfold localBasisFinset localMoment
 rw[Finset.sum_biUnion]
 ·apply Finset.sum_congr rfl
  intro q hq
  have hq_lt:q < min (s+1) m:=Finset.mem_range.mp hq
  let mq:=m-q
  let tri:=(Finset.range mq).biUnion fun a=> (Finset.range (mq-a)).image fun b=> (a,b)
  let S0:=tri.image fun ab=> (q,0,ab.1,ab.2)
  let S1:=if q+1≤s then tri.image fun ab=> (q,1,ab.1,ab.2) else ∅
  let S2:=if q+2≤s then
    (Finset.Ico 2 (s-q+1)).biUnion fun j=> (Finset.range mq).image fun b=> (q,j,0,b)
   else ∅
  have hd01:Disjoint S0 S1:=by
   rw[Finset.disjoint_left];intro x hx0 hx1
   simp only[S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,rfl⟩
   dsimp[S1] at hx1;split_ifs at hx1 with h
   ·simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩;simp at h'
   ·simp at hx1
  have hd012:Disjoint (S0 ∪ S1) S2:=by
   rw[Finset.disjoint_left];intro x hx01 hx2
   dsimp[S2] at hx2;split_ifs at hx2 with h
   ·simp only[Finset.mem_biUnion,Finset.mem_Ico,Finset.mem_image] at hx2
    rcases hx2 with ⟨j,hj,_,_,rfl⟩
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    ·simp only[S0,Finset.mem_image] at hx0;rcases hx0 with ⟨_,_,h'⟩
     have:j=0:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
    ·dsimp[S1] at hx1;split_ifs at hx1 with h1
     ·simp only[Finset.mem_image] at hx1;rcases hx1 with ⟨_,_,h'⟩
      have:j=1:=(Prod.mk.inj (Prod.mk.inj h').2).1.symm;omega
     ·simp at hx1
   ·simp at hx2
  change (∑ x∈S0 ∪ S1 ∪ S2,localWeight x)=_
  rw[Finset.sum_union hd012,Finset.sum_union hd01]
  have small (j:ℕ):(∑ e∈tri.image (fun ab=> (q,j,ab.1,ab.2)),localWeight e)=basic (q+j) mq:=by
   rw[Finset.sum_image]
   ·exact tri_sum mq (q+j)
   ·intro a _ b _ e
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).1
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2
  have hc0:(∑ e∈S0,localWeight e)=basic q mq:=by simpa [S0] using small 0
  have hc1:(∑ e∈S1,localWeight e)=if q+1≤ s then basic (q+1) mq else 0:=by
   dsimp[S1];split_ifs<;>simp[small]
  have hc2:(∑ e∈S2,localWeight e)=if q+2≤ s then high q mq (s-q+1-2) else 0:=by
   dsimp[S2];split_ifs with hk
   ·rw[Finset.sum_biUnion]
    ·trans ∑ j∈Finset.Ico 2 (s-q+1),∑ b∈Finset.range mq,(q+j+2*b)
     ·apply Finset.sum_congr rfl;intro j _
      rw[Finset.sum_image (by intro a _ b _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)]
      rfl
     ·exact high_sum _ _ _
    ·intro j1 _ j2 _ hne
     dsimp only[Function.onFun]
     rw[Finset.disjoint_left];intro x hx1 hx2
     simp only[Finset.mem_image] at hx1 hx2
     rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h'⟩
     exact hne (Prod.mk.inj (Prod.mk.inj h').2).1.symm
   ·simp
  rw[hc0,hc1,hc2]
 ·intro q1 _ q2 _ hne
  dsimp only[Function.onFun]
  rw[Finset.disjoint_left];intro x hx1 hx2
  have hq1:x.1=q1:=by
   rcases Finset.mem_union.mp hx1 with h01 | h2
   ·rcases Finset.mem_union.mp h01 with h0 | h1
    ·simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    ·split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   ·split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  have hq2:x.1=q2:=by
   rcases Finset.mem_union.mp hx2 with h01 | h2
   ·rcases Finset.mem_union.mp h01 with h0 | h1
    ·simp only[Finset.mem_image] at h0;rcases h0 with ⟨_,_,rfl⟩;rfl
    ·split_ifs at h1<;>[skip;simp at h1]
     simp only[Finset.mem_image] at h1;rcases h1 with ⟨_,_,rfl⟩;rfl
   ·split_ifs at h2<;>[skip;simp at h2]
    simp only[Finset.mem_biUnion,Finset.mem_image] at h2;rcases h2 with ⟨_,_,_,_,rfl⟩;rfl
  exact hne (hq1.symm.trans hq2)
end ProximityPrize.SubmissionBinaryLower.B6402LocalMoments
section
namespace ProximityPrize.SubmissionBinaryLower.B6402InterpolationPrice
open B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open B6402ExceptionalSystem B6402JointMissSystem B6402RegularSystem B6402QuotientDimension
open scoped BigOperators
set_option maxHeartbeats 1500000
def regularCost (J s m b:ℕ):=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.B6402InterpolationPrice
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget
open B6401ContactKerD B6401QuotInterp B6402QuotientSpace B6402PrimarySystem B6402Moments
open B6402JointMissSystem B6402LocalMoments B6402InterpolationPrice
open scoped BigOperators
set_option maxHeartbeats 1800000
def gMoment (w W s:ℕ):=yWeightSumClosed w W s+globalSlope w W s
noncomputable section
def fmSumTo (f:ℕ→ℕ) (n:ℕ):ℕ:=
 Nat.rec 0 (fun k acc=> Nat.add acc (f k)) n
theorem fmSum_eq (f:ℕ→ℕ) (n:ℕ): ∑ k∈Finset.range n,f k=fmSumTo f n:=by
 induction n with
 | zero=> rfl
 | succ n ih=> rw[Finset.sum_range_succ,ih];rfl
theorem fm_cond_ite (a b x y:ℕ):
  (if a≤b then x else y)=cond (Nat.ble a b) x y:=by
 by_cases h:a≤b
 ·simp only[h,ite_true,Nat.ble_eq_true_of_le h];rfl
 ·simp only[h,ite_false]
  have:Nat.ble a b=false:=by
   cases e:Nat.ble a b
   ·rfl
   ·exact absurd (Nat.le_of_ble_eq_true e) h
  rw[this];rfl
def fmE1 (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (Nat.sub
   (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) (Nat.mul 2 wY)) 1)) 2))
  0
def fmE (wY W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmE1 wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmE1 wY W k 1) 0)) (Nat.add s 1)
theorem fmE_eq (wY W s:ℕ):varsKerDExact wY W s=fmE wY W s:=by
 unfold varsKerDExact fmE
 rw[fmSum_eq]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[fm_cond_ite,fmE1]
 rfl
theorem fm_cond_ite_and (a b c d x:ℕ):
  (if a≤b∧c≤d then x else 0)=cond (Nat.ble a b) (cond (Nat.ble c d) x 0) 0:=by
 rw[← fm_cond_ite,← fm_cond_ite]
 by_cases h1:a≤b<;>by_cases h2:c≤d<;>simp[h1,h2]
theorem fm_min (a b:ℕ):min a b=cond (Nat.ble a b) a b:=by
 rw[← fm_cond_ite];by_cases h:a≤b<;>simp[h]<;>omega
def fmYB (wY rem r:ℕ):ℕ:=
 Nat.add (Nat.mul r (Nat.sub (Nat.mul (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1) (Nat.add (Nat.div rem 2) 1))
   (Nat.div (Nat.mul (Nat.mul wY (Nat.div rem (Nat.mul 2 wY))) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1)) 2)))
  (Nat.sub (Nat.mul (Nat.mul (Nat.div rem (Nat.mul 2 wY)) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1)) (Nat.add (Nat.div rem 2) 1))
   (Nat.div (Nat.mul (Nat.mul (Nat.mul wY (Nat.div rem (Nat.mul 2 wY))) (Nat.add (Nat.div rem (Nat.mul 2 wY)) 1))
    (Nat.add (Nat.mul 2 (Nat.div rem (Nat.mul 2 wY))) 1)) 3))
def fmY1 (wY W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY)) W)
  (fmYB wY (Nat.sub W (Nat.add (Nat.mul k (Nat.sub wY 1)) (Nat.mul r wY))) r) 0
def fmY (wY W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmY1 wY W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmY1 wY W k 1) 0)) (Nat.add s 1)
theorem fmY_eq (wY W s:ℕ):yWeightSumClosed wY W s=fmY wY W s:=by
 unfold yWeightSumClosed fmY
 rw[fmSum_eq]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[fm_cond_ite,fmY1,fmYB,yWeightSumBlock]
 rfl
def fmS1 (w W k r:ℕ):ℕ:=
 cond (Nat.ble (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w)) W)
  (Nat.mul k (Nat.sub (Nat.mul (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) 2) 1))
   (Nat.div (Nat.mul (Nat.mul w (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)))
    (Nat.add (Nat.div (Nat.sub W (Nat.add (Nat.mul k (Nat.sub w 1)) (Nat.mul r w))) (Nat.mul 2 w)) 1)) 2))) 0
def fmS (w W s:ℕ):ℕ:=
 fmSumTo (fun k=>
  Nat.add (cond (Nat.ble k s) (fmS1 w W k 0) 0)
      (cond (Nat.ble (Nat.add k 1) s) (fmS1 w W k 1) 0)) (Nat.add s 1)
theorem fmS_eq (w W s:ℕ):globalSlope w W s=fmS w W s:=by
 unfold B6402Moments.globalSlope fmS
 rw[fmSum_eq]
 congr 1;funext k
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
 simp only[fm_cond_ite_and,fm_cond_ite,fmS1]
 rfl
def fmG (w W s:ℕ):ℕ:=Nat.add (fmY w W s) (fmS w W s)
theorem fmG_eq (w W s:ℕ):gMoment w W s=fmG w W s:=by
 unfold gMoment fmG
 rw[fmY_eq,fmS_eq];rfl
def fmR (m s:ℕ):ℕ:=
 fmSumTo (fun q=>
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2)
   (cond (Nat.ble (Nat.add q 1) s) (Nat.div (Nat.mul (Nat.sub m q) (Nat.add (Nat.sub m q) 1)) 2) 0))
   (cond (Nat.ble (Nat.add q 2) s) (Nat.mul (Nat.sub (Nat.sub s 1) q) (Nat.sub m q)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
theorem fmR_eq (m s:ℕ):rankKerD m s=fmR m s:=by
 unfold rankKerD fmR
 rw[fm_min,fmSum_eq]
 simp only[fm_cond_ite]
 rfl
def fmBasic (q n:ℕ):ℕ:=
 Nat.add (Nat.mul q (Nat.div (Nat.mul n (Nat.add n 1)) 2)) (Nat.div (Nat.sub (Nat.mul (Nat.mul n n) n) n) 3)
def fmHigh (q n k:ℕ):ℕ:=
 Nat.add (Nat.mul n (Nat.add (Nat.mul k (Nat.add q 2)) (Nat.div (Nat.mul k (Nat.sub k 1)) 2)))
  (Nat.mul k (Nat.mul n (Nat.sub n 1)))
def fmL (m s:ℕ):ℕ:=
 fmSumTo (fun q=>
  Nat.add (Nat.add (fmBasic q (Nat.sub m q))
   (cond (Nat.ble (Nat.add q 1) s) (fmBasic (Nat.add q 1) (Nat.sub m q)) 0))
   (cond (Nat.ble (Nat.add q 2) s) (fmHigh q (Nat.sub m q) (Nat.sub (Nat.add (Nat.sub s q) 1) 2)) 0))
  (cond (Nat.ble (Nat.add s 1) m) (Nat.add s 1) m)
theorem fmL_eq (m s:ℕ):localMoment m s=fmL m s:=by
 unfold localMoment fmL
 rw[fm_min,fmSum_eq]
 simp only[fm_cond_ite,basic,high,fmBasic,fmHigh,pow_succ,pow_zero,one_mul]
 rfl
theorem fm_bridgeRL (m s A B:ℕ) (hA:fmR m s=A) (hB:fmL m s=B):
  rankKerD m s=A∧localMoment m s=B:=by
 rw[fmR_eq,fmL_eq];exact ⟨hA,hB⟩
end
def sourceSize (w W s q T:ℕ):ℤ:=
 (varsKerDExact w W s:ℤ)*(T+1)-(q:ℤ)*gMoment w W s
def localSize (m s q T:ℕ):ℤ:=
 (rankKerD m s:ℤ)*(T+1)-(q:ℤ)*localMoment m s
theorem sourceSize_eq (w W s q T:ℕ) (hw:1< w) (cap:q*(W/(w-1))≤ T+1):
  (Fintype.card (Slots w W s q T):ℤ)=sourceSize w W s q T:=by
 have h:=global_dim w W s q T hw cap
 rw[global_moment _ _ _ (by omega)] at h
 have he:=congrArg (fun n:ℕ=> (n:ℤ)) h
 push_cast at he
 unfold sourceSize gMoment
 push_cast
 linarith only[he]
theorem localSize_eq (m s q T:ℕ) (cap:q*(s+2*m)≤ T+1):
  (Fintype.card (Seeds m s q T):ℤ)=localSize m s q T:=by
 have h:=local_dim m s q T cap
 rw[local_moment] at h
 have he:=congrArg (fun n:ℕ=> (n:ℤ)) h
 push_cast at he
 unfold localSize
 linarith only[he]
end ProximityPrize.SubmissionBinaryLower.B6402DimensionBudget
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6402ProfileCosts
open B6401ContactKerD B6401QuotInterp B6402FilteredJets B6402Moments
open B6402LocalMoments B6402DimensionBudget
open scoped BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.B6402ProfileCosts
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6402OrderProfile
open B6402ProfileCosts
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {I:Type*} [Fintype I]
noncomputable def count (k:I→ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> min (k i) 3=j).card
def primaryOrder (m b k:ℕ):=if k=2 then m else m-b
end ProximityPrize.SubmissionBinaryLower.B6402OrderProfile
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
open Polynomial B6401ContactKerD B6401QuotInterp
open B6402MixedDegree B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem
open B6407HomogeneousShear
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
section Map
variable {A B:Type*} [CommRing A] [CommRing B]
noncomputable def mapCPoly (f:A→+*B):ContactPoly A→+*ContactPoly B:=
 mapRingHom (mapRingHom (mapRingHom f))
theorem mapCPoly_contact (f:A→+*B) (P:ContactPoly A):
  mapCPoly f (contactDeriv P)=contactDeriv (mapCPoly f P):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 apply Polynomial.ext
 intro i
 simp only[mapCPoly,coe_mapRingHom,coeff_map,coeff_contactDeriv,coeff_add,coeff_dXBi,coeff_derivative,
  map_add,map_mul,map_natCast,map_one]
 cases k with
 | zero=> simp
 | succ k=>
  simp[coeff_derivative]
  rw[←coeff_map,Polynomial.map_mul]
  congr 2
  simp
end Map
section Seed
variable {K:Type} [Field K] [CharP K 2]
end Seed
end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option maxHeartbeats 1700000
variable {K:Type} [Field K] [CharP K 2]
variable {w W s:ℕ}
end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
open Polynomial B6401ContactKerD B6401QuotInterp
open B6402PrimarySystem B6402FibreSlice B6407HomogeneousShear B6407ScaledShearPullback
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {L:Type} [Field L] [CharP L 2] {E:Type*} [Fintype E]
end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
open Polynomial B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402FibreSlice
open B6407MixedRegular
open scoped BigOperators Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K L:Type} [Field K] [Field L] [CharP K 2] [CharP L 2]
end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
end
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders
open scoped BigOperators Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
section Finite
variable {K:Type*} [Field K] [CharP K 2]
def OrdinaryOrder (P:BiPoly K) (m:ℕ):Prop:=
 ∀ i j,i+j< m→(P.coeff j).coeff i=0
noncomputable def blow:BiPoly K→+*BiPoly K:=
 compRingHom (C (X:K[X])*X)
theorem blow_coeff (P:BiPoly K) (j:ℕ):((blow P).coeff j)=(X:K[X])^j*P.coeff j:=by
 change (P.comp (C (X:K[X])*X)).coeff j=_
 rw[comp_C_mul_X_coeff,mul_comm]
theorem blow_divisible (P:BiPoly K) (m:ℕ) (order:OrdinaryOrder P m):
  C (X:K[X])^m∣blow P:=by
 rw[←map_pow,C_dvd_iff_dvd_coeff]
 intro j
 rw[blow_coeff]
 by_cases enough:m≤ j
 ·exact dvd_mul_of_dvd_left (pow_dvd_pow _ enough) _
 ·have small:X^(m-j)∣P.coeff j:=X_pow_dvd_iff.mpr
   (fun i hi=> order i j (by omega))
  rw[show m=j+(m-j) by omega,pow_add]
  exact mul_dvd_mul dvd_rfl small
noncomputable def corrected (f h:BiPoly K):BiPoly K:=
 C (X:K[X])*f+X*h
theorem corrected_exact_five (f h:BiPoly K) (a:K) (ne:a≠0)
  (regular:h.map (evalRingHom 0)=monomial 4 a)
  (order:OrdinaryOrder (corrected f h) 5):
  OrdinaryOrder (corrected f h) 5∧¬OrdinaryOrder (corrected f h) 6:=by
 refine ⟨order,?_⟩
 intro fail
 have fibre:(corrected f h).map (evalRingHom 0)=monomial 5 a:=by
  unfold corrected
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,regular]
  simp only[coe_evalRingHom,eval_X,C_0,zero_mul,zero_add]
  rw[mul_comm,monomial_mul_X]
 have c:=congrArg (fun p:K[X]=> p.coeff 5) fibre
 simp only[coeff_map,coe_evalRingHom,coeff_monomial_same] at c
 rw[←coeff_zero_eq_eval_zero,fail 0 5 (by decide)] at c
 exact ne c.symm
private theorem taylor_remainder (P:K[X]) (x:K):
  X^2∣taylor x P-C (P.eval x)+X*(taylor x P).derivative:=by
 rw[X_pow_dvd_iff]
 intro j below
 rcases (show j=0∨j=1 by omega) with rfl|rfl
 ·simp[coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero]
 ·rw[coeff_add,coeff_sub]
  have e:(X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1:=by
   rw[mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
   simp
  rw[e]
  simp[CharTwo.add_self_eq_zero]
theorem shifted_eval (P:K[X]) (p:BiPoly K) (x y:K):
  (shiftBi x y p).eval (taylor x P-C y)=taylor x (p.eval P):=by
 unfold shiftBi
 rw[eval_comp,eval_add,eval_C,eval_X]
 have e:C y+(taylor x P-C y)=taylor x P:=by ring
 rw[e]
 simp only[taylor_apply]
 have eq:=Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=p) P
 simpa only [coe_compRingHom,add_comm] using eq
theorem chart_witness {f h:BiPoly K} (P:K[X]) (x y:K)
  (fit:P.eval x=y) (root:f.eval P=h.eval P*P.derivative)
  (ho:OrdinaryOrder (shiftBi x y h) 3)
  (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5):
  ∃ Q V W:BiPoly K,
   blow (shiftBi x y h)=C (X:K[X])^3*V ∧
   blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:K[X])^5*W ∧
   ∃ U:K[X],Q=C U∧X*U=taylor x P-C y ∧
    (∀ j,(X^j∣V.eval U∧X^j∣W.eval U)↔X^(j+3)∣taylor x (h.eval P)):=by
 have first:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,fit]
 obtain ⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using first)
 obtain ⟨V,v⟩:=blow_divisible _ 3 ho
 obtain ⟨W,k⟩:=blow_divisible _ 5 ko
 have s1:=congrArg (fun p:BiPoly K=> p.eval U) v
 have s2:=congrArg (fun p:BiPoly K=> p.eval U) k
 have e:(C (X:K[X])*X:BiPoly K).eval U=taylor x P-C y:=by
  rw[eval_mul,eval_C,eval_X]
  exact u.symm
 simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at s1
 simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at s2
 have s2':X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^5*W.eval U:=by
  unfold corrected at s2
  simpa only [eval_add,eval_mul,eval_C,eval_X,shifted_eval] using s2
 rw[root,taylor_mul,taylor_derivative] at s2'
 have rem:X^2∣taylor x P-C y+X*(taylor x P).derivative:=by
  rw[←fit]
  exact taylor_remainder P x
 obtain ⟨D,d⟩:=rem
 have wv:W.eval U=V.eval U*D:=by
  have e0:X^5*W.eval U=X^5*(V.eval U*D):=by
   rw[←s2']
   calc
    _=taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative):=by ring
    _=_:=by rw[s1,d];ring
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e0
 refine ⟨C U,V,W,v,k,U,rfl,u.symm,?_⟩
 intro j
 constructor
 ·rintro ⟨hV,_⟩
  rw[s1,show j+3=3+j by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hV
 ·intro z
  have h:X^j∣V.eval U:=by
   rw[s1,show j+3=3+j by omega,pow_add] at z
   exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp z
  exact ⟨h,by rw[wv];exact dvd_mul_of_dvd_left h _⟩
end Finite
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402SeedCoordinates
open B6402QuotientSpace B6402PrimarySystem B6402DimensionBudget
open scoped BigOperators
set_option maxHeartbeats 1500000
theorem mixed_first {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (x:I ↪ K) (y:I→K[X]) (hy: ∀ i,(y i).natDegree≤1)
  (w W m s A T:ℕ) (hw:1< w) (load:W<2*A*m)
  (capG:1*(W/(w-1))≤ T+1) (capL:1*(s+2*m)≤ T+1)
  (budget:(Fintype.card I:ℤ)*localSize m s 1 T<sourceSize w W s 1 T):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0 ∧
   Q.natDegree≤ s∧wdeg w Q≤ W∧wYZ 1 Q≤ T ∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤ w→A≤ S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (evalZContact Q z) P=0:=by
 classical
 let mI (_:I):=m
 let kI (_:I):=0
 let f:KerDIdx w 0 0→K[X]:=0
 let sys:=primary (W:=W) (s:=s) (q:=1) (T:=T) (H:=0) mI kI x y f
 let rows:=I × Seeds m s 1 T
 let mat:Global K w W s 1 T →ₗ[K] (rows→K):=
  LinearMap.pi fun i=> (LinearMap.proj i.2).comp ((LinearMap.proj i.1).comp
   (sys.comp (LinearMap.inl K _ _)))
 have dim:Fintype.card rows<Fintype.card (Slots w W s 1 T):=by
  change Fintype.card (I × Seeds m s 1 T)<_
  rw[Fintype.card_prod]
  rw[←localSize_eq m s 1 T capL,←sourceSize_eq w W s 1 T hw capG] at budget
  exact_mod_cast budget
 obtain ⟨u,hu,hrows⟩:=exists_ne_zero_ker_linearMap mat dim
 have zero:sys (u,0)=0:=by funext i r;exact congrFun hrows (i,r)
 have hf:mixed 1 (∑ e,cC (f e)*kerDBasisPoly e.1)≤0:=by
  rw[mixed_le_iff];simp[f,cC]
 let G:=source 1 T u
 obtain ⟨dg,gs,gw,gh⟩:=source_bounds (by omega:0< w) u
 have ne:G≠0:=by
  intro hz;apply hu
  rw[←read_source (by omega:0< w) u]
  change B6402QuotientSpace.read w W s 1 T G=0
  rw[hz];funext j;simp[B6402QuotientSpace.read,coord]
 have ord (i:I):twOrdGE (localized (x i) (y i) (decode (width 1 T) u)) m:=by
  have h:=kernel_contact mI kI x y f (by omega:0< w) (Nat.zero_le s) (Nat.zero_le T) hy hf (u,0) zero i
  have hf0:localized (x i) (y i) f=0:=by simp[localized,f,locC]
  rw[hf0,zero_mul,sub_zero (G:=LocalPoly (Polynomial K))] at h
  exact h
 have seed:wYZ 1 G≤ T:=by
  rw[wYZ_le_iff]
  intro k j i hn
  have h:=(mixed_le_iff _ _ G).mp gh k j i hn
  omega
 refine ⟨G,ne,dg,gs,gw,seed,?_⟩
 intro z P S hP hS fit
 exact evalContact_eq_zero_of_global_coords x y (by omega) load (decode (width 1 T) u) ord z P hP S hS fit
end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open B6401QuotInterp
section
open scoped Classical
set_option maxHeartbeats 1500000
def flatCharge (w t J:ℕ) (e:ℕ×ℕ×ℕ×ℕ):ℕ:=
 e.1*(w-1)+e.2.1*w+2*e.2.2.1*w+2*e.2.2.2+t*cut J (grade e)
abbrev FlatSlots (w W s J t:ℕ):=
 {e:KerDIdx w W s // 2*e.val.2.2.1+e.val.2.1≤ J∧flatCharge w t J e.val≤ W}
private theorem flatten_charge (w t J d k r i x:ℕ)
  (gd:k+(2*i+r)=d-cut J d):
  flatCharge w t J (k+cut J d,r,i,x) =
   k*(w-1)+r*w+2*i*w+2*x+tax w t J d:=by
 have dt:k+cut J d+(2*i+r)=d:=by unfold cut at *;omega
 simp only[flatCharge,grade,dt,tax]
 ring
private theorem sigma_raw_ext {w W s J t:ℕ} {x y:ShearSlots w W s J t}
  (d:x.1.val=y.1.val) (e:x.2.val.val=y.2.val.val):x=y:=by
 obtain ⟨u,x⟩:=x
 obtain ⟨v,y⟩:=y
 have eq:u=v:=Fin.ext d
 subst v
 exact congrArg (Sigma.mk u) (Subtype.ext (Subtype.ext e))
noncomputable def flatSlotsEquiv (w W s J t:ℕ) (hw:1< w):
  ShearSlots w W s J t ≃ FlatSlots w W s J t where
 toFun z:=by
  obtain ⟨d,e⟩:=z
  obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,h⟩:=e
  obtain ⟨gd,tw,ss⟩:=h
  change k+(2*i+r)=d.val-cut J d.val at gd
  have ord:2*i+r≤ J:=by unfold cut at *;omega
  obtain ⟨rr,ks,kw⟩:=(mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mp mem
  have affine:=flatten_charge w t J d.val k r i x gd
  have weight:flatCharge w t J (k+cut J d.val,r,i,x)≤ W:=by omega
  refine ⟨⟨(k+cut J d.val,r,i,x),?_⟩,ord,weight⟩
  apply (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mpr
  refine ⟨rr,by omega,?_⟩
  simpa only [flatCharge] using (show (k+cut J d.val)*(w-1)+r*w+2*i*w+2*x≤ W by
   have expanded:=weight
   unfold flatCharge at expanded
   dsimp only at expanded
   omega)
 invFun z:=by
  obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩:=z
  change flatCharge w t J (k,r,i,x)≤ W at weight
  let d:=k+(2*i+r)
  let ell:=cut J d
  change 2*i+r≤ J at ord
  have ek:ell≤ k:=by unfold ell cut d;omega
  have dd:k-ell+(2*i+r)=d-cut J d:=by
   change _=d-ell
   omega
  obtain ⟨rr,ks,kw⟩:=(mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mp mem
  have dw:d≤ W:=by
   have hk:=Nat.mul_le_mul_left k (show 1≤ w-1 by omega)
   have hr:=Nat.mul_le_mul_left r (show 1≤ w by omega)
   have hi:=Nat.mul_le_mul_left (2*i) (show 1≤ w by omega)
   simp only[Nat.mul_one] at *
   change k+(2*i+r)≤ W
   omega
  have affine:=flatten_charge w t J d (k-ell) r i x dd
  have ex:k-ell+cut J d=k:=Nat.sub_add_cancel ek
  rw[ex] at affine
  have tw:tax w t J d≤ W:=by omega
  have ss:cut J d≤ s:=ek.trans (by omega)
  have mm:(k-ell,r,i,x)∈kerDIdxFinset w (W-tax w t J d) (s-cut J d):=by
   apply (mem_kerDIdxFinset_iff _ _ _ (by omega) _ _ _ _).mpr
   refine ⟨rr,?_,?_⟩
   ·change k-ell+r≤ s-ell
    omega
   ·omega
  exact ⟨⟨d,by omega⟩,⟨⟨(k-ell,r,i,x),mm⟩,dd,tw,ss⟩⟩
 left_inv z:=by
  obtain ⟨⟨d,hd⟩,⟨⟨⟨k,r,i,x⟩,mem⟩,gd,tw,ss⟩⟩:=z
  have e:k+cut J d+(2*i+r)=d:=by
   change k+(2*i+r)=d-cut J d at gd
   unfold cut at *
   omega
  apply sigma_raw_ext
  ·exact e
  ·change (k+cut J d-cut J (k+cut J d+(2*i+r)),r,i,x)=(k,r,i,x)
   rw[e,Nat.add_sub_cancel]
 right_inv z:=by
  obtain ⟨⟨⟨k,r,i,x⟩,mem⟩,ord,weight⟩:=z
  apply Subtype.ext
  apply Subtype.ext
  change (k-cut J (k+(2*i+r))+cut J (k+(2*i+r)),r,i,x)=(k,r,i,x)
  have ek:cut J (k+(2*i+r))≤ k:=by
   change 2*i+r≤ J at ord
   unfold cut
   omega
  rw[Nat.sub_add_cancel ek]
end
section
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
def flatWidth (w W s J t k r i:ℕ):ℕ:=
 if k+r≤ s∧2*i+r≤ J∧flatCharge w t J (k,r,i,0)≤ W then
  (W-flatCharge w t J (k,r,i,0))/2+1
 else 0
theorem flatWidth_iff (w W s J t k r i x:ℕ):
  x< flatWidth w W s J t k r i ↔
   k+r≤ s∧2*i+r≤ J∧flatCharge w t J (k,r,i,x)≤ W:=by
 have e:flatCharge w t J (k,r,i,x)=flatCharge w t J (k,r,i,0)+2*x:=by
  simp[flatCharge,grade]
  omega
 rw[e]
 unfold flatWidth
 split_ifs with h
 ·obtain ⟨hs,hj,hw⟩:=h
  simp only[hs,hj,true_and]
  omega
 ·constructor
  ·intro hx
   omega
  ·rintro ⟨hs,hj,hw⟩
   exact (h ⟨hs,hj,by omega⟩).elim
abbrev NestedSlots (w W s J t:ℕ):=
 Σ k:Fin (s+1),Σ r:Fin 2,Σ i:Fin (J/2+1),
  Fin (flatWidth w W s J t k.val r.val i.val)
noncomputable def flatToNested (w W s J t:ℕ) (hw:1< w):
  FlatSlots w W s J t ≃ NestedSlots w W s J t where
 toFun e:=by
  obtain ⟨⟨⟨k,r,i,x⟩,p⟩,hj,hwt⟩:=e
  change 2*i+r≤ J at hj
  obtain ⟨rr,kr,_⟩:=(mem_kerDIdxFinset_iff w W s (by omega) k r i x).mp p
  exact ⟨⟨k,by omega⟩,⟨r,rr⟩,⟨i,by omega⟩,
   ⟨x,(flatWidth_iff w W s J t k r i x).mpr ⟨kr,hj,hwt⟩⟩⟩
 invFun e:=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩:=e
  have h:x< flatWidth w W s J t k r i:=hx
  obtain ⟨kr,hj,hw'⟩:=(flatWidth_iff w W s J t k r i x).mp h
  have base:k*(w-1)+r*w+2*i*w+2*x≤ W:=by
   unfold flatCharge at hw'
   dsimp only at hw'
   omega
  exact ⟨⟨(k,r,i,x),(mem_kerDIdxFinset_iff w W s (by omega) k r i x).mpr ⟨hr,kr,base⟩⟩,hj,hw'⟩
 left_inv:=by
  rintro ⟨⟨⟨k,r,i,x⟩,he⟩,hj,hwt⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl
 right_inv:=by
  rintro ⟨⟨k,hk⟩,⟨r,hr⟩,⟨i,hi⟩,⟨x,hx⟩⟩
  rfl
end
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
open scoped Classical BigOperators
section
set_option maxHeartbeats 1300000
end
section
set_option maxHeartbeats 1800000
end
end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
section
open Polynomial B6401ContactKerD B6401QuotInterp
open B6407HomogeneousShear B6407RectangularOrdinate
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
variable {A:Type*} [CommRing A]
def TotalCap (P:ContactPoly A) (d:ℕ):Prop:=
 ∀ k j,d< k+j→(P.coeff k).coeff j=0
theorem totalCap_le_mono {P:ContactPoly A} {d e:ℕ} (h:TotalCap P d) (de:d≤ e):
  TotalCap P e:=fun k j gt=> h k j (de.trans_lt gt)
private theorem caps_exist (P:ContactPoly A): ∃ d,TotalCap P d:=by
 refine ⟨P.natDegree+ydeg P,?_⟩
 intro k j large
 by_contra ne
 have kdeg:k≤ P.natDegree:=by
  apply le_natDegree_of_ne_zero
  intro z
  exact ne (by simp[z])
 have jdeg:=(le_natDegree_of_ne_zero ne).trans ((ydeg_le_iff _ _).mp le_rfl k)
 omega
noncomputable def totalDegree (P:ContactPoly A):ℕ:=Nat.find (caps_exist P)
theorem totalDegree_le {P:ContactPoly A} {d:ℕ}:
  totalDegree P≤ d↔TotalCap P d:=by
 constructor
 ·intro h
  exact totalCap_le_mono (Nat.find_spec (caps_exist P)) h
 ·exact Nat.find_min' (caps_exist P)
theorem highest_piece_ne (P:ContactPoly A) (ne:P≠0):piece (totalDegree P) P≠0:=by
 intro z
 let d:=totalDegree P
 have old:TotalCap P d:=(totalDegree_le).mp le_rfl
 by_cases h:d=0
 ·have e:=piece_sum P d old
  rw[h,show (0:ℕ)+1=1 by decide,Finset.sum_range_one] at e
  have zz:piece d P=0:=z
  rw[←h,zz] at e
  exact ne e.symm
 ·have new:TotalCap P (d-1):=by
   intro k j gt
   by_cases large:d< k+j
   ·exact old _ _ large
   have eq:k+j=d:=by omega
   have zz:piece d P=0:=z
   have ec:=congrArg (fun Q:ContactPoly A=> (Q.coeff k).coeff j) zz
   rw[piece_coeff,if_pos eq,coeff_zero,coeff_zero] at ec
   exact ec
  have min:d≤ d-1:=totalDegree_le.mpr new
  omega
theorem highest_piece_mul (P Q:ContactPoly A) (d e:ℕ)
  (pc:TotalCap P d) (qc:TotalCap Q e):
  piece (d+e) (P*Q)=piece d P*piece e Q:=by
 classical
 have Psum:=piece_sum P d pc
 have Qsum:=piece_sum Q e qc
 conv_lhs=> rw[←Psum,←Qsum]
 rw[Finset.sum_mul]
 simp_rw[Finset.mul_sum,piece_map_sum]
 rw[Finset.sum_eq_single d]
 ·rw[Finset.sum_eq_single e]
  ·exact piece_of_homogeneous (homogeneous_mul (piece_homogeneous d P) (piece_homogeneous e Q))
  ·intro j hj jne
   have neq:d+e≠d+j:=by omega
   rw[piece_homogeneous_eq (homogeneous_mul (piece_homogeneous d P) (piece_homogeneous j Q)),if_neg neq]
  ·simp
 ·intro i hi ine
  apply Finset.sum_eq_zero
  intro j hj
  have il:=Finset.mem_range.mp hi
  have jl:=Finset.mem_range.mp hj
  have neq:d+e≠i+j:=by omega
  rw[piece_homogeneous_eq (homogeneous_mul (piece_homogeneous i P) (piece_homogeneous j Q)),if_neg neq]
 ·simp
theorem product_lower [IsDomain A] (P Q:ContactPoly A) (p:P≠0) (q:Q≠0):
  totalDegree P+totalDegree Q≤ totalDegree (P*Q):=by
 by_contra! large
 have zero:piece (totalDegree P+totalDegree Q) (P*Q)=0:=by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  rw[piece_coeff]
  split_ifs with h
  ·rw[(totalDegree_le.mp le_rfl) k j (large.trans_le (le_of_eq h.symm)),coeff_zero,coeff_zero]
  ·rw[coeff_zero,coeff_zero]
 rw[highest_piece_mul P Q _ _ (totalDegree_le.mp le_rfl) (totalDegree_le.mp le_rfl)] at zero
 exact (mul_ne_zero (highest_piece_ne P p) (highest_piece_ne Q q)) zero
theorem totalCap_coeff {P:ContactPoly A} {d:ℕ} (h:TotalCap P d) (k:ℕ)
  (nz:P.coeff k≠0):(P.coeff k).natDegree+k≤ d:=by
 by_contra! gt
 have v:(P.coeff k).coeff (P.coeff k).natDegree≠0:=
  leadingCoeff_ne_zero.mpr nz
 exact v (h _ _ (by omega))
theorem slope_one_quartic (P:ContactPoly A)
  (lin:P.natDegree=1) (f0:(P.coeff 0).natDegree≤5) (f1:(P.coeff 1).natDegree=4):
  totalDegree P=5:=by
 apply Nat.le_antisymm
 ·apply totalDegree_le.mpr
  intro k j h
  rcases k with _|(_|k)
  ·exact coeff_eq_zero_of_natDegree_lt (f0.trans_lt (by omega))
  ·exact coeff_eq_zero_of_natDegree_lt (f1.le.trans_lt (by omega))
  ·rw[coeff_eq_zero_of_natDegree_lt (by omega:P.natDegree< k+2),coeff_zero]
 ·by_contra! small
  have ne:(P.coeff 1).coeff 4≠0:=by
   rw[←f1,coeff_natDegree]
   apply leadingCoeff_ne_zero.mpr
   intro e
   rw[e,natDegree_zero] at f1
   exact (by decide:(0:ℕ)≠4) f1
  exact ne ((totalDegree_le.mp le_rfl) 1 4 (by omega))
end
section
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402Cofactor
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
abbrev TotalSlots (w W s q T d:ℕ):=
 {i:Slots w W s q T // grade i.1.val≤ d}
variable {K:Type*} [Field K]
noncomputable def extend (w W s q T d:ℕ):
  (TotalSlots w W s q T d→ K)→ₗ[K](Slots w W s q T→ K) where
 toFun u i:=if h:grade i.1.val≤ d then u ⟨i,h⟩ else 0
 map_add' u v:=by
  funext i
  let pos:=grade i.1.val≤ d
  change (if h:pos then (u+v) ⟨i,h⟩ else 0) =
   (if h:pos then u ⟨i,h⟩ else 0)+(if h:pos then v ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
 map_smul' a u:=by
  funext i
  let pos:=grade i.1.val≤ d
  change (if h:pos then (a • u) ⟨i,h⟩ else 0) =
   a • (if h:pos then u ⟨i,h⟩ else 0)
  by_cases h:pos<;>simp[h]
noncomputable def restrict (w W s q T d:ℕ):
  (Slots w W s q T→ K)→ₗ[K](TotalSlots w W s q T d→ K) where
 toFun u i:=u i.val
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
theorem restrict_extend (w W s q T d:ℕ) (u:TotalSlots w W s q T d→ K):
  restrict w W s q T d (extend w W s q T d u)=u:=by
 funext ⟨i,hi⟩
 change (if h:grade i.1.val≤ d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
 rw[dif_pos hi]
private theorem decode_zero {w W s q T d:ℕ} (u:TotalSlots w W s q T d→ K)
  (e:KerDIdx w W s) (h: ¬grade e.val≤ d):
  decode (width q T) (extend w W s q T d u) e=0:=by
 unfold decode
 have ex:(fun t:Fin (width q T e)=> extend w W s q T d u ⟨e,t⟩)=0:=by
  funext i
  change (if hi:grade e.val≤ d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
  rw[dif_neg h]
 rw[ex,map_zero]
 rfl
private theorem basis_total {R:Type*} [CommRing R] (e:ℕ×ℕ×ℕ×ℕ) (hr:e.2.1<2):
  TotalCap (kerDBasisPoly (A:=R) e) (grade e):=by
 rcases e with ⟨k,r,b,a⟩
 change r<2 at hr
 intro l j hj
 apply Polynomial.ext
 intro i
 rw[coeff_kerDBasisPoly k r b a hr,coeff_zero]
 change 2*b+r+k< l+j at hj
 by_cases r0:r=0
 ·rw[if_pos r0]
  have e: ¬ (l=k∧j=2*b∧i=2*a):=by
   rintro ⟨lh,jh,_⟩
   omega
  rw[if_neg e]
 ·rw[if_neg r0]
  have r1:r=1:=by omega
  have e: ¬ ((l=k∧j=2*b+1∧i=2*a) ∨
    (l=k+1∧j=2*b∧i=2*a+1)):=by
   rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩)<;>omega
  rw[if_neg e]
theorem total_source {w W s q T d:ℕ} (hw:0< w) (u:TotalSlots w W s q T d→ K):
  totalDegree (source q T (extend w W s q T d u))≤ d:=by
 apply totalDegree_le.mpr
 intro k j large
 unfold source
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro e _
 by_cases h:grade e.val≤ d
 ·simp only[cC,coeff_C_mul]
  have r:=((mem_kerDIdxFinset_iff _ _ _ hw _ _ _ _).mp e.property).1
  rw[basis_total e.val r k j (h.trans_lt large),mul_zero]
 ·rw[decode_zero u e h]
  simp[cC]
theorem span_total [CharP K 2] {w W s q T d:ℕ} (hw:0< w)
  (P:ContactPoly (Polynomial K)) (inv:contactDeriv P=0) (sp:P.natDegree≤ s)
  (wg:wdeg w P≤ W) (seed:mixed q P≤ T) (yc:totalDegree P≤ d):
  ∃ u:TotalSlots w W s q T d→ K,source q T (extend w W s q T d u)=P:=by
 obtain ⟨v,hv⟩:=source_spans hw P inv sp wg seed
 let u:=restrict w W s q T d v
 have e:extend w W s q T d u=v:=by
  funext i
  change (if hi:grade i.1.val≤ d then v i else 0)=v i
  split_ifs with hi
  ·rfl
  ·have rd:=read_source hw v
   rw[hv] at rd
   rw[←congrFun rd i]
   unfold B6402QuotientSpace.read coord
   have top:d < i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1):=by
    unfold grade at hi
    omega
   have e:=(totalDegree_le.mp yc) i.1.val.1 _ top
   rw[e]
   simp
 exact ⟨u,by rw[e];exact hv⟩
noncomputable def totalMultiples (F:ContactPoly (Polynomial K)) (w W s q T d:ℕ):
  (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F)→ K)→ₗ[K]
   (TotalSlots w W s q T d→ K):=
 (restrict w W s q T d).comp ((multiples F w W s q T).comp
  (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F)))
theorem proper_total [CharP K 2] (F:ContactPoly (Polynomial K)) (w W s q T d:ℕ)
  (hw:0< w) (hirr:Irreducible F) (hR:0< F.natDegree) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (u:TotalSlots w W s q T d→ K)
  (outside:u∉LinearMap.range (totalMultiples F w W s q T d)):
  resultant F (source q T (extend w W s q T d u)) F.natDegree s≠0:=by
 let v:=extend w W s q T d u
 let G:=source q T v
 obtain ⟨gD,gs,gW,gT⟩:=source_bounds hw v
 have rd:B6402QuotientSpace.read w W s q T G=v:=read_source hw v
 have Gne:G≠0:=by
  intro h
  have vz:v=0:=by rw[←rd,h];funext i;simp[B6402QuotientSpace.read,coord]
  have uz:u=0:=by
   rw[←restrict_extend w W s q T d u]
   change restrict w W s q T d v=0
   rw[vz,map_zero]
  exact outside (uz ▸ Submodule.zero_mem _)
 apply resultant_ne_zero_of_not_dvd F G F.natDegree s hirrK rfl hR gs Gne
 rintro ⟨c,h⟩
 obtain ⟨P,e,pD,ps,pW,pT⟩:=bounded_cofactor hirr hR Gne inv gD q T w W s gs gW gT ⟨c,h⟩
 have nc:P≠0:=right_ne_zero_of_mul (e ▸ Gne)
 have yd:totalDegree P≤ d-totalDegree F:=by
  have hc:totalDegree G≤ d:=total_source hw u
  rw[e] at hc
  have add:=product_lower F P hirr.ne_zero nc
  omega
 obtain ⟨a,ea⟩:=span_total hw P pD ps pW pT yd
 apply outside
 refine ⟨a,?_⟩
 change restrict w W s q T d
  (B6402QuotientSpace.read w W s q T (F*source q (T-mixed q F) (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F) a)))=u
 rw[ea,←e,rd]
 exact restrict_extend w W s q T d u
end
end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree
end
end Batch68TotalDegreeColumns6407
