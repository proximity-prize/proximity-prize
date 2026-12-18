import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
set_option Elab.async false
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
 | add p q hp hq=> simp only [map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only [map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw [Polynomial.Bivariate.swap_monomial_monomial]
   simp only [coeff_monomial,Finsupp.single_apply]
   by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]
theorem ydeg_le_iff {A:Type*} [CommRing A] (P:ContactPoly A) (d:ℕ):
  ydeg P≤ d ↔ ∀ k,(P.coeff k).natDegree≤ d:=by
 constructor
 ·intro h k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [←swap_coeff P j k]
  rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
 ·intro h
  unfold ydeg
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro k
  rw [swap_coeff,coeff_eq_zero_of_natDegree_lt ((h k).trans_lt hj),coeff_zero]
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinate
end
section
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
 simp only [finsetSum_coeff]
 exact Finset.sum_eq_zero fun i hi=> h i hi k j ne
theorem homogeneous_monomial (a:R) (k j:ℕ):
  Homogeneous (k+j) (monomial k (monomial j a)):=by
 intro l i ne
 by_cases h:k=l
 ·subst l
  have e:j≠i:=by omega
  simp [coeff_monomial,Finsupp.single_apply,e]
 ·simp [coeff_monomial,Finsupp.single_apply,h]
theorem homogeneous_pow {p:PP R} {d:ℕ} (h:Homogeneous d p) (n:ℕ):
  Homogeneous (n*d) (p^n):=by
 induction n with
 | zero=>
  rw [pow_zero,zero_mul]
  simpa only [monomial_zero_left,C_1,Nat.zero_add] using homogeneous_monomial (1:R) 0 0
 | succ n ih=>
  rw [pow_succ,Nat.succ_mul]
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
  have e₁:monomial 1 (monomial 0 (1:R))=(X:PP R):=by simp [monomial_one_one_eq_X]
  have e₂:monomial 0 (monomial 1 r:R[X])=C (C r*X):=by
   simp [←C_mul_X_pow_eq_monomial]
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [coeff_add,coeff_add,h₁ (by omega),h₂,add_zero]
 rw [←pform]
 unfold homogenize
 rw [map_sum]
 apply homogeneous_sum
 intro k hk
 have kh:k≤ d:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 have ee:shift r (monomial k (monomial (d-k) ((dehom p).coeff k)))=
   C (monomial (d-k) ((dehom p).coeff k))*((X:PP R)+C (C r*X))^k:=by
  simp [shift,←C_mul_X_pow_eq_monomial]
 rw [ee]
 have h₀:Homogeneous (d-k) (C (monomial (d-k) ((dehom p).coeff k)):PP R):=by
  simpa only [zero_add,monomial_zero_left] using homogeneous_monomial ((dehom p).coeff k) 0 (d-k)
 have h₁:Homogeneous k (((X:PP R)+C (C r*X))^k):=by
  simpa only [Nat.mul_one] using homogeneous_pow lx k
 simpa only [Nat.sub_add_cancel kh] using homogeneous_mul h₀ h₁
theorem dehom_shift (r:R) (p:PP R):dehom (shift r p)=taylor r (dehom p):=by
 change ((p.comp (X+C (C r*X))).map (evalRingHom 1))=
  (p.map (evalRingHom 1)).comp (X+C r)
 rw [map_comp]
 simp
end Ring
section Field
variable {K:Type*} [Field K] [CharP K 2]
theorem homogeneous_univariate_cap {R:Type*} [CommRing R] {p:PP R} {d J:ℕ}
  (h:Homogeneous d p):
  (∀ k,(p.coeff k).natDegree≤ J)↔(X:R[X])^(d-J)∣dehom p:=by
 rw [X_pow_dvd_iff]
 constructor
 ·intro bound k hk
  rw [eval_coeff_of_homogeneous h,if_pos (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  have le:=bound k
  omega
 ·intro bound k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e:k+j=d
  ·have z:=bound k (by omega)
   rw [eval_coeff_of_homogeneous h,if_pos (by omega),show d-k=j by omega] at z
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
 simp only [baseChange,coe_mapRingHom,coeff_map,h k j ne,map_zero]
theorem dehom_baseChange (p:PP R):
  dehom (baseChange (F:=F) p)=(dehom p).map (algebraMap R F):=by
 ext k
 simp [dehom,baseChange,coeff_map,eval_map,eval_map_apply]
/-- Translation of the homogeneous dehomogenization isolates the primitive linear
factor. The power divisibility descends integrally through Gauss's lemma. -/
theorem primitive_line_power {a b:R} (an:a≠0) (hab:(line a b).IsPrimitive)
  (P:R[X]) (ell:ℕ):
  line a b^ell ∣ P ↔
   (X:F[X])^ell ∣ taylor (loc b/loc a) (P.map loc):=by
 letI:NormalizedGCDMonoid R:=Classical.choice inferInstance
 have ae:(loc a:F)≠0:=fun h=> an ((IsFractionRing.injective R F)
  (h.trans (map_zero _).symm))
 have prim:(line a b^ell).IsPrimitive:=by
  induction ell with
  | zero=> simpa only [pow_zero] using (isPrimitive_one:(1:R[X]).IsPrimitive)
  | succ n ih=> rw [pow_succ];exact ih.mul hab
 rw [prim.dvd_iff_fraction_map_dvd_fraction_map F,Polynomial.map_pow]
 let e:F[X] ≃ₐ[F] F[X]:=taylorEquiv (loc b/loc a)
 have moved:e ((line a b).map loc)=C (loc a)*X:=by
  change taylor (loc b/loc a) ((line a b).map loc)=_
  simp only [line,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
   LinearMap.map_add,taylor_mul,taylor_C,taylor_X]
  rw [mul_add,←C_mul,mul_div_cancel₀ (loc b) ae,add_assoc,←map_add,CharTwo.add_self_eq_zero,
   map_zero,add_zero]
 change _↔X^ell ∣ e (P.map loc)
 have ee:=map_dvd_iff (a:=((line a b).map loc)^ell) (b:=P.map loc) e
 rw [←ee,map_pow]
 change e ((line a b).map loc)^ell ∣ _↔_
 rw [moved,mul_pow]
 rw [mul_comm]
 exact ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ae)).pow ell).mul_right_dvd
noncomputable def nativeLinear (a b:R):PP R:=
 C (C a)*X+C (C b*X)
theorem nativeLinear_homogeneous (a b:R):Homogeneous 1 (nativeLinear a b):=by
 have e:nativeLinear a b=monomial 1 (monomial 0 a)+monomial 0 (monomial 1 b):=by
  simp [nativeLinear,←C_mul_X_pow_eq_monomial,monomial_zero_left]
 rw [e]
 intro k j h
 rw [coeff_add,coeff_add,homogeneous_monomial a 1 0 k j (by omega),
  homogeneous_monomial b 0 1 k j (by omega),add_zero]
theorem dehom_nativeLinear (a b:R):dehom (nativeLinear a b)=line a b:=by
 simp [nativeLinear,dehom,line]
theorem line_slope {a b:R} (an:a≠0):(line a b).natDegree=1:=by
 apply Nat.le_antisymm
 ·exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp [line]))
 ·apply le_natDegree_of_ne_zero
  simpa [line,coeff_mul_X]
/-- Every homogeneous polynomial meeting the sheared ordinate cap has a bounded
degree native cofactor after removing precisely the required power of the line. -/
theorem primitive_homogeneous_factor {a b:R} (an:a≠0) (ab:(line a b).IsPrimitive)
  {P:PP R} (d J:ℕ) (H:Homogeneous d P)
  (cap: ∀ k,((shift (algebraMap R F b/algebraMap R F a)
   (baseChange (F:=F) P)).coeff k).natDegree≤ J):
  ∃ Q:PP R,Homogeneous (d-(d-J)) Q ∧
   P=nativeLinear a b^(d-J)*Q:=by
 let ell:=d-J
 let r:=algebraMap R F b/algebraMap R F a
 have dv:=(homogeneous_univariate_cap (homogeneous_shift (homogeneous_baseChange (F:=F) H) r)).mp cap
 rw [dehom_shift,dehom_baseChange] at dv
 obtain ⟨q,e⟩:=(primitive_line_power (F:=F) an ab (dehom P) ell).mpr dv
 have qd:q.natDegree≤ d-ell:=by
  by_cases qn:q=0
  ·rw [qn,natDegree_zero]
   exact Nat.zero_le _
  have ne:line a b≠0:=by
   intro z
   have h:=line_slope (b:=b) an
   rw [z,natDegree_zero] at h
   contradiction
  have bnd:=dehom_degree H
  rw [e,natDegree_mul (pow_ne_zero _ ne) qn,natDegree_pow,line_slope an,mul_one] at bnd
  omega
 let Q:=homogenize (d-ell) q
 have hQ:Homogeneous (d-ell) Q:=homogeneous_homogenize _ _
 refine ⟨Q,hQ,?_⟩
 apply dehom_inj_on H
 ·have hN:=homogeneous_mul (homogeneous_pow (nativeLinear_homogeneous a b) ell) hQ
  simpa only [Nat.mul_one,Nat.add_sub_of_le (show ell≤ d from Nat.sub_le d J)] using hN
 ·rw [map_mul,map_pow,dehom_nativeLinear]
  change dehom P=line a b^ell*dehom (homogenize (d-ell) q)
  rw [dehom_homogenize _ _ qd,e]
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
 rw [coeff_derivative,coeff_derivative,coeff_zero]
 rcases Nat.mod_two_eq_zero_or_one n with even | odd
 ·have h:((n+1+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only [Nat.cast_add,Nat.cast_one] at h
  simp [h]
 ·have h:((n+1:ℕ):A)=0:=(CharP.cast_eq_zero_iff A 2 _).mpr (by omega)
  simp only [Nat.cast_add,Nat.cast_one] at h
  simp [h]
/-- Remove the spatial gcd of a coefficient and its derivative. The
argument uses gcd arithmetic and remains valid over the seed ring. -/
theorem exists_primitive_denominator [IsGCDMonoid A[X]] (a:A[X]) (an:a≠0):
  ∃ g d:A[X],g≠0∧d≠0∧g.derivative=0∧a=g*d ∧
   a.derivative=g*d.derivative∧(line d d.derivative).IsPrimitive:=by
 letI:NormalizedGCDMonoid A[X]:=Classical.choice inferInstance
 let g:=gcd a a.derivative
 obtain ⟨d,e,ad,ae,ude⟩:=extract_gcd a a.derivative
 change a=g*d at ad
 change a.derivative=g*e at ae
 have gn:g≠0:=fun z=> an (by rw [ad,z,zero_mul])
 have dn:d≠0:=fun z=> an (by rw [ad,z,mul_zero])
 have gd:g∣g.derivative*d:=by
  have h:=congrArg derivative ad
  rw [derivative_mul,ae] at h
  have hh:g.derivative*d=g*e-g*d.derivative:=eq_sub_of_add_eq h.symm
  rw [hh]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
 have ge:g∣g.derivative*e:=by
  have h:=congrArg derivative ae
  rw [second_derivative_zero,derivative_mul] at h
  have hh:g.derivative*e=0-g*e.derivative:=eq_sub_of_add_eq h.symm
  rw [hh]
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
  rw [derivative_mul,zg,zero_mul,zero_add,ae] at h
  exact mul_left_cancel₀ gn h.symm
 refine ⟨g,d,gn,dn,zg,ad,by rwa [de],?_⟩
 rw [de,isPrimitive_iff_isUnit_of_C_dvd]
 intro q hq
 obtain ⟨f,hf⟩:=hq
 have all (n:ℕ):q∣(line d e).coeff n:=⟨f.coeff n,by rw [hf,coeff_C_mul]⟩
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
  seedDegree a≤ h ↔ ∀ i,(a.coeff i).natDegree≤ h:=by
 rw [seedDegree,mixed_le_iff]
 constructor
 ·intro h i
  by_cases z:a.coeff i=0
  ·simp [z]
  ·simpa using h 0 0 i (by simpa using z)
 ·intro h k j i non
  by_cases k0:k=0
  ·subst k
   by_cases j0:j=0
   ·subst j
    simpa using h i
   ·simp [coeff_C,j0] at non
  ·simp [coeff_C,k0] at non
theorem seedDegree_mul {a b:R} (an:a≠0) (bn:b≠0):
  seedDegree (a*b)=seedDegree a+seedDegree b:=by
 unfold seedDegree
 rw [map_mul,map_mul,mixed_mul _ (C_ne_zero.mpr (C_ne_zero.mpr an)) (C_ne_zero.mpr (C_ne_zero.mpr bn))]
theorem seedDegree_derivative (a:R):seedDegree a.derivative≤ seedDegree a:=by
 apply (seedDegree_le _ _).mpr
 intro i
 rw [coeff_derivative]
 have n:((i:K[X])+1).natDegree=0:=by rw [←Nat.cast_succ,←C_eq_natCast,natDegree_C]
 exact natDegree_mul_le.trans (by rw [n,add_zero];exact (seedDegree_le _ _).mp le_rfl (i+1))
theorem linear_coeffs (a b:R) (k j:ℕ):
  ((nativeLinear a b).coeff k).coeff j =
   if k=1∧j=0 then a else if k=0∧j=1 then b else 0:=by
 unfold nativeLinear
 simp only [coeff_add,coeff_C_mul_X,coeff_C]
 split_ifs <;> simp_all [coeff_C,coeff_C_mul_X,coeff_X] <;> (intro eq;omega)
theorem linear_slope {a b:R} (an:a≠0):(nativeLinear a b).natDegree=1:=by
 apply Nat.le_antisymm
 ·apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  ext j
  rw [linear_coeffs,coeff_zero]
  split_ifs with h h'
  ·omega
  ·omega
  ·rfl
 ·apply le_natDegree_of_ne_zero
  intro z
  have t:=linear_coeffs a b 1 0
  rw [z,coeff_zero] at t
  exact an (by simpa using t.symm)
theorem linear_weight (w:ℕ) (hw:1≤ w) {a:R} (an:a≠0):
  wdeg w (nativeLinear a a.derivative)=w-1+a.natDegree:=by
 apply Nat.le_antisymm
 ·apply (wdeg_le_iff _ _ _).mpr
  intro k j i nz
  rw [linear_coeffs] at nz
  split_ifs at nz with h h'
  ·rcases h with ⟨rfl,rfl⟩
   have u:=le_natDegree_of_ne_zero nz
   omega
  ·rcases h' with ⟨rfl,rfl⟩
   have u:=(le_natDegree_of_ne_zero nz).trans (natDegree_derivative_le a)
   have h0:a.natDegree≠0:=fun hz=> nz (by rw [derivative_of_natDegree_zero hz,coeff_zero])
   omega
  ·simp at nz
 ·have c:(((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0:=by
   rw [linear_coeffs]
   simpa [coeff_natDegree] using leadingCoeff_ne_zero.mpr an
  have h:=(wdeg_le_iff w _ _).mp le_rfl 1 0 a.natDegree c
  omega
theorem linear_mixed (q:ℕ) {a:R} (an:a≠0):
  mixed q (nativeLinear a a.derivative)=q+seedDegree a:=by
 apply Nat.le_antisymm
 ·apply (mixed_le_iff _ _ _).mpr
  intro k j i nz
  rw [linear_coeffs] at nz ⊢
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
   ·simp [z]
   ·have v:=(mixed_le_iff q _ _).mp le_rfl 1 0 i
     (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff i≠0 by simpa [linear_coeffs] using z)
    simpa [linear_coeffs] using (Nat.le_sub_of_add_le (by simpa [linear_coeffs] using v))
  have z:a.coeff a.natDegree≠0:=by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr an
  have qle:=(mixed_le_iff q _ _).mp le_rfl 1 0 a.natDegree
   (show (((nativeLinear a a.derivative).coeff 1).coeff 0).coeff a.natDegree≠0 by simpa [linear_coeffs] using z)
  simp only [Nat.zero_add,Nat.mul_one] at qle
  omega
private theorem contact_constant (p:R):
  contactDeriv (C (C p):CP)=C (C p.derivative):=by
 apply Polynomial.ext
 intro k
 apply Polynomial.ext
 intro j
 rcases k with _|(_|k) <;> rcases j with _|j <;>
  simp [coeff_contactDeriv,coeff_dXBi,coeff_C,Finsupp.single_apply]
theorem linear_contact (a:R):contactDeriv (nativeLinear a a.derivative)=0:=by
 have eq:nativeLinear a a.derivative=C (C a)*cR+C (C a.derivative)*cY:=by
  simp [nativeLinear,cR,cY,C_mul]
 rw [eq,contactDeriv_add,contactDeriv_mul,contactDeriv_mul,contact_constant,contact_constant,
  second_derivative_zero,contactDeriv_cR,contactDeriv_cY]
 simpa only [map_zero,mul_zero,zero_mul,add_zero,zero_add] using
  (CharTwo.add_self_eq_zero (C (C a.derivative)*cR:CP))
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end
end
section
/-! Every seed label satisfying the factor equation receives the missed-site
roots from the exceptional local system, with its own witness polynomial. -/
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
  intro f g;unfold evalZContact;rw [Polynomial.map_mul]
 rw [show evalZContact (∑ e:KerDIdx w W s,cC (fc e)*kerDBasisPoly e.1) z =
    ∑ e:KerDIdx w W s,evalZContact (cC (fc e)*kerDBasisPoly e.1) z by
    unfold evalZContact;rw [Polynomial.map_sum],evalContact_sum]
 unfold localized
 rw [map_sum];apply Finset.sum_congr rfl;intro e _
 change evalLocal x (y.eval z) P (evalZLocal _ z)=_
 rw [evalZLocal_mul,evalZLocal_locC,evalZLocal_kerDLocalPoly,map_mul,evalLocal_locC,evalLocal_kerDLocalPoly,
  hZ,evalZContact_cC,evalZContact_kerDBasisPoly,evalContact_mul,evalContact_cC]
theorem exceptional_miss {w WF W s d:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X])
  (fc:KerDIdx w WF d→K[X]) (gc:KerDIdx w W s→K[X]) (h b:ℕ) (L:Fibre K)
  (hF:(localized x y fc).coeff 0=(Polynomial.X:Fibre K)^h*L)
  (rows:remainderConditions (localized x y fc) ((Polynomial.X:Fibre K)^h) L b (localized x y gc))
  (onF:evalContact (evalZContact (∑ e,cC (fc e)*kerDBasisPoly e.1) z) P=0)
  (miss:P.eval x≠y.eval z):
  ((Polynomial.X:K[X])-C x)^(2*b) ∣ evalContact (evalZContact (∑ e,cC (gc e)*kerDBasisPoly e.1) z) P:=by
 let ev:=evAt x y z P
 have hw:ev locW=P-C (y.eval z)-(Polynomial.X-C x)*P.derivative:=by
  change evalLocal x (y.eval z) P (evalZLocal locW z)=_
  rw [evalZLocal_locW,evalLocal_locW]
 have he:ev (Polynomial.X:(Fibre K)[X])=(Polynomial.X-C x)^2:=by
  change evalLocal x (y.eval z) P (evalZLocal locT z)=_
  rw [evalZLocal_locT,evalLocal_locT]
 have hunit:IsCoprime ((Polynomial.X:K[X])-C x) (ev locW):=by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro hd
  have hz:=dvd_iff_isRoot.mp hd
  change (ev locW).eval x=0 at hz
  rw [hw] at hz
  exact miss (by simpa [sub_eq_zero] using hz)
 have hpow:ev (C ((Polynomial.X:Fibre K)^h))=(ev locW)^h:=by
  calc
   _=ev ((C (Polynomial.X:Fibre K))^h):=congrArg ev (map_pow _ _ _)
   _=_:=map_pow ev _ _
 rw [←ev_localized x y z P gc]
 exact miss_dvd ev _ _ _ ((Polynomial.X:Fibre K)^h) L hF b rows
  ((ev_localized x y z P fc).trans onF) he (hpow ▸ hunit.pow_right)
end ProximityPrize.SubmissionBinaryLower.B6402MissWitness
end
section
/-! From the primary, regular-miss and exceptional-miss root orders to
vanishing on the original labelled polynomial. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402WitnessRootLoad
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402PrimarySystem
open B6402MissWitness B6402MissedFibres BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K I:Type*} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]
theorem specialize_degree (w W:ℕ) (G:ContactPoly (Polynomial K)) (hw:wdeg w G≤ W) (z:K):
  wdeg w (evalZContact G z)≤ W:=by
 rw [wdeg_le_iff] at hw ⊢
 intro k j i hn
 apply hw k j i
 intro h
 apply hn
 simp [evalZContact,coeff_map,h]
theorem fitted {w W WF s d:ℕ} (x:K) (y:K[X]) (z:K) (P:K[X])
  (fc:KerDIdx w WF d→K[X]) (gc:KerDIdx w W s→K[X]) (V:LocalPoly (Polynomial K))
  (m:ℕ) (hc:twOrdGE (localized x y gc-localized x y fc*V) m)
  (onF:evalContact (evalZContact (∑ e,cC (fc e)*kerDBasisPoly e.1) z) P=0) (fit:P.eval x=y.eval z):
  (Polynomial.X-C x)^(2*m) ∣ evalContact (evalZContact (∑ e,cC (gc e)*kerDBasisPoly e.1) z) P:=by
 have h:=pow_two_mul_dvd_evalLocal_of_twOrdGE x (y.eval z) P fit (twOrdGE_evalZLocal hc z)
 change (Polynomial.X-C x)^(2*m) ∣ evAt x y z P (localized x y gc - localized x y fc*V) at h
 rwa [map_sub,map_mul,ev_localized,ev_localized,onF,zero_mul,sub_zero] at h
end ProximityPrize.SubmissionBinaryLower.B6402WitnessRootLoad
end
section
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
 rw [natDegree_prod _ _ (fun i _=> pow_ne_zero _ (X_sub_C_ne_zero _))] at d
 simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at d
 omega
end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
end
