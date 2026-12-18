import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfReceiverPencil6411
import Mathlib.LinearAlgebra.Lagrange
set_option autoImplicit false
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
private theorem fourth_add (a b:K):(a+b)^4=a^4+b^4:=by
 rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul, ← pow_mul]
private theorem term_bound (l:K) (c a b:K[X]) (hc:c.natDegree≤4572426)
  (ha:a.natDegree≤378126) (hb:b.natDegree≤378126):(C l*c*a*b).natDegree≤5328678:=by
 have t:=natDegree_mul_le (p:=C l*c*a) (q:=b)
 have u:=natDegree_mul_le (p:=C l*c) (q:=a)
 have v:=natDegree_C_mul_le l c
 omega
private theorem determinant_zero (A B C₀ a b c:K[X]) (l m n:K)
  (degA:A.natDegree≤4572426) (degB:B.natDegree≤4572426) (degC:C₀.natDegree≤4572426)
  (dega:a.natDegree≤378126) (degb:b.natDegree≤378126) (degc:c.natDegree≤378126)
  (T:Finset I) (many:5328678<3*T.card)
  (atSite:∀ i∈T, ∃ y₀ y₁ y₂:K,
   (X-C (BinaryIRSProfile.domain i))^3 ∣ A+a*C y₀ ∧
   (X-C (BinaryIRSProfile.domain i))^3 ∣ B+b*C y₁ ∧
   (X-C (BinaryIRSProfile.domain i))^3 ∣ C₀+c*C y₂∧l*y₀+m*y₁+n*y₂=0):
  C l*A*b*c+C m*B*c*a+C n*C₀*a*b=0:=by
 let Q:=C l*A*b*c+C m*B*c*a+C n*C₀*a*b
 have deg:Q.natDegree≤5328678:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (term_bound l A b c degA degb degc) (term_bound m B c a degB degc dega)))
    (term_bound n C₀ a b degC dega degb))
 have van (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^3 ∣ Q:=by
  obtain ⟨u,v,w,du,dv,dw,zero⟩:=atSite i hi
  have z:=congrArg (fun k:K=> (C k:K[X])) zero
  simp only [map_add,map_mul,map_zero] at z
  have total:=dvd_add (dvd_add (dvd_mul_of_dvd_left du (C l*b*c))
   (dvd_mul_of_dvd_left dv (C m*c*a))) (dvd_mul_of_dvd_left dw (C n*a*b))
  have same:(A+a*C u)*(C l*b*c)+(B+b*C v)*(C m*c*a)+(C₀+c*C w)*(C n*a*b)=Q:=by
   dsimp [Q]
   linear_combination a*b*c*z
  rwa [same] at total
 by_contra bad
 change Q≠0 at bad
 have h:=sum_ord_le_natDegree_of_dvd T BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  Q bad (fun _=> 3) van
 have exactCount:T.card*3≤ Q.natDegree:=by simpa using h
 omega
private theorem source_degrees (D:KerD45Data) (hi:D.W_F≤5621000):
  (D.gj 0).natDegree≤4572426∧(D.gj 2).natDegree≤378126:=by
 have c:=D.natDegree_gj_le 0
 have a:=D.natDegree_gj_le 2
 change (D.gj 0).natDegree≤ D.W_F+1-1048575 at c
 change (D.gj 2).natDegree≤ D.W_F+1-5242875 at a
 omega
private theorem high_count {A:Type*} [DecidableEq A] (T:Finset A) (k:A→ℕ):
  (T.filter fun i=> 2≤ k i).card=(T.filter fun i=> k i=2).card+(T.filter fun i=> 3≤ k i).card:=by
 rw [←Finset.card_union_of_disjoint (s:=T.filter fun i=> k i=2)
  (t:=T.filter fun i=> 3≤ k i)]
 ·apply congrArg Finset.card
  ext i
  simp only [Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T <;> simp only [hi,false_and,true_and,or_self] <;> omega
 ·apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
private theorem local_cube {D:KerD45Data} (mid:D.gj 1=0) (i:I) (hi:2≤ D.k i):
  (X-C (BinaryIRSProfile.domain i))^3 ∣ D.gj 0+D.gj 2*C ((D.y i)^4):=by
 have h:=native_receiver_power D mid i
 rw [add_comm,←map_pow] at h
 exact (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans h
/-- Three evaluations of a zero-middle native family share one affine pencil after raising the seed to the fourth power. -/
theorem zero_middle_seed_secant6411 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z₀ z₁ z₂:K} {P₀ P₁ P₂:K[X]} {A₀ A₁ A₂:Finset I}
  (d₀:NativeAt f z₀ P₀ A₀) (d₁:NativeAt f z₁ P₁ A₁) (d₂:NativeAt f z₂ P₂ A₂)
  (low:LowRepresentative d₀) (geom:B6407SmallGateOrdinary.Geometry f)
  (clean:MiddleStable f z₀) (mid:d₀.D.gj 1=0):
  C ((z₁^q)^4-(z₂^q)^4)*d₀.D.gj 0*d₁.D.gj 2*d₂.D.gj 2+
  C ((z₂^q)^4-(z₀^q)^4)*d₁.D.gj 0*d₂.D.gj 2*d₀.D.gj 2+
  C ((z₀^q)^4-(z₁^q)^4)*d₂.D.gj 0*d₀.D.gj 2*d₁.D.gj 2=0:=by
 classical
 let T:=(Finset.univ:Finset I).filter fun i=> 2≤ d₀.D.k i
 have card:T.card=d₀.D.n2+d₀.D.n3:=by
  unfold T KerD45Data.n2 KerD45Data.n3
  exact high_count Finset.univ d₀.D.k
 have plane:=(native_representative_beta_gates d₀ ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geom).2
 change d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<480221 at plane
 have part:=d₀.D.n_sum_eq_N
 change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
 have lo:=d₀.D.hWF_lo
 change 5242875≤ d₀.D.W_F+1 at lo
 have many:5328678<3*T.card:=by omega
 have hz:=d₀.generic_middle_zero clean mid
 have m₁:d₁.D.gj 1=0:=by rw [d₁.middle_specialization,hz,Polynomial.map_zero]
 have m₂:d₂.D.gj 1=0:=by rw [d₂.middle_specialization,hz,Polynomial.map_zero]
 have b₀:=source_degrees d₀.D low.degreeHi
 have cap:f.WF≤5621000:=d₀.weight ▸ low.degreeHi
 have b₁:=source_degrees d₁.D (d₁.weight.trans_le cap)
 have b₂:=source_degrees d₂.D (d₂.weight.trans_le cap)
 apply determinant_zero _ _ _ _ _ _ _ _ _ b₀.1 b₁.1 b₂.1 b₀.2 b₁.2 b₂.2 T many
 intro i hi
 have h₀:2≤ d₀.D.k i:=(Finset.mem_filter.mp hi).2
 have h₁:2≤ d₁.D.k i:=by rw [d₁.orders,←d₀.orders];exact h₀
 have h₂:2≤ d₂.D.k i:=by rw [d₂.orders,←d₀.orders];exact h₀
 refine ⟨(d₀.D.y i)^4,(d₁.D.y i)^4,(d₂.D.y i)^4,local_cube mid i h₀,
  local_cube m₁ i h₁,local_cube m₂ i h₂,?_⟩
 rw [d₀.received,d₁.received,d₂.received]
 simp only [fourth_add,mul_pow]
 ring
end
section
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
private theorem cube_flat (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw [show a^3=a^2*a by ring]
 simp only [hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
 ring
/-- The Hasse equation of the native unshifted quartic gives a true rational interpolation of
  the full positive-order received word. Its numerator fourth power is determined by the spatial derivative. -/
theorem zero_middle_unshifted_receiver6411 (D:KerD45Data) (mid:D.gj 1=0)
  (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (kill:op (D.gj 2) κ (Ndom*D.gj 0)=0): ∃ B:K[X],
  C (Ndom.coeff 1)*B^4=((D.gj 2)^3*(Ndom*D.gj 0)).derivative ∧
  (∀ i:I,1≤ D.k i→B.eval (BinaryIRSProfile.domain i)=
   (D.gj 2).eval (BinaryIRSProfile.domain i)*D.y i) ∧
  4*B.natDegree≤3*(D.gj 2).natDegree+Ndom.natDegree+(D.gj 0).natDegree:=by
 obtain ⟨md,μn,_⟩:=locator_structure
 let a:=D.gj 2
 let c:=D.gj 0
 let Q:=a^3*(Ndom*c)
 have flat:L κ Q=0:=by change L κ (a^3*(Ndom*c))=0;rw [cube_flat,show op a κ (Ndom*c)=0 from kill,mul_zero]
 obtain ⟨A,B,parts⟩:=polynomial_fourth_components Q Ndom κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh flat
 have der:=congrArg Polynomial.derivative parts
 simp only [derivative_add,derivative_mul,derivative_fourth,md,zero_add,mul_zero,add_zero] at der
 refine ⟨B,der.symm,?_,?_⟩
 ·intro i hi
  let x:=BinaryIRSProfile.domain i
  have dv:=native_receiver_power D mid i
  have vd:=(pow_dvd_pow (X-C x) (by omega:1≤2*D.k i-1)).trans dv
  rw [pow_one] at vd
  have zero:=dvd_iff_isRoot.mp vd
  have receiver:a.eval x*(D.y i)^4+c.eval x=0:=by
   simpa only [IsRoot,a,c,eval_add,eval_mul,eval_pow,eval_C] using zero
  have mz:Ndom.eval x=0:=locator_root i
  have val:=congrArg (fun p:K[X]=> p.eval x) der
  simp only [Q,derivative_mul,md,eval_add,eval_mul,eval_pow,eval_C,mz,zero_mul,
   mul_zero,add_zero,zero_add] at val
  apply (iterateFrobenius_inj K 2 2)
  change (B.eval x)^4=(a.eval x*D.y i)^4
  rw [mul_pow]
  apply mul_left_cancel₀ μn
  have cz:c.eval x=a.eval x*(D.y i)^4:=by
   linear_combination receiver - CharTwo.add_self_eq_zero (a.eval x*(D.y i)^4)
  rw [cz] at val
  linear_combination -val
 ·have bd:=natDegree_derivative_le Q
  have qd:=natDegree_mul_le (p:=a^3) (q:=Ndom*c)
  have cd:=natDegree_mul_le (p:=Ndom) (q:=c)
  have eq:=congrArg natDegree der
  rw [natDegree_C_mul μn,natDegree_pow] at eq
  rw [natDegree_pow] at qd
  change 4*B.natDegree≤3*a.natDegree+Ndom.natDegree+c.natDegree
  change Q.natDegree≤3*a.natDegree+(Ndom*c).natDegree at qd
  omega
end
section
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
private theorem countHigh {A:Type*} [DecidableEq A] (T:Finset A) (k:A→ℕ):
  (T.filter fun i=> 2≤ k i).card=(T.filter fun i=> k i=2).card+(T.filter fun i=> 3≤ k i).card:=by
 rw [←Finset.card_union_of_disjoint (s:=T.filter fun i=> k i=2)
  (t:=T.filter fun i=> 3≤ k i)]
 ·apply congrArg Finset.card
  ext i
  simp only [Finset.mem_union,Finset.mem_filter]
  by_cases hi:i∈T <;> simp only [hi,false_and,true_and,or_self] <;> omega
 ·apply Finset.disjoint_left.mpr
  intro i x y
  have a:=(Finset.mem_filter.mp x).2
  have b:=(Finset.mem_filter.mp y).2
  omega
/-- Construct the actual rational receiver simultaneously for any retained seed of this factor. -/
theorem receiver_at_seed {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z z₀:K} {p p₀:K[X]} {A A₀:Finset I} (d₀:NativeAt f z₀ p₀ A₀)
  (low:LowRepresentative d₀) (geom:B6407SmallGateOrdinary.Geometry f)
  (clean:MiddleStable f z₀) (mid:d₀.D.gj 1=0) (d:NativeAt f z p A):
  ∃ b:K[X],C (Ndom.coeff 1)*b^4=((d.D.gj 2)^3*(Ndom*d.D.gj 0)).derivative ∧
   (∀ i:I,1≤ d.D.k i→b.eval (BinaryIRSProfile.domain i)=
    (d.D.gj 2).eval (BinaryIRSProfile.domain i)*d.D.y i) ∧
   4*b.natDegree≤3*(d.D.gj 2).natDegree+Ndom.natDegree+(d.D.gj 0).natDegree:=by
 classical
 have m:d.D.gj 1=0:=by rw [d.middle_specialization,d₀.generic_middle_zero clean mid,Polynomial.map_zero]
 have cc:((Finset.univ:Finset I).filter fun i=>2≤ d.D.k i).card=d₀.D.n2+d₀.D.n3:=by
  rw [d.orders,←d₀.orders]
  unfold KerD45Data.n2 KerD45Data.n3
  exact countHigh _ _
 have plane:=(native_representative_beta_gates d₀ ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geom).2
 change d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<480221 at plane
 have part:=d₀.D.n_sum_eq_N
 change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
 have wf:d.D.W_F=d₀.D.W_F:=d.weight.trans d₀.weight.symm
 have hmin:=d.D.hWF_lo
 change 5242875≤ d.D.W_F+1 at hmin
 have load:2*(d.D.W_F+1-5*wY)+2097152+(d.D.W_F+1-wY)<
   4*((Finset.univ:Finset I).filter fun i=>2≤ d.D.k i).card:=by
  rw [cc];change 2*(d.D.W_F+1-5*1048575)+2097152+(d.D.W_F+1-1048575)<_;omega
 obtain ⟨k,mh,kill⟩:=native_operator_zero d.D m load
 obtain ⟨κ,kd,krel⟩:=locator_operator_coefficient
 obtain ⟨md,μn,_⟩:=locator_structure
 have der:Ndom.derivative≠0:=by rw [md];exact C_ne_zero.mpr μn
 have eq:k=κ:=mul_right_cancel₀ der (mh.symm.trans krel)
 exact zero_middle_unshifted_receiver6411 d.D m k (by rw [eq];exact kd) mh kill
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
variable {F T:Type*} [Field F] [Field T]
/-- A common X-divisor observed on enough labels persists at every label, including exceptional labels. -/
theorem divisor_interpolate (ι:F →+* T) (A:F[X][X]) (g:T[X]) (s:Finset F)
  (short: ∀ n:ℕ,(A.coeff n).natDegree< s.card)
  (good: ∀ z∈s,g ∣ (A.map (evalRingHom z)).map ι) (t:F):
  g ∣ (A.map (evalRingHom t)).map ι:=by
 classical
 have interp (n:ℕ):=Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff n)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short n))
 have e:(A.map (evalRingHom t)).map ι =
   ∑ z∈s,C (ι ((Lagrange.basis s id z).eval t))*(A.map (evalRingHom z)).map ι:=by
  ext n
  have h:=congrArg (fun p:F[X]=> ι (p.eval t)) (interp n)
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,id_eq] at h
  simp only [Polynomial.coeff_map,Polynomial.coe_evalRingHom,finsetSum_coeff,coeff_C_mul]
  simpa only [mul_comm] using h
 rw [e]
 apply Finset.dvd_sum
 intro z hz
 exact dvd_mul_of_dvd_right (good z hz) _
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6402MixedDegree ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {K:Type*} [CommRing K]
local notation "B" => K[X][X]
local notation (priority := high) "Y" => (Polynomial.X : B)
end
section
open B6402SeedCoordinates B6401ResLineOrd B6407HomogeneousShear B6407GradedShear B6402QuotientSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
local notation (priority := high) "X" => Polynomial.X
end
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
/-- Spatial divisibility at enough distinct labels over F descends to the polynomial family itself,
with the seed an indeterminate over L. -/
theorem generic_divisor_interpolate6411 {F L:Type*} [Field F] [Field L]
  (ι:F→+*L) (A:F[X][X]) (g:L[X]) (s:Finset F)
  (short: ∀ i:ℕ,(A.coeff i).natDegree< s.card)
  (good: ∀ z∈s,g ∣ (A.map (evalRingHom z)).map ι):
  g.map (C:L→+*L[X]) ∣ A.map (Polynomial.mapRingHom ι):=by
 classical
 let B (z:F):=((A.map (evalRingHom z)).map ι).map (C:L→+*L[X])
 let w (z:F):=(Lagrange.basis s id z).map ι
 have identity:A.map (Polynomial.mapRingHom ι) = ∑ z∈s,C (w z)*B z:=by
  apply Polynomial.ext
  intro i
  have h:=congrArg (Polynomial.map ι)
   (Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff i)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short i)))
  simp only [Lagrange.interpolate_apply,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,id_eq] at h
  simp only [Polynomial.coeff_map,Polynomial.coe_mapRingHom,finsetSum_coeff,coeff_C_mul,
   B,w,Polynomial.coe_evalRingHom]
  simpa only [mul_comm] using h
 rw [identity]
 apply Finset.dvd_sum
 intro z hz
 exact dvd_mul_of_dvd_right (_root_.map_dvd (Polynomial.mapRingHom (C:L→+*L[X])) (good z hz)) _
/-- An odd unreduced multiplicity of a polynomial family forces every logarithmic denominator
satisfying the derivative relation to vanish at that spatial point. -/
theorem log_relation_at_odd6411 {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  (a d r:R[X]) (x:R) (m:ℕ) (odd:m%2=1)
  (ar:a=(X-C x)^m*r) (rx:r.eval x≠0)
  (relation:d*a.derivative=d.derivative*a):d.eval x=0:=by
 have n:m=m-1+1:=by omega
 let t:R[X]:=X-C x
 have dt:t.derivative=1:=by simp [t,derivative_sub]
 have tz:t.eval x=0:=by simp [t]
 have tn:t≠0:=X_sub_C_ne_zero x
 have cast:(m:R[X])=1:=by rw [CharP.cast_eq_mod _ 2,odd,Nat.cast_one]
 change a=t^m*r at ar
 have fact:t^m=t^(m-1)*t:=by rw [←pow_succ];congr 1
 have da:a.derivative=t^(m-1)*(r+t*r.derivative):=by
  rw [ar,derivative_mul,derivative_pow,dt,mul_one,map_natCast,cast,one_mul,fact]
  ring
 rw [da,ar,fact] at relation
 have short:d*(r+t*r.derivative)=d.derivative*(t*r):=by
  apply mul_left_cancel₀ (pow_ne_zero (m-1) tn)
  linear_combination relation
 have e:=congrArg (Polynomial.eval x) short
 simp only [eval_mul,eval_add,tz,zero_mul,add_zero,mul_zero] at e
 exact (mul_eq_zero.mp e).resolve_right rx
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end
section
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6407ExteriorNative ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {L:Type*} [Field L] [CharP L 2]
private theorem ordPower (x:L) (p:L[X]) (pn:p≠0) (k:ℕ):
  (p^k).rootMultiplicity x=k*(p.rootMultiplicity x):=by
 induction k with
 | zero=> simp
 | succ k ih=>
  rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]
/-- Every odd exterior pole with nonvanishing slope constant is a pole of the shared receiver.
The exact order of the unreduced receiver numerator is also determined. -/
theorem receiver_odd_exterior_pole (a c N b d u:L[X]) (μ x:L) (hn:μ≠0)
  (an:a≠0) (dn:d≠0) (hx:N.eval x≠0) (cx:c.eval x≠0)
  (odd:a.rootMultiplicity x%2=1)
  (m:C μ*b^4=(a^3*(N*c)).derivative) (rep:u*a=d*b):
  d.eval x=0∧4*b.rootMultiplicity x+1=3*a.rootMultiplicity x:=by
 have cn:c≠0:=fun hz=> cx (by simp [hz])
 have Nn:N≠0:=fun hz=> hx (by simp [hz])
 let Q:=a^3*(N*c)
 have Qn:Q≠0:=mul_ne_zero (pow_ne_zero _ an) (mul_ne_zero Nn cn)
 have od:Q.rootMultiplicity x=3*a.rootMultiplicity x:=by
  dsimp only [Q]
  rw [rootMultiplicity_mul Qn,rootMultiplicity_mul (mul_ne_zero Nn cn),ordPower _ _ an,
   rootMultiplicity_eq_zero cx,rootMultiplicity_eq_zero hx,zero_add,add_zero]
 obtain ⟨neq,dord⟩:=(derivative_local_orders x Q Qn).1 (by rw [od];omega)
 have bn:b≠0:=fun hz=> neq (by rw [←m,hz,zero_pow (by decide),mul_zero])
 have un:u≠0:=by
  intro hz
  rw [hz,zero_mul] at rep
  exact mul_ne_zero dn bn rep.symm
 have h:=congrArg (Polynomial.rootMultiplicity x) m
 change (C μ*b^4).rootMultiplicity x=Q.derivative.rootMultiplicity x at h
 rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)),
   rootMultiplicity_C,zero_add,ordPower _ _ bn,dord,od] at h
 have count:=congrArg (Polynomial.rootMultiplicity x) rep
 rw [rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bn)] at count
 constructor
 ·by_contra none
  rw [rootMultiplicity_eq_zero none] at count
  omega
 ·omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
