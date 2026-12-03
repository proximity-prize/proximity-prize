import ProximityPrize.SubmissionLower.R6966ProofGenericPhysicalCentre
import ProximityPrize.SubmissionLower.R6966ProofWordUnconstrainedPrice
import ProximityPrize.SubmissionLower.R6966ProofAffineODE
import ProximityPrize.SubmissionLower.R6966ProofPadeNativeQuotient
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
set_option Elab.async false

-- merge9 module R6966ProofFixedNodeRows
section Merged_R6966ProofFixedNodeRows

set_option Elab.async false

namespace Research6966.FixedNodeRows
open Polynomial Finset Module
open WordSurfaceJets (Pol)
open scoped Polynomial Differential
noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {K σ:Type*} [Field K]
abbrev Coeff (σ K:Type*) [Field K] := MvPolynomial σ K[X]
abbrev Row (σ K:Type*) [Field K] := (Coeff σ K)[X]

private def makeDifferential {R:Type*} [CommRing R] (D:R→+R) (mul:∀a b,D (a*b)=a*D b+b*D a) : Differential R where
  deriv:=Derivation.mk' D.toIntLinearMap (fun a b=>mul a b)

@[instance_reducible] def ordinary (K:Type*) [Field K] : Differential K[X] :=
  makeDifferential Polynomial.derivative.toAddMonoidHom (fun a b=>by
    change (a*b).derivative=a*b.derivative+b*a.derivative
    rw [Polynomial.derivative_mul];ring)
attribute [local instance] ordinary GenericPhysicalCentre.seeds

def evaluate (z:σ→K) (y:K[X]) : Row σ K→+*K[X] :=
  eval₂RingHom (MvPolynomial.eval (fun i=>C (z i))) y

def centre (x y:K) : Row σ K→+*MvPolynomial σ K :=
  eval₂RingHom (MvPolynomial.map (evalRingHom x)) (MvPolynomial.C y)

theorem specialize (z:σ→K) (S:K[X]) (x:K) :
    (MvPolynomial.eval z).comp (centre x (S.eval x))=(evalRingHom x).comp (evaluate z S) := by
  apply Polynomial.ringHom_ext
  · intro p
    have base:(MvPolynomial.eval z).comp (MvPolynomial.map (evalRingHom x))=
        (evalRingHom x).comp (MvPolynomial.eval (fun i=>C (z i))) := by
      apply MvPolynomial.ringHom_ext
      · intro c;simp
      · intro i;simp
    simpa only [centre,evaluate,RingHom.comp_apply,coe_eval₂RingHom,eval₂_C] using RingHom.congr_fun base p
  · simp [centre,evaluate]

private theorem center_degree (x y:K) {P:Row σ K} {u:ℕ}
    (bound:∀ i,(P.coeff i).totalDegree≤u) : (centre x y P).totalDegree≤u := by
  change (P.eval₂ (MvPolynomial.map (evalRingHom x)) (MvPolynomial.C y)).totalDegree≤_
  rw [eval₂_eq_sum,Polynomial.sum_def]
  apply (MvPolynomial.totalDegree_finsetSum ..).trans (Finset.sup_le _)
  intro i _
  apply (MvPolynomial.totalDegree_mul ..).trans
  rw [←map_pow,MvPolynomial.totalDegree_C,add_zero]
  exact (Finset.sup_mono (MvPolynomial.support_map_subset (evalRingHom x) (P.coeff i))).trans (bound i)

private theorem deriv_total (P:Coeff σ K) : (Differential.deriv P).totalDegree≤P.totalDegree := by
  apply Finset.sup_le
  intro e he
  apply MvPolynomial.le_totalDegree
  apply MvPolynomial.mem_support_iff.mpr
  intro zero
  exact (MvPolynomial.mem_support_iff.mp he) (by rw [GenericPhysicalCentre.deriv_coeff,zero,map_zero])

def coeffAt (A B:Row σ K) (d:ℕ) (x₀ y₀:K) : ℕ→MvPolynomial σ K
  | 0=>MvPolynomial.C y₀*(centre x₀ y₀ A)^(2*d-1)
  | j+1=>centre x₀ y₀ (QuadraticWeight.numerator A B j)*(centre x₀ y₀ A)^(2*d-1-(2*j+1))

def test (A B:Row σ K) (d:ℕ) (x₀ y₀ x answer:K) : MvPolynomial σ K :=
  (∑ j∈range (d+1),MvPolynomial.C ((x-x₀)^j/(j.factorial:K))*coeffAt A B d x₀ y₀ j)-
    MvPolynomial.C answer*(centre x₀ y₀ A)^(2*d-1)

theorem test_degree (A B:Row σ K) (d u:ℕ) (x₀ y₀ x answer:K) (ha:∀ i,(A.coeff i).totalDegree≤u)
    (hb:∀ i,(B.coeff i).totalDegree≤u) : (test A B d x₀ y₀ x answer).totalDegree≤(2*d-1)*u := by
  let k:=2*d-1
  have den:(centre x₀ y₀ A).totalDegree≤u:=center_degree x₀ y₀ ha
  have power (n:ℕ):((centre x₀ y₀ A)^n).totalDegree≤n*u :=
    (MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul_left n den)
  have cap (j:ℕ) (le:j≤d):(coeffAt A B d x₀ y₀ j).totalDegree≤k*u := by
    cases j with
    | zero=>exact (MvPolynomial.totalDegree_mul ..).trans (by rw [MvPolynomial.totalDegree_C,zero_add];exact power k)
    | succ j=>
      have num:=center_degree x₀ y₀ (QuadraticWeight.coefficient_degree A B u deriv_total ha hb j)
      exact (MvPolynomial.totalDegree_mul ..).trans
        ((Nat.add_le_add num (power (k-(2*j+1)))).trans_eq (by rw [←Nat.add_mul];congr 1;dsimp [k];omega))
  unfold test
  apply (MvPolynomial.totalDegree_sub ..).trans (max_le _ _)
  · apply (MvPolynomial.totalDegree_finsetSum ..).trans (Finset.sup_le _)
    intro j hj
    exact (MvPolynomial.totalDegree_mul ..).trans (by rw [MvPolynomial.totalDegree_C,zero_add];exact cap j (Nat.le_of_lt_succ (mem_range.mp hj)))
  · exact (MvPolynomial.totalDegree_mul ..).trans (by rw [MvPolynomial.totalDegree_C,zero_add];exact power k)

theorem test_detects (z:σ→K) (S:K[X]) (x₀ y₀ x answer:K) (hit:S.eval x₀=y₀) (A B:Row σ K)
    (law:evaluate z S A*S.derivative=evaluate z S B) (regular:(evaluate z S A).eval x₀≠0)
    (d:ℕ) (deg:S.natDegree≤d) (fac:∀ j≤d,(j.factorial:K)≠0) :
    MvPolynomial.eval z (test A B d x₀ y₀ x answer)=0 ↔ S.eval x=answer := by
  subst y₀
  let e:=MvPolynomial.eval z
  let v:=evaluate z S
  let a:=(v A).eval x₀
  have comm (P:Row σ K):e (centre x₀ (S.eval x₀) P)=(v P).eval x₀ :=
    RingHom.congr_fun (specialize z S x₀) P
  have entry (j:ℕ) (le:j≤d):e (coeffAt A B d x₀ (S.eval x₀) j)=a^(2*d-1)*(Polynomial.derivative^[j] S).eval x₀ := by
    cases j with
    | zero=>rw [coeffAt,map_mul,map_pow,comm];simp [e,a,mul_comm]
    | succ j=>
      letI : Algebra (Coeff σ K) K[X] := (MvPolynomial.eval (fun i=>C (z i))).toAlgebra
      letI : DifferentialAlgebra (Coeff σ K) K[X] := ⟨fun P=>GenericPhysicalCentre.deriv_eval
        (fun i=>C (z i)) (fun i=>Polynomial.derivative_C) P⟩
      have raw:=QuadraticWeight.cleared A B S law j
      have dj (n:ℕ):Differential.deriv^[n] S=Polynomial.derivative^[n] S:=rfl
      change v A^(2*j+1)*Differential.deriv^[j+1] S=v (QuadraticWeight.numerator A B j) at raw
      have evaluated:=congrArg (evalRingHom x₀) raw
      simp only [map_mul,map_pow,coe_evalRingHom,dj] at evaluated
      rw [coeffAt,map_mul,map_pow,comm,comm,←evaluated,mul_right_comm,←pow_add]
      rw [show 2*j+1+(2*d-1-(2*j+1))=2*d-1 by omega]
  change e (test A B d x₀ (S.eval x₀) x answer)=0 ↔ _
  rw [test,map_sub,map_sum,map_mul,map_pow,comm]
  have value:e (MvPolynomial.C answer)=answer:=MvPolynomial.eval_C _
  have sum:(∑j∈range (d+1),e (MvPolynomial.C ((x-x₀)^j/(j.factorial:K))*coeffAt A B d x₀ (S.eval x₀) j))=
      a^(2*d-1)*S.eval x := by
    rw [AffineODE.evaluation_from_derivatives S x₀ x d deg fac,Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [map_mul,entry j (Nat.le_of_lt_succ (mem_range.mp hj)),show e (MvPolynomial.C ((x-x₀)^j/(j.factorial:K)))=_ from MvPolynomial.eval_C _]
    ring
  rw [sum,value,mul_comm answer,←mul_sub,mul_eq_zero,or_iff_right (pow_ne_zero _ regular),sub_eq_zero]

end
end Research6966.FixedNodeRows

end Merged_R6966ProofFixedNodeRows

-- merge9 module R6966ProofPhysicalChartAtMark
section Merged_R6966ProofPhysicalChartAtMark

section ZMerged_R6966ProofGlobalPrimitive
set_option Elab.async false

namespace Research6966.GlobalPrimitive
open Polynomial
open scoped Polynomial
noncomputable section

/-- Clearing denominators only needs units in the target. It therefore
applies to the physical chart localized away from its CRT denominators. -/
def Clears {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S) : Prop :=
  ∀ y:S,∃ a d:R,IsUnit (f d) ∧ f a=f d*y

theorem clear_localization {R S:Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M:Submonoid R) [IsLocalization M S] : Clears (algebraMap R S) := by
  intro y
  obtain ⟨d,a,id⟩:=IsLocalization.exists_integer_multiple M y
  exact ⟨a,d.val,IsLocalization.map_units S d,by simpa only [Algebra.smul_def] using id⟩

theorem clear_poly {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S) (base:Clears f) :
    ∀ P:S[X],∃ (A:R[X]) (d:R),IsUnit (f d) ∧ A.map f=C (f d)*P := by
  intro P
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨A,a,au,hA⟩:=hp
    obtain ⟨B,b,bu,hB⟩:=hq
    refine ⟨C b*A+C a*B,a*b,(map_mul f a b) ▸ au.mul bu,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,hA,hB,map_mul f,map_mul]
    ring
  | monomial j c =>
    obtain ⟨a,d,du,eq⟩:=base c
    exact ⟨monomial j a,d,du,by rw [Polynomial.map_monomial,C_mul_monomial,eq]⟩

theorem lift_clear {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S) (base:Clears f) :
    Clears (mapRingHom f) := by
  intro P
  obtain ⟨A,d,du,id⟩:=clear_poly f base P
  exact ⟨A,C d,by simpa only [coe_mapRingHom,Polynomial.map_C] using du.map (C:S→+*S[X]),
    by simpa only [coe_mapRingHom,Polynomial.map_C] using id⟩

private theorem right_unit {S:Type*} [CommRing S] [IsDomain S] {H A B:S} (hn:H≠0)
    (eq:H=A*B) (dv:H∣A) : IsUnit B := by
  obtain ⟨t,id⟩:=dv
  have an:=left_ne_zero_of_mul (eq ▸ hn)
  have cancel:A*1=A*(B*t):=by rw [mul_one,←mul_assoc,←eq];exact id
  exact IsUnit.of_mul_eq_one t (mul_left_cancel₀ an cancel).symm

theorem irreducible_image {R S:Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f:R→+*S) (inj:Function.Injective f) (clear:Clears f) {p:R} (prime:Prime p)
    (nu:¬IsUnit (f p)) : Irreducible (f p) := by
  have nz:f p≠0:=(map_ne_zero_iff _ inj).mpr prime.ne_zero
  refine ⟨nu,?_⟩
  intro A B pair
  obtain ⟨a,d,du,eqA⟩:=clear A
  obtain ⟨b,e,eu,eqB⟩:=clear B
  have div:p∣a*b:=by
    use d*e
    apply inj
    rw [map_mul,map_mul,map_mul,eqA,eqB,pair];ring
  have descend {a d:R} {A:S} (dv:p∣a) (eq:f a=f d*A) (u:IsUnit (f d)) : f p∣A :=
    (associated_unit_mul_left _ _ u).dvd_iff_dvd_right.mp (eq ▸ map_dvd f dv)
  rcases prime.dvd_or_dvd div with left|right
  · exact Or.inr (right_unit nz pair (descend left eqA du))
  · exact Or.inl (right_unit nz (pair.trans (mul_comm ..)) (descend right eqB eu))

/-- A prime equation over the localized ring has one global prime
representative up to a unit of that ring. No denominator degree is charged. -/
theorem global_prime {R S:Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] (f:R→+*S) (inj:Function.Injective f) (clear:Clears f)
    {H:S} (hp:Prime H) : ∃ P:R,Prime P ∧ Associated (f P) H := by
  classical
  have extract (r:R):r≠0 → H∣f r → ∃ P:R,Prime P ∧ Associated (f P) H := by
    induction r using UniqueFactorizationMonoid.induction_on_prime with
    | h₁=>simp
    | h₂ e unit=>
      intro _ dv;exact False.elim (hp.not_unit (isUnit_of_dvd_unit dv (unit.map f)))
    | h₃ r p _ pr ih=>
      intro nz dv
      rw [map_mul] at dv
      rcases hp.dvd_or_dvd dv with yes|later
      · have ir:=irreducible_image f inj clear pr (fun un=>hp.not_unit (isUnit_of_dvd_unit yes un))
        exact ⟨p,pr,(hp.irreducible.associated_of_dvd ir yes).symm⟩
      · exact ih (right_ne_zero_of_mul nz) later
  obtain ⟨r,d,unit,eq⟩:=clear H
  have nz:r≠0:=by intro z;rw [z,map_zero] at eq;exact (mul_ne_zero unit.ne_zero hp.ne_zero) eq.symm
  exact extract r nz (eq ▸ dvd_mul_left _ _)


theorem clear_comp {R S T:Type*} [CommRing R] [CommRing S] [CommRing T] (f:R→+*S) (g:S→+*T)
    (a:Clears f) (b:Clears g) : Clears (g.comp f) := by
  intro z
  obtain ⟨p,q,qu,eq⟩:=b z
  obtain ⟨n,d,du,nv⟩:=a p
  obtain ⟨m,e,eu,mv⟩:=a q
  refine ⟨n*e,m*d,?_,?_⟩
  · simp only [RingHom.comp_apply,map_mul,mv]
    exact ((eu.map g).mul qu).mul (du.map g)
  · simp only [RingHom.comp_apply,map_mul,nv,mv,eq]
    ring

theorem prime_image {R S:Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f:R→+*S) (inj:Function.Injective f) (clear:Clears f) {p:R} (prime:Prime p)
    (nu:¬IsUnit (f p)) : Prime (f p) := by
  refine ⟨(map_ne_zero_iff _ inj).mpr prime.ne_zero,nu,?_⟩
  rintro A B ⟨t,eq⟩
  obtain ⟨a,da,au,ac⟩:=clear A
  obtain ⟨b,db,bu,bc⟩:=clear B
  obtain ⟨c,dc,cu,cc⟩:=clear t
  have pay:p∣dc*(a*b):=by
    use da*db*c
    apply inj
    simp only [map_mul,ac,bc,cc]
    calc
      _ = (f dc)*(f da)*(f db)*(A*B) := by ring
      _ = _ := by rw [eq];ring
  rcases prime.dvd_or_dvd pay with unit|divide
  · exact False.elim (nu (isUnit_of_dvd_unit (map_dvd f unit) cu))
  rcases prime.dvd_or_dvd divide with l|r
  · exact Or.inl ((associated_unit_mul_left _ _ au).dvd_iff_dvd_right.mp (ac ▸ map_dvd f l))
  · exact Or.inr ((associated_unit_mul_left _ _ bu).dvd_iff_dvd_right.mp (bc ▸ map_dvd f r))

theorem clear_two {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S) (base:Clears f) :
    ∀ P:S[X][X],∃ (N:R[X][X]) (d:R),IsUnit (f d) ∧ K1_14_1_4.doubleMap f N=K1_14_1.jetConstant (f d)*P := by
  intro P
  induction P using Polynomial.induction_on' with
  | add P Q hp hq=>
    obtain ⟨N,d,du,hN⟩:=hp
    obtain ⟨M,e,eu,hM⟩:=hq
    refine ⟨K1_14_1.jetConstant e*N+K1_14_1.jetConstant d*M,d*e,(map_mul f _ _) ▸ du.mul eu,?_⟩
    have const (r:R):K1_14_1_4.doubleMap f (K1_14_1.jetConstant r)=K1_14_1.jetConstant (f r):=by
      simp [K1_14_1_4.doubleMap,K1_14_1.jetConstant]
    rw [map_add,map_mul,map_mul,const,const,hN,hM,map_mul f,map_mul];ring
  | monomial j p=>
    obtain ⟨N,d,du,hN⟩:=clear_poly f base p
    refine ⟨monomial j N,d,du,?_⟩
    change (monomial j N).map (mapRingHom f)=C (C (f d))*monomial j p
    rw [map_monomial,coe_mapRingHom,hN,C_mul_monomial]

/-- A positive-slope prime cannot divide a nonzero scalar denominator.
This descends generic divisibility directly over the localized node chart. -/
theorem descend_jet {R S:Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f:R→+*S) (inj:Function.Injective f) (clear:Clears f) {p q:R[X][X]}
    (pr:Prime p) (pos:0<p.natDegree) (div:K1_14_1_4.doubleMap f p∣K1_14_1_4.doubleMap f q) : p∣q := by
  obtain ⟨s,eq⟩:=div
  obtain ⟨n,d,du,id⟩:=clear_two f clear s
  have faithful:Function.Injective (K1_14_1_4.doubleMap f):=map_injective _ (map_injective _ inj)
  have c:K1_14_1_4.doubleMap f (K1_14_1.jetConstant d)=K1_14_1.jetConstant (f d):=by
    simp [K1_14_1_4.doubleMap,K1_14_1.jetConstant]
  have product:p∣K1_14_1.jetConstant d*q := by
    use n;apply faithful
    rw [map_mul,map_mul,c,eq,id];ring
  rcases pr.dvd_or_dvd product with bad|yes
  · have dn:d≠0:=fun zero=>du.ne_zero (zero ▸ map_zero f)
    have nz:(K1_14_1.jetConstant d:R[X][X])≠0:=C_ne_zero.mpr (C_ne_zero.mpr dn)
    have impossible:=natDegree_le_of_dvd bad nz
    simp [K1_14_1.jetConstant] at impossible;omega
  · exact yes

theorem unit_constant {R:Type*} [CommRing R] [IsDomain R] {p:R[X][X]} (unit:IsUnit p) :
    ∃ c:R,IsUnit c ∧ p=K1_14_1.jetConstant c := by
  obtain ⟨q,qu,id⟩:=Polynomial.isUnit_iff.mp unit
  obtain ⟨c,cu,cq⟩:=Polynomial.isUnit_iff.mp qu
  exact ⟨c,cu,id.symm.trans (congrArg C cq.symm)⟩

end
end Research6966.GlobalPrimitive

end ZMerged_R6966ProofGlobalPrimitive

section ZMerged_R6966ProofPhysicalChartAtMark
set_option Elab.async false

-- merged module R6966ProofRegularPhysicalChart
section Merged_R6966ProofRegularPhysicalChart

set_option Elab.async false

-- merged module R6966ProofPhysicalPrimitiveCoeffs
section Merged_R6966ProofPhysicalPrimitiveCoeffs

namespace Research6966.PhysicalPrimitiveCoeffs
open Polynomial Finset
open K1_14 (L FX Jet Seeds)
open K1_14_1 (SeedPoly Source RawSource jetConstant)
open K1_14_1_4 (doubleMap centerBase evalRaw)
open GlobalPrimitive (Clears)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 700000
set_option maxSynthPendingDepth 24
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

abbrev R:=SeedPoly[X]
abbrev k:=K1_14_1.SeedField
def rawCoeff : R→+*k[X]:=mapRingHom (algebraMap SeedPoly k)
def phys : L[X]→+*R:=mapRingHom MvPolynomial.C
def seeds : SeedPoly→+*R:=C

theorem physical_only (P:L[X]) : centerBase (phys P)=MvPolynomial.C (algebraMap L[X] FX P) := by
  have eq:centerBase.comp phys=MvPolynomial.C.comp (algebraMap L[X] FX) := by
    apply Polynomial.ringHom_ext
    · intro c
      change centerBase ((C c).map MvPolynomial.C)=_
      rw [Polynomial.map_C]
      simp only [centerBase,coe_eval₂RingHom,eval₂_C,RingHom.comp_apply]
      change MvPolynomial.map (algebraMap L FX) (MvPolynomial.C c)=_
      rw [MvPolynomial.map_C];rfl
    · change centerBase (Polynomial.X.map MvPolynomial.C)=_
      rw [Polynomial.map_X];simp only [centerBase,coe_eval₂RingHom,eval₂_X,RingHom.comp_apply]
  exact RingHom.congr_fun eq P

theorem seed_only (i:Fin 2) : centerBase (seeds (MvPolynomial.X i))=MvPolynomial.X i := by
  change (eval₂RingHom _ _ (C (MvPolynomial.X i)):Seeds)=_
  rw [coe_eval₂RingHom,eval₂_C]
  exact MvPolynomial.map_X _ _

theorem native_clears : Clears centerBase := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C c=>
    obtain ⟨n,d,nd,id⟩:=IsFractionRing.div_surjective L[X] c
    have nz:algebraMap L[X] FX d≠0:=(map_ne_zero_iff _ (IsFractionRing.injective L[X] FX)).mpr (nonZeroDivisors.ne_zero nd)
    refine ⟨phys n,phys d,physical_only d ▸ nz.isUnit.map MvPolynomial.C,?_⟩
    rw [physical_only,physical_only,←map_mul MvPolynomial.C]
    apply congrArg MvPolynomial.C
    rw [←id,mul_comm,div_mul_cancel₀ _ nz]
  | add A B ha hb=>
    obtain ⟨a,d,du,first⟩:=ha
    obtain ⟨b,e,eu,second⟩:=hb
    refine ⟨e*a+d*b,d*e,(map_mul centerBase _ _) ▸ du.mul eu,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,first,second];ring
  | mul_X P i ih=>
    obtain ⟨p,d,du,eq⟩:=ih
    exact ⟨p*seeds (MvPolynomial.X i),d,du,by rw [map_mul,eq,seed_only,mul_assoc]⟩

theorem raw_clears : Clears rawCoeff :=
  GlobalPrimitive.lift_clear _ (GlobalPrimitive.clear_localization (nonZeroDivisors SeedPoly))

theorem global_native {N:Jet} (prime:Prime N) :
    ∃ P:Source,Prime P ∧ Associated (doubleMap centerBase P) N :=
  GlobalPrimitive.global_prime (doubleMap centerBase)
    (map_injective _ (map_injective _ PadeRawField.center_injective))
    (GlobalPrimitive.lift_clear _ (GlobalPrimitive.lift_clear _ native_clears)) prime

theorem global_raw {N:RawSource} (prime:Prime N) :
    ∃ P:Source,Prime P ∧ Associated (doubleMap rawCoeff P) N :=
  GlobalPrimitive.global_prime (doubleMap rawCoeff)
    (map_injective _ (map_injective _ (map_injective _ (IsFractionRing.injective SeedPoly k))))
    (GlobalPrimitive.lift_clear _ (GlobalPrimitive.lift_clear _ raw_clears)) prime

/-- Transpose the abscissa and the two seeds. This permits specialization at
a fixed physical coordinate without evaluating any rational coefficients. -/
def transpose : R≃ₐ[L]MvPolynomial (Fin 2) L[X] :=
  (MvPolynomial.optionEquivLeft L (Fin 2)).symm.trans (MvPolynomial.optionEquivRight L (Fin 2))

theorem transpose_agrees (P:R) :
    MvPolynomial.map (algebraMap L[X] FX) (transpose P)=centerBase P := by
  have eq:(MvPolynomial.map (algebraMap L[X] FX)).comp transpose.toRingHom=centerBase := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro c
        have calc₀:(MvPolynomial.optionEquivLeft L (Fin 2)).symm (C (MvPolynomial.C c))=MvPolynomial.C c :=
          (MvPolynomial.optionEquivLeft L (Fin 2)).symm_apply_eq.mpr (MvPolynomial.optionEquivLeft_C L _ c).symm
        change MvPolynomial.map _ ((MvPolynomial.optionEquivRight L _) ((MvPolynomial.optionEquivLeft L _).symm (C (MvPolynomial.C c))))=_
        rw [calc₀,MvPolynomial.optionEquivRight_C,MvPolynomial.map_C]
        change _=centerBase (C (MvPolynomial.C c))
        exact (physical_only (C c)).symm.trans (congrArg centerBase (Polynomial.map_C ..))
      · intro i
        change MvPolynomial.map _ ((MvPolynomial.optionEquivRight L _) ((MvPolynomial.optionEquivLeft L _).symm (C (MvPolynomial.X i))))=_
        rw [MvPolynomial.optionEquivLeft_symm_C_X,MvPolynomial.optionEquivRight_X_some,MvPolynomial.map_X]
        exact (seed_only i).symm
    · change MvPolynomial.map _ ((MvPolynomial.optionEquivRight L _) ((MvPolynomial.optionEquivLeft L _).symm Polynomial.X))=_
      rw [MvPolynomial.optionEquivLeft_symm_X,MvPolynomial.optionEquivRight_X_none,MvPolynomial.map_C]
      simp only [centerBase,coe_eval₂RingHom,eval₂_X]
  exact RingHom.congr_fun eq P

end
end Research6966.PhysicalPrimitiveCoeffs

end Merged_R6966ProofPhysicalPrimitiveCoeffs

-- merged module R6966ProofRegularPhysicalChart
section Merged_R6966ProofRegularPhysicalChart

namespace Research6966.RegularPhysicalChart
open Polynomial
open K1_14_1 (jetConstant)
open K1_14_1_4 (substitute doubleMap)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 650000
variable {R:Type*} [CommRing R]

abbrev yVar (R:Type*) [CommRing R] : R[X][X]:=C (Polynomial.X:R[X])
abbrev vVar (R:Type*) [CommRing R] : R[X][X]:=Polynomial.X

def transform (a b u d:R) : R[X][X]→+*R[X][X] :=
  substitute (RingHom.id R) (jetConstant a*yVar R+jetConstant b)
    (jetConstant a*vVar R+jetConstant u*yVar R+jetConstant d)

private theorem onC (a b u d c:R) : transform a b u d (jetConstant c)=jetConstant c := by
  simp [transform,substitute,jetConstant]
private theorem onY (a b u d:R) : transform a b u d (yVar R)=jetConstant a*yVar R+jetConstant b := by
  simp [transform,substitute,yVar]
private theorem onV (a b u d:R) : transform a b u d (vVar R)=jetConstant a*vVar R+jetConstant u*yVar R+jetConstant d := by
  simp [transform,substitute,vVar]

private theorem ext {S:Type*} [CommRing S] {f g:R[X][X]→+*S} (c:∀ r,f (jetConstant r)=g (jetConstant r))
    (y:f (yVar R)=g (yVar R)) (v:f (vVar R)=g (vVar R)) : f=g :=
  Polynomial.ringHom_ext' (Polynomial.ringHom_ext c y) v

theorem comp (a b u d s t v j:R) : (transform a b u d).comp (transform s t v j) =
    transform (s*a) (s*b+t) (s*u+v*a) (s*d+v*b+j) := by
  apply ext
  · intro c;simp only [RingHom.comp_apply,onC]
  · simp only [RingHom.comp_apply,onY,map_add,map_mul,onC,onY]
    ring
  · simp only [RingHom.comp_apply,onV,map_add,map_mul,onC,onV,onY]
    ring

private theorem identity : transform (1:R) 0 0 0=RingHom.id _ := by
  apply ext
  · intro c;rw [onC];rfl
  · rw [onY];simp
  · rw [onV];simp

theorem bijective (a:Rˣ) (b u d:R) : Function.Bijective (transform (↑a:R) b u d) := by
  let s:R:=↑a⁻¹
  let p:R:=↑a
  have ps:p*s=1:=Units.mul_inv a
  have sp:s*p=1:=Units.inv_mul a
  let inv:=transform s (-s*b) (-s^2*u) (s^2*u*b-s*d)
  have li:inv.comp (transform p b u d)=RingHom.id _ := by
    dsimp only [inv];rw [comp,ps]
    have db:p*(-s*b)+b=0:=by linear_combination -b*ps
    have uv:p*(-s^2*u)+u*s=0:=by linear_combination -(s*u)*ps
    have dt:p*(s^2*u*b-s*d)+u*(-s*b)+d=0:=by linear_combination (s*u*b-d)*ps
    rw [db,uv,dt,identity]
  have ri:(transform p b u d).comp inv=RingHom.id _ := by
    dsimp only [inv];rw [comp,sp]
    have db:s*b+-s*b=0:=by ring
    have uv:s*u+-s^2*u*p=0:=by linear_combination -(s*u)*sp
    have dt:s*d+-s^2*u*b+(s^2*u*b-s*d)=0:=by ring
    rw [db,uv,dt,identity]
  exact ⟨(show Function.LeftInverse inv (transform p b u d) from RingHom.congr_fun li).injective,
    (show Function.RightInverse inv (transform p b u d) from RingHom.congr_fun ri).surjective⟩

theorem maps {S:Type*} [CommRing S] (f:R→+*S) (a b u d:R) :
    (doubleMap f).comp (transform a b u d)=
    (transform (f a) (f b) (f u) (f d)).comp (doubleMap f) := by
  have c (v:R):doubleMap f (jetConstant v)=jetConstant (f v):=by simp [doubleMap,jetConstant]
  have y:doubleMap f (yVar R)=yVar S:=by simp [doubleMap,yVar]
  have v:doubleMap f (vVar R)=vVar S:=by simp [doubleMap,vVar]
  apply ext
  · intro j;simp only [RingHom.comp_apply,onC,c]
  · simp only [RingHom.comp_apply,onY,y,map_add,map_mul,c]
  · simp only [RingHom.comp_apply,onV,v,y,map_add,map_mul,c,onV]

theorem comparison {S F:Type*} [IsDomain R] [CommRing S] [IsDomain S] [Field F]
    (inc:R→+*S) (inj:Function.Injective inc) (localizes:GlobalPrimitive.Clears inc)
    (gen:S→+*F) (faithful:Function.Injective gen) (clears:GlobalPrimitive.Clears gen)
    (a:Sˣ) (b u d:S) {P Q:R[X][X]} (pp:Prime P) (qp:Prime Q) (pSlope:0<P.natDegree) (qSlope:0<Q.natDegree)
    (generic:Associated (doubleMap gen (transform (↑a:S) b u d (doubleMap inc P)))
      (doubleMap gen (doubleMap inc Q))) :
    ∃ c:S,IsUnit c ∧ transform (↑a:S) b u d (doubleMap inc P)=jetConstant c*doubleMap inc Q := by
  let φ:=doubleMap inc
  have ij:Function.Injective φ:=map_injective _ (map_injective _ inj)
  have cl:GlobalPrimitive.Clears φ:=GlobalPrimitive.lift_clear _ (GlobalPrimitive.lift_clear _ localizes)
  have degree (g:R[X][X]):(φ g).natDegree=g.natDegree:=natDegree_map_eq_of_injective (map_injective _ inj) _
  have pprime:=GlobalPrimitive.prime_image φ ij cl pp (fun unit=>pSlope.ne' ((degree P).symm.trans (natDegree_eq_zero_of_isUnit unit)))
  have qprime:=GlobalPrimitive.prime_image φ ij cl qp (fun unit=>qSlope.ne' ((degree Q).symm.trans (natDegree_eq_zero_of_isUnit unit)))
  let eqv:=RingEquiv.ofBijective (transform (↑a:S) b u d) (bijective a b u d)
  have ir:Irreducible (eqv (φ P)):=(MulEquiv.irreducible_iff eqv).mpr pprime.irreducible
  have pos:0<(φ Q).natDegree:=(degree Q) ▸ qSlope
  have divides:φ Q∣eqv (φ P):=GlobalPrimitive.descend_jet gen faithful clears qprime pos generic.symm.dvd
  obtain ⟨scalar,assoc⟩:=qprime.irreducible.associated_of_dvd ir divides
  obtain ⟨c,unit,id⟩:=GlobalPrimitive.unit_constant scalar.isUnit
  exact ⟨c,unit,assoc.symm.trans (id ▸ mul_comm _ _)⟩

end
end Research6966.RegularPhysicalChart

end Merged_R6966ProofRegularPhysicalChart

end Merged_R6966ProofRegularPhysicalChart

-- merged module R6966ProofPhysicalChartAtMark
section Merged_R6966ProofPhysicalChartAtMark

set_option Elab.async false

namespace Research6966.PhysicalChartAtMark
open Finset Polynomial
open K1_14 (L FX Seeds Jet)
open K1_14_1 (SeedPoly PoleData CRTLift poleProduct rawBlock crtPolynomial)
open K1_14_1_2 (RegularRing regularSeeds specialize includeGeneric includeGeneric_injective localLift map_localLift specialize_localLift)
open PhysicalPrimitiveCoeffs (R phys rawCoeff)
open K1_14_1_4 (centerBase evalRaw)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 750000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

private abbrev B:=K1_14_3.SeedField
abbrev AtSeeds (t:Fin 2→L) := (RegularRing t)[X]

instance (t:Fin 2→L) : IsDomain (RegularRing t) :=
  (includeGeneric_injective t).isDomain (includeGeneric t)

def embed (t:Fin 2→L) : R→+*AtSeeds t := mapRingHom (algebraMap SeedPoly (RegularRing t))
def liftGeneric (t:Fin 2→L) : AtSeeds t→+*K1_14_1.SeedField[X] := mapRingHom (includeGeneric t)
def atSeeds (t:Fin 2→L) : AtSeeds t→+*L[X] := mapRingHom (specialize t)
def H {h} (D:PoleData h) (t:Fin 2→L) : AtSeeds t := embed t (phys (poleProduct D))

theorem generic_comp (t:Fin 2→L) : (liftGeneric t).comp (embed t)=rawCoeff := by
  have base:(includeGeneric t).comp (algebraMap SeedPoly (RegularRing t))=algebraMap SeedPoly K1_14_1.SeedField :=
    IsLocalization.lift_comp _
  apply RingHom.ext
  intro P
  change (P.map _).map _=P.map _
  rw [Polynomial.map_map,base]

theorem actual_comp (t:Fin 2→L) : (atSeeds t).comp (embed t)=mapRingHom (MvPolynomial.eval t) := by
  have base:(specialize t).comp (algebraMap SeedPoly (RegularRing t))=MvPolynomial.eval t:=IsLocalization.lift_comp _
  apply RingHom.ext
  intro P
  change (P.map _).map _=P.map _
  rw [Polynomial.map_map,base]

theorem generic_H {h} (D:PoleData h) (t:Fin 2→L) : liftGeneric t (H D t)=rawBlock D := by
  rw [H,←RingHom.comp_apply,generic_comp]
  change ((poleProduct D).map MvPolynomial.C).map _=_
  rw [Polynomial.map_map];rfl

theorem actual_H {h} (D:PoleData h) (t:Fin 2→L) : atSeeds t (H D t)=poleProduct D := by
  rw [H,←RingHom.comp_apply,actual_comp]
  change ((poleProduct D).map MvPolynomial.C).map (MvPolynomial.eval t)=_
  have eq:(MvPolynomial.eval t).comp (MvPolynomial.C:L→+*SeedPoly)=RingHom.id L:=RingHom.ext (fun _=>MvPolynomial.eval_C _)
  rw [Polynomial.map_map,eq,Polynomial.map_id]

theorem Hnz {h} (D:PoleData h) (t:Fin 2→L) : H D t≠0 := by
  intro z
  have n:= (K1_14_1_4.rawBlock_monic D).ne_zero
  exact n ((generic_H D t).symm.trans (z ▸ map_zero _))

abbrev Chart {h} (D:PoleData h) (t:Fin 2→L) := Localization.Away (H D t)
def into {h} (D:PoleData h) (t:Fin 2→L) : R→+*Chart D t:=(algebraMap (AtSeeds t) (Chart D t)).comp (embed t)
def direct : R→+*B:=(algebraMap Seeds B).comp centerBase

theorem direct_eq : evalRaw.comp rawCoeff=direct := K1_14_1_4.evalRaw_generic
theorem direct_injective : Function.Injective direct :=
  (IsFractionRing.injective Seeds B).comp PadeRawField.center_injective

private theorem regular_H {h} (D:PoleData h) (t:Fin 2→L) :
    Submonoid.powers (H D t)≤nonZeroDivisors (AtSeeds t) := by
  intro x hx
  obtain ⟨n,rfl⟩:=hx
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (Hnz D t))

instance {h} (D:PoleData h) (t:Fin 2→L) : IsDomain (Chart D t) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (Chart D t) (regular_H D t)

private def toBase (t:Fin 2→L) : AtSeeds t→+*B:=evalRaw.comp (liftGeneric t)
private theorem toBase_inj (t:Fin 2→L) : Function.Injective (toBase t) :=
  PadeRawField.eval_injective.comp (map_injective _ (includeGeneric_injective t))

def genericMap {h} (D:PoleData h) (t:Fin 2→L) : Chart D t→+*B :=
  IsLocalization.Away.lift (H D t) (g:=toBase t)
    (((map_ne_zero_iff _ (toBase_inj t)).mpr (Hnz D t)).isUnit)

theorem generic_atBase {h} (D:PoleData h) (t:Fin 2→L) (x:AtSeeds t) :
    genericMap D t (algebraMap _ _ x)=toBase t x := IsLocalization.Away.lift_eq _ _ _

theorem generic_atSource {h} (D:PoleData h) (t:Fin 2→L) :
    (genericMap D t).comp (into D t)=direct := by
  apply RingHom.ext
  intro x
  change genericMap D t (algebraMap _ _ (embed t x))=_
  rw [generic_atBase]
  exact (RingHom.congr_fun (congrArg (fun g=>evalRaw.comp g) (generic_comp t)) x).trans (RingHom.congr_fun direct_eq x)

theorem into_injective {h} (D:PoleData h) (t:Fin 2→L) : Function.Injective (into D t) := by
  intro x y id
  exact direct_injective ((RingHom.congr_fun (generic_atSource D t) x).symm.trans
    ((congrArg (genericMap D t) id).trans (RingHom.congr_fun (generic_atSource D t) y)))

theorem generic_injective {h} (D:PoleData h) (t:Fin 2→L) : Function.Injective (genericMap D t) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (H D t)) _).mpr
  intro x y
  rw [generic_atBase,generic_atBase,(toBase_inj t).eq_iff,
    (IsLocalization.injective (Chart D t) (regular_H D t)).eq_iff]

theorem into_clears {h} (D:PoleData h) (t:Fin 2→L) : GlobalPrimitive.Clears (into D t) :=
  GlobalPrimitive.clear_comp _ _ (GlobalPrimitive.lift_clear _ (GlobalPrimitive.clear_localization (regularSeeds t)))
    (GlobalPrimitive.clear_localization (Submonoid.powers (H D t)))

theorem generic_clears {h} (D:PoleData h) (t:Fin 2→L) : GlobalPrimitive.Clears (genericMap D t) := by
  have all:GlobalPrimitive.Clears direct:=GlobalPrimitive.clear_comp _ _ PhysicalPrimitiveCoeffs.native_clears
    (GlobalPrimitive.clear_localization (nonZeroDivisors Seeds))
  intro x
  obtain ⟨a,b,unit,id⟩:=all x
  refine ⟨into D t a,into D t b,?_,?_⟩
  · exact (RingHom.congr_fun (generic_atSource D t) b) ▸ unit
  · exact (RingHom.congr_fun (generic_atSource D t) a).trans
      (id.trans (congrArg (·*x) (RingHom.congr_fun (generic_atSource D t) b).symm))

/-- The same localized chart specializes at every regular code node. -/
def atNode {h} (D:PoleData h) (t:Fin 2→L) (x:L) (nx:(poleProduct D).eval x≠0) : Chart D t→+*L :=
  IsLocalization.Away.lift (H D t) (g:=(evalRingHom x).comp (atSeeds t)) (by
    change IsUnit ((atSeeds t (H D t)).eval x);rw [actual_H];exact nx.isUnit)

/-- It also specializes to the entire rational physical line of each mark. -/
def atLine {h} (D:PoleData h) (t:Fin 2→L) : Chart D t→+*FX :=
  IsLocalization.Away.lift (H D t) (g:=(algebraMap L[X] FX).comp (atSeeds t)) (by
    change IsUnit (algebraMap L[X] FX (atSeeds t (H D t)))
    rw [actual_H]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective L[X] FX)).mpr ((D.monic 0).mul (D.monic 1)).ne_zero).isUnit)

end
end Research6966.PhysicalChartAtMark

end Merged_R6966ProofPhysicalChartAtMark

end ZMerged_R6966ProofPhysicalChartAtMark

end Merged_R6966ProofPhysicalChartAtMark
