import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceFourth6407
import ProximityPrize.SubmissionBinaryLower.GroupOfReceiverPencil6411
import Mathlib.LinearAlgebra.Lagrange
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionInfinity6434
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407

-- Source unit ReceiverSecantFoundation6411.lean
section UnitOfReceiverSecantFoundation6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem fourth_add (a b:K) : (a+b)^4 = a^4+b^4 := by
  rw [show (4:ℕ)=2*2 by decide, pow_mul, add_pow_char _ _ 2, add_pow_char _ _ 2,
    ← pow_mul, ← pow_mul]

private theorem term_bound (l:K) (c a b : K[X]) (hc:c.natDegree≤4564426)
    (ha:a.natDegree≤370126) (hb:b.natDegree≤370126) : (C l*c*a*b).natDegree≤5304678 := by
  have t := natDegree_mul_le (p:=C l*c*a) (q:=b)
  have u := natDegree_mul_le (p:=C l*c) (q:=a)
  have v := natDegree_C_mul_le l c
  omega

private theorem determinant_zero (A B C₀ a b c : K[X]) (l m n : K)
    (degA : A.natDegree≤4564426) (degB : B.natDegree≤4564426) (degC : C₀.natDegree≤4564426)
    (dega:a.natDegree≤370126) (degb:b.natDegree≤370126) (degc:c.natDegree≤370126)
    (T : Finset I) (many:5304678<3*T.card)
    (atSite:∀ i∈T, ∃ y₀ y₁ y₂:K,
      (X-C (BinaryIRSProfile.domain i))^3 ∣ A+a*C y₀ ∧
      (X-C (BinaryIRSProfile.domain i))^3 ∣ B+b*C y₁ ∧
      (X-C (BinaryIRSProfile.domain i))^3 ∣ C₀+c*C y₂ ∧ l*y₀+m*y₁+n*y₂=0) :
    C l*A*b*c+C m*B*c*a+C n*C₀*a*b=0 := by
  let Q := C l*A*b*c+C m*B*c*a+C n*C₀*a*b
  have deg : Q.natDegree≤5304678 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (term_bound l A b c degA degb degc) (term_bound m B c a degB degc dega)))
        (term_bound n C₀ a b degC dega degb))
  have van (i:I) (hi:i∈T) : (X-C (BinaryIRSProfile.domain i))^3 ∣ Q := by
    obtain ⟨u,v,w,du,dv,dw,zero⟩ := atSite i hi
    have z := congrArg (fun k : K => (C k : K[X])) zero
    simp only [map_add,map_mul,map_zero] at z
    have total := dvd_add (dvd_add (dvd_mul_of_dvd_left du (C l*b*c))
      (dvd_mul_of_dvd_left dv (C m*c*a))) (dvd_mul_of_dvd_left dw (C n*a*b))
    have same : (A+a*C u)*(C l*b*c)+(B+b*C v)*(C m*c*a)+(C₀+c*C w)*(C n*a*b)=Q := by
      dsimp [Q]
      linear_combination a*b*c*z
    rwa [same] at total
  by_contra bad
  change Q≠0 at bad
  have h := sum_ord_le_natDegree_of_dvd T BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    Q bad (fun _ => 3) van
  have exactCount : T.card*3 ≤ Q.natDegree := by simpa using h
  omega

private theorem source_degrees (D : KerD45Data) (hi : D.W_F≤5613000) :
    (D.gj 0).natDegree≤4564426 ∧ (D.gj 2).natDegree≤370126 := by
  have c:=D.natDegree_gj_le 0
  have a:=D.natDegree_gj_le 2
  change (D.gj 0).natDegree≤ D.W_F+1-1048575 at c
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at a
  omega

private theorem high_count {A : Type*} [DecidableEq A] (T : Finset A) (k : A→ℕ) :
    (T.filter fun i => 2≤ k i).card=(T.filter fun i => k i=2).card+(T.filter fun i => 3≤ k i).card := by
  rw [←Finset.card_union_of_disjoint (s:=T.filter fun i => k i=2)
    (t:=T.filter fun i => 3≤ k i)]
  · apply congrArg Finset.card
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i∈T <;> simp only [hi,false_and,true_and,or_self] <;> omega
  · apply Finset.disjoint_left.mpr
    intro i x y
    have a := (Finset.mem_filter.mp x).2
    have b := (Finset.mem_filter.mp y).2
    omega

private theorem local_cube {D : KerD45Data} (mid : D.gj 1=0) (i : I) (hi : 2≤ D.k i) :
    (X-C (BinaryIRSProfile.domain i))^3 ∣ D.gj 0+D.gj 2*C ((D.y i)^4) := by
  have h := native_receiver_power D mid i
  rw [add_comm,←map_pow] at h
  exact (pow_dvd_pow _ (by omega : 3≤2*D.k i-1)).trans h

/-- Three evaluations of a zero-middle native family share one affine pencil after raising the seed to the fourth power. -/
theorem zero_middle_seed_secant6411 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z₀ z₁ z₂ : K} {P₀ P₁ P₂ : K[X]} {A₀ A₁ A₂ : Finset I}
    (d₀ : NativeAt f z₀ P₀ A₀) (d₁ : NativeAt f z₁ P₁ A₁) (d₂ : NativeAt f z₂ P₂ A₂)
    (low : LowRepresentative d₀) (geom : B6407SmallGateOrdinary.Geometry f)
    (clean : MiddleStable f z₀) (mid : d₀.D.gj 1=0) :
    C ((z₁^q)^4-(z₂^q)^4)*d₀.D.gj 0*d₁.D.gj 2*d₂.D.gj 2+
    C ((z₂^q)^4-(z₀^q)^4)*d₁.D.gj 0*d₂.D.gj 2*d₀.D.gj 2+
    C ((z₀^q)^4-(z₁^q)^4)*d₂.D.gj 0*d₀.D.gj 2*d₁.D.gj 2=0 := by
  classical
  let T := (Finset.univ : Finset I).filter fun i => 2≤ d₀.D.k i
  have card : T.card=d₀.D.n2+d₀.D.n3 := by
    unfold T KerD45Data.n2 KerD45Data.n3
    exact high_count Finset.univ d₀.D.k
  have plane := (native_representative_beta_gates d₀ low geom).2
  change d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<471100 at plane
  have part := d₀.D.n_sum_eq_N
  change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
  have lo := d₀.D.hWF_lo
  change 5242875≤ d₀.D.W_F+1 at lo
  have many : 5304678<3*T.card := by omega
  have hz := d₀.generic_middle_zero clean mid
  have m₁ : d₁.D.gj 1=0 := by rw [d₁.middle_specialization,hz,Polynomial.map_zero]
  have m₂ : d₂.D.gj 1=0 := by rw [d₂.middle_specialization,hz,Polynomial.map_zero]
  have b₀ := source_degrees d₀.D low.degreeHi
  have cap : f.WF≤5613000 := d₀.weight ▸ low.degreeHi
  have b₁ := source_degrees d₁.D (d₁.weight.trans_le cap)
  have b₂ := source_degrees d₂.D (d₂.weight.trans_le cap)
  apply determinant_zero _ _ _ _ _ _ _ _ _ b₀.1 b₁.1 b₂.1 b₀.2 b₁.2 b₂.2 T many
  intro i hi
  have h₀ : 2≤ d₀.D.k i := (Finset.mem_filter.mp hi).2
  have h₁ : 2≤ d₁.D.k i := by rw [d₁.orders,←d₀.orders]; exact h₀
  have h₂ : 2≤ d₂.D.k i := by rw [d₂.orders,←d₀.orders]; exact h₀
  refine ⟨(d₀.D.y i)^4,(d₁.D.y i)^4,(d₂.D.y i)^4,local_cube mid i h₀,
    local_cube m₁ i h₁,local_cube m₂ i h₂,?_⟩
  rw [d₀.received,d₁.received,d₂.received]
  simp only [fourth_add,mul_pow]
  ring

#print axioms zero_middle_seed_secant6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverSecantFoundation6411

-- Source unit ReceiverDerivativeFoundation6411.lean
section UnitOfReceiverDerivativeFoundation6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem cube_flat (a κ J : K[X]) :
    L κ (a^3*J)=a*op a κ J := by
  unfold L op
  rw [show a^3=a^2*a by ring]
  simp only [hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
  ring

/-- The Hasse equation of the native unshifted quartic gives a true rational interpolation of
    the full positive-order received word. Its numerator fourth power is determined by the spatial derivative. -/
theorem zero_middle_unshifted_receiver6411 (D : KerD45Data) (mid : D.gj 1=0)
    (κ : K[X]) (kd : κ.natDegree≤0) (mh : hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (kill : op (D.gj 2) κ (Ndom*D.gj 0)=0) : ∃ B : K[X],
    C (Ndom.coeff 1)*B^4=((D.gj 2)^3*(Ndom*D.gj 0)).derivative ∧
    (∀ i:I, 1≤ D.k i → B.eval (BinaryIRSProfile.domain i)=
      (D.gj 2).eval (BinaryIRSProfile.domain i)*D.y i) ∧
    4*B.natDegree≤3*(D.gj 2).natDegree+Ndom.natDegree+(D.gj 0).natDegree := by
  obtain ⟨md,μn,_⟩ := locator_structure
  let a := D.gj 2
  let c := D.gj 0
  let Q := a^3*(Ndom*c)
  have flat : L κ Q=0 := by change L κ (a^3*(Ndom*c))=0; rw [cube_flat,show op a κ (Ndom*c)=0 from kill,mul_zero]
  obtain ⟨A,B,parts⟩ := polynomial_fourth_components Q Ndom κ _ μn md
    (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh flat
  have der := congrArg Polynomial.derivative parts
  simp only [derivative_add,derivative_mul,derivative_fourth,md,zero_add,mul_zero,add_zero] at der
  refine ⟨B,der.symm,?_,?_⟩
  · intro i hi
    let x := BinaryIRSProfile.domain i
    have dv := native_receiver_power D mid i
    have vd := (pow_dvd_pow (X-C x) (by omega : 1≤2*D.k i-1)).trans dv
    rw [pow_one] at vd
    have zero := dvd_iff_isRoot.mp vd
    have receiver : a.eval x*(D.y i)^4+c.eval x=0 := by
      simpa only [IsRoot,a,c,eval_add,eval_mul,eval_pow,eval_C] using zero
    have mz : Ndom.eval x=0 := locator_root i
    have val := congrArg (fun p:K[X] => p.eval x) der
    simp only [Q,derivative_mul,md,eval_add,eval_mul,eval_pow,eval_C,mz,zero_mul,
      mul_zero,add_zero,zero_add] at val
    apply (iterateFrobenius_inj K 2 2)
    change (B.eval x)^4=(a.eval x*D.y i)^4
    rw [mul_pow]
    apply mul_left_cancel₀ μn
    have cz : c.eval x = a.eval x*(D.y i)^4 := by
      linear_combination receiver - CharTwo.add_self_eq_zero (a.eval x*(D.y i)^4)
    rw [cz] at val
    linear_combination -val
  · have bd := natDegree_derivative_le Q
    have qd := natDegree_mul_le (p:=a^3) (q:=Ndom*c)
    have cd := natDegree_mul_le (p:=Ndom) (q:=c)
    have eq := congrArg natDegree der
    rw [natDegree_C_mul μn,natDegree_pow] at eq
    rw [natDegree_pow] at qd
    change 4*B.natDegree≤3*a.natDegree+Ndom.natDegree+c.natDegree
    change Q.natDegree≤3*a.natDegree+(Ndom*c).natDegree at qd
    omega

#print axioms zero_middle_unshifted_receiver6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverDerivativeFoundation6411

-- Source unit NativeReceiverPencil6411.lean
section UnitOfNativeReceiverPencil6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411

private lemma q_injective (q:ℕ) (hq:q=1 ∨ q=2) : Function.Injective (fun z:K => z^q) := by
  rcases hq with rfl|rfl
  · intro z w h; simpa using h
  · exact frobenius_inj K 2

private theorem countHigh {A : Type*} [DecidableEq A] (T : Finset A) (k : A→ℕ) :
    (T.filter fun i => 2≤ k i).card=(T.filter fun i => k i=2).card+(T.filter fun i => 3≤ k i).card := by
  rw [←Finset.card_union_of_disjoint (s:=T.filter fun i => k i=2)
    (t:=T.filter fun i => 3≤ k i)]
  · apply congrArg Finset.card
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i∈T <;> simp only [hi,false_and,true_and,or_self] <;> omega
  · apply Finset.disjoint_left.mpr
    intro i x y
    have a := (Finset.mem_filter.mp x).2
    have b := (Finset.mem_filter.mp y).2
    omega

/-- Construct the actual rational receiver simultaneously for any retained seed of this factor. -/
theorem receiver_at_seed {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z z₀ : K} {p p₀ : K[X]} {A A₀ : Finset I} (d₀ : NativeAt f z₀ p₀ A₀)
    (low : LowRepresentative d₀) (geom : B6407SmallGateOrdinary.Geometry f)
    (clean : MiddleStable f z₀) (mid : d₀.D.gj 1=0) (d : NativeAt f z p A) :
    ∃ b : K[X], C (Ndom.coeff 1)*b^4=((d.D.gj 2)^3*(Ndom*d.D.gj 0)).derivative ∧
      (∀ i : I, 1≤ d.D.k i → b.eval (BinaryIRSProfile.domain i)=
        (d.D.gj 2).eval (BinaryIRSProfile.domain i)*d.D.y i) ∧
      4*b.natDegree≤3*(d.D.gj 2).natDegree+Ndom.natDegree+(d.D.gj 0).natDegree := by
  classical
  have m : d.D.gj 1=0 := by rw [d.middle_specialization,d₀.generic_middle_zero clean mid,Polynomial.map_zero]
  have cc : ((Finset.univ : Finset I).filter fun i=>2≤ d.D.k i).card=d₀.D.n2+d₀.D.n3 := by
    rw [d.orders,←d₀.orders]
    unfold KerD45Data.n2 KerD45Data.n3
    exact countHigh _ _
  have plane := (native_representative_beta_gates d₀ low geom).2
  change d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<471100 at plane
  have part := d₀.D.n_sum_eq_N
  change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
  have wf : d.D.W_F=d₀.D.W_F := d.weight.trans d₀.weight.symm
  have hmin := d.D.hWF_lo
  change 5242875≤ d.D.W_F+1 at hmin
  have load : 2*(d.D.W_F+1-5*wY)+2097152+(d.D.W_F+1-wY)<
      4*((Finset.univ : Finset I).filter fun i=>2≤ d.D.k i).card := by
    rw [cc]; change 2*(d.D.W_F+1-5*1048575)+2097152+(d.D.W_F+1-1048575)<_; omega
  obtain ⟨k,mh,kill⟩ := native_operator_zero d.D m load
  obtain ⟨κ,kd,krel⟩ := locator_operator_coefficient
  obtain ⟨md,μn,_⟩ := locator_structure
  have der : Ndom.derivative≠0 := by rw [md]; exact C_ne_zero.mpr μn
  have eq : k=κ := mul_right_cancel₀ der (mh.symm.trans krel)
  exact zero_middle_unshifted_receiver6411 d.D m k (by rw [eq]; exact kd) mh kill

/-- One reduced spatial denominator for all retained seeds, with its cube dividing each nonexceptional leading form. -/
theorem native_receiver_pencil_third6411 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)< S.card) :
    ∃ (recv : ↥S → K[X]) (d u v : L[X]) (E : Finset (↥S)), d≠0 ∧ 3*d.natDegree≤ f.WF-5242874 ∧ E.card≤ d.natDegree ∧
      (∀ (z:↥S) (i:I),1≤(native z.val z.property).D.k i →
         (recv z).eval (BinaryIRSProfile.domain i)=((native z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(native z.val z.property).D.y i) ∧
      (∀ z : ↥S,(u+C (jK (z.val^q))*v)*((native z.val z.property).D.gj 2).map jK=
          d*(recv z).map jK) ∧
      (∀ z : ↥S,z∉E → d^3∣((native z.val z.property).D.gj 2).map jK) := by
  classical
  let make (z:↥S) := receiver_at_seed (native z₀ h₀) low geom clean mid (native z.val z.property)
  let recv (z:↥S) := (make z).choose
  have recid (z:↥S) : C (Ndom.coeff 1)*(recv z)^4 =
      (((native z.val z.property).D.gj 2)^3*(Ndom*(native z.val z.property).D.gj 0)).derivative :=
    (make z).choose_spec.1
  let t (z:K) := z^q
  let a (z:↥S) := (native z.val z.property).D.gj 2
  let c (z:↥S) := recv z
  let z0 : ↥S := ⟨z₀,h₀⟩
  let z1 : ↥S := ⟨z₁,h₁⟩
  let D := C (t z₁-t z₀)*a z0*a z1
  let U := C (t z₁)*c z0*a z1-C (t z₀)*c z1*a z0
  let V := c z1*a z0-c z0*a z1
  let am (z:↥S) := (a z).map jK
  let cm (z:↥S) := (c z).map jK
  let tm (z:↥S) := jK (t z.val)
  have ti : Function.Injective t := q_injective q hq
  have tmj : Function.Injective tm := by
    intro z w h
    exact Subtype.ext (ti ((jK).injective h))
  have neq : t z₁-t z₀≠0 := sub_ne_zero.mpr (fun h => sep (ti h).symm)
  have anz (z:↥S) : a z≠0 := (native z.val z.property).D.g2_ne_zero
  have an (z:↥S) (_:z∈(Finset.univ:Finset (↥S))) : am z≠0 :=
    (Polynomial.map_ne_zero_iff (jK).injective).mpr (anz z)
  have bound0 (z:↥S) : (a z).natDegree≤ f.WF-5242874 := by
    have h := (native z.val z.property).D.natDegree_gj_le 2
    change (a z).natDegree≤(native z.val z.property).D.W_F+1-5242875 at h
    rw [(native z.val z.property).weight] at h
    have exactSub (n:ℕ) : n+1-5242875=n-5242874 := by omega
    exact (exactSub f.WF) ▸ h
  have bound (z:↥S) (_:z∈(Finset.univ:Finset (↥S))) : (am z).natDegree≤ f.WF-5242874 :=
    natDegree_map_le.trans (bound0 z)
  have dn : D≠0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr neq) (anz z0)) (anz z1)
  have size : (D.map jK).natDegree<(Finset.univ : Finset (↥S)).card := by
    have h := natDegree_mul_le (p:=C (t z₁-t z₀)*a z0) (q:=a z1)
    have h' := natDegree_C_mul_le (t z₁-t z₀) (a z0)
    have hb := bound0 z0
    have hc := bound0 z1
    rw [Finset.card_univ,Fintype.card_coe]
    apply lt_of_le_of_lt natDegree_map_le
    dsimp only [D]
    omega
  have ids (z:↥S) (_:z∈(Finset.univ:Finset (↥S))) :
      (U.map jK+C (tm z)*V.map jK)*am z=D.map jK*cm z := by
    have quart := zero_middle_seed_secant6411 (native z₀ h₀) (native z₁ h₁) (native z.val z.property)
      low geom clean mid
    have four (x y : K) : (x-y)^4=x^4-y^4 := by
      simpa using sub_pow_char_pow x y 2
    have mu: Ndom.coeff 1≠0:=locator_structure.2.1
    have raw := receiver_secant (a z0) (a z1) (a z) _ _ _ _ _ _ Ndom
      (t z₁-t z.val) (t z.val-t z₀) (t z₀-t z₁) (Ndom.coeff 1) mu
      (recid z0) (recid z1) (recid z) (by simpa only [four,t] using quart)
    change C (t z₁-t z.val)*c z0*a z1*a z + C (t z.val-t z₀)*c z1*a z*a z0 +
      C (t z₀-t z₁)*c z*a z0*a z1=0 at raw
    simp only [map_sub] at raw
    have rr : (U+C (t z.val)*V)*a z=D*c z := by
      dsimp only [D,U,V]
      rw [map_sub]
      linear_combination raw
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,am,cm,tm] using
      congrArg (Polynomial.map jK) rr
  obtain ⟨d,u,v,E,dn',cap,_,exc,rep,good⟩ := seed_pencil_primitive_cap6411 Finset.univ tm tmj
    (D.map jK) (U.map jK) (V.map jK) ((Polynomial.map_ne_zero_iff (jK).injective).mpr dn)
    (f.WF-5242874) size am cm an bound ids
  have midata (z:↥S):C (jK (Ndom.coeff 1))*(cm z)^4 =
      ((am z)^3*(Ndom.map jK*((native z.val z.property).D.gj 0).map jK)).derivative := by
    have hm := congrArg (fun p:K[X] => p.map jK) (recid z)
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, ←derivative_map] at hm
    exact hm
  have sq (z:↥S) (hz:z∉E):d^3∣am z :=
    coprime_den_cube (am z) (cm z) (u+C (tm z)*v) d _ _ (jK (Ndom.coeff 1))
      ((_root_.map_ne_zero jK).mpr locator_structure.2.1) (an z (Finset.mem_univ z)) (midata z)
      (good z (Finset.mem_univ z) hz).1 (good z (Finset.mem_univ z) hz).2
      (rep z (Finset.mem_univ z))
  have live : ∃ z : ↥S,z∉E := by
    by_contra! dead
    have h : (Finset.univ:Finset (↥S))⊆E := fun z _ => dead z
    have cnt := Finset.card_le_card h
    rw [Finset.card_univ,Fintype.card_coe] at cnt
    omega
  obtain ⟨z,hz⟩ := live
  have boundSq := natDegree_le_of_dvd (sq z hz) (an z (Finset.mem_univ z))
  rw [natDegree_pow] at boundSq
  refine ⟨recv,d,u,v,E,dn',boundSq.trans (bound z (Finset.mem_univ z)),exc,?_,?_,sq⟩
  · intro label; exact (make label).choose_spec.2.1
  · intro label; exact rep label (Finset.mem_univ _)

#print axioms receiver_at_seed
#print axioms native_receiver_pencil_third6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeReceiverPencil6411

-- Source unit ReceiverGlobal6411.lean
section UnitOfReceiverGlobal6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
variable {F T : Type*} [Field F] [Field T]

/-- A common X-divisor observed on enough labels persists at every label, including exceptional labels. -/
theorem divisor_interpolate (ι : F →+* T) (A : F[X][X]) (g : T[X]) (s : Finset F)
    (short : ∀ n : ℕ, (A.coeff n).natDegree< s.card)
    (good : ∀ z∈s, g ∣ (A.map (evalRingHom z)).map ι) (t : F) :
    g ∣ (A.map (evalRingHom t)).map ι := by
  classical
  have interp (n:ℕ) := Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff n)
    (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short n))
  have e : (A.map (evalRingHom t)).map ι =
      ∑ z∈s,C (ι ((Lagrange.basis s id z).eval t))*(A.map (evalRingHom z)).map ι := by
    ext n
    have h := congrArg (fun p:F[X] => ι (p.eval t)) (interp n)
    simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,map_sum,map_mul,id_eq] at h
    simp only [Polynomial.coeff_map,Polynomial.coe_evalRingHom,finsetSum_coeff,coeff_C_mul]
    simpa only [mul_comm] using h
  rw [e]
  apply Finset.dvd_sum
  intro z hz
  exact dvd_mul_of_dvd_right (good z hz) _

/-- A cubical divisor excludes two copies from the degree available to the logarithmic denominator. -/
theorem cubic_den_log_budget [CharP F 2] [CharP T 2] (ι : F →+* T) (a : F[X])
    (an : a≠0) (d : T[X]) (cube : d^3∣a.map ι) :
    2*d.natDegree+(B6407ScaledShearPullback.denominator a).natDegree ≤ a.natDegree := by
  let g := EuclideanDomain.gcd a a.derivative
  have ag : g ∣ a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g≠0 := fun eg => an (by simpa [eg] using ag)
  have τn := (B6407ScaledShearPullback.denominator_nonzero_and_relation a an).1
  have dg : g*B6407ScaledShearPullback.denominator a=a := EuclideanDomain.mul_div_cancel' gn ag
  obtain ⟨r,div⟩ := cube
  have qa : d^2 ∣ a.map ι := ⟨d*r,by rw [div]; ring⟩
  have qd : d^2 ∣ (a.map ι).derivative := by
    rw [div,derivative_mul,derivative_pow]
    exact ⟨C (3:T)*d.derivative*r+d*r.derivative,by ring⟩
  have e := congrArg (Polynomial.map ι) (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
  simp only [Polynomial.map_add, Polynomial.map_mul, ←derivative_map] at e
  change g.map ι=_ at e
  have sq : d^2 ∣ g.map ι := by
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left qa _) (dvd_mul_of_dvd_left qd _)
  have bd := natDegree_le_of_dvd sq ((Polynomial.map_ne_zero_iff ι.injective).mpr gn)
  rw [natDegree_pow,natDegree_map] at bd
  have gs := congrArg natDegree dg
  rw [natDegree_mul gn τn] at gs
  omega

#print axioms divisor_interpolate
#print axioms cubic_den_log_budget
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end UnitOfReceiverGlobal6411

-- Source unit NativeReceiverGlobal6411.lean
section UnitOfNativeReceiverGlobal6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6402MixedDegree ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-- The common divisor persists through all exceptional and unseen labels. Each native logarithmic
degree and the fixed rational receiver denominator spend against the same leading degree. -/
theorem native_receiver_global6411 {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    (hq : q=1 ∨ q=2) (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (native : ∀ z∈S,NativeAt f z (P z) (Az z)) {z₀ z₁ : K} (h₀:z₀∈S) (h₁:z₁∈S)
    (sep : z₀≠z₁) (low : LowRepresentative (native z₀ h₀))
    (geom : B6407SmallGateOrdinary.Geometry f) (clean : MiddleStable f z₀)
    (mid : (native z₀ h₀).D.gj 1=0) (large : 2*(f.WF-5242874)< S.card)
    (many : mixed q f.F + (f.WF-5242874)/3 < S.card) :
    ∃ (recv : ↥S → K[X]) (d u v : L[X]), d≠0 ∧ 3*d.natDegree≤ f.WF-5242874 ∧
      (∀ (z:↥S) (i:I),1≤(native z.val z.property).D.k i →
         (recv z).eval (BinaryIRSProfile.domain i)=((native z.val z.property).D.gj 2).eval (BinaryIRSProfile.domain i)*(native z.val z.property).D.y i) ∧
      (∀ z : ↥S,(u+C (jK (z.val^q))*v)*((native z.val z.property).D.gj 2).map jK=
          d*(recv z).map jK) ∧
      (∀ t : K, d^3∣((((f.F.coeff 1).coeff 4).map (evalRingHom t)).map jK)) ∧
      ∀ (t:K) (p:K[X]) (A:Finset I) (nt:NativeAt f t p A),
          2*d.natDegree + (B6407ScaledShearPullback.denominator (nt.D.gj 2)).natDegree ≤ (nt.D.gj 2).natDegree := by
  classical
  obtain ⟨b,d,u,v,E,dn,cap,exc,fit,rep,div⟩ :=
    native_receiver_pencil_third6411 hq S P Az native h₀ h₁ sep low geom clean mid large
  let G : Finset K := ((Finset.univ : Finset (↥S)) \ E).image Subtype.val
  have gcard : G.card=S.card-E.card := by
    rw [show G = ((Finset.univ : Finset (↥S)) \ E).image Subtype.val from rfl,
      Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_coe]
  have room : mixed q f.F< G.card := by rw [gcard]; omega
  have good (z:K) (hz:z∈G) :
      d^3 ∣ ((((f.F.coeff 1).coeff 4).map (evalRingHom z)).map jK) := by
    obtain ⟨s,hs,rs⟩ := Finset.mem_image.mp hz
    subst z
    rw [←(native s.val s.property).leading_specialization]
    exact div s (Finset.mem_sdiff.mp hs).2
  have allDiv (z:K) := divisor_interpolate jK ((f.F.coeff 1).coeff 4) (d^3) G
    (fun n => (coefficient_mixed_height f.F q _ 1 4 n le_rfl).trans_lt room) good z
  refine ⟨b,d,u,v,dn,cap,fit,rep,allDiv,?_⟩
  intro t p A nt
  apply cubic_den_log_budget jK (nt.D.gj 2) nt.D.g2_ne_zero
  rw [nt.leading_specialization]
  exact allDiv t

#print axioms native_receiver_global6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeReceiverGlobal6411

-- Source unit ReceiverExteriorJets6411.lean
section UnitOfReceiverExteriorJets6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {K : Type*} [CommRing K]
local notation "B" => K[X][X]
local notation (priority := high) "Y" => (Polynomial.X : B)

/-- Maximum ordinate degree of each spatial coefficient in coordinates centered at a fixed root. -/
def JetCap (p : B) (n : ℕ) : Prop := ∀ (i j:ℕ), n + 4*i< j → (p.coeff j).coeff i=0

theorem jet_add {p q : B} {n : ℕ} (hp : JetCap p n) (hq : JetCap q n) : JetCap (p+q) n := by
  intro i j e; simp only [coeff_add,hp i j e,hq i j e,zero_add]

theorem jet_mul {p q : B} {m n : ℕ} (hp : JetCap p m) (hq : JetCap q n) : JetCap (p*q) (m + n) := by
  intro i j e
  rw [coeff_mul,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro ab hab
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hxy
  have eq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases h : m + 4*xy.1< ab.1
  · rw [hp _ _ h,zero_mul]
  · rw [hq _ _ (by omega),mul_zero]

theorem jet_pow {p : B} {n : ℕ} (hp : JetCap p n) (k:ℕ) : JetCap (p^k) (k*n) := by
  induction k with
  | zero =>
    intro i j hj
    have pos : j≠0 := by omega
    have e : (1:B).coeff j=0 := coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero pos)
    rw [pow_zero,e,coeff_zero]
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact jet_mul ih hp

theorem jet_mono {p : B} {m n:ℕ} (hp : JetCap p m) (h:m ≤ n) : JetCap p n := by
  intro i j e; exact hp _ _ (by omega)

theorem jet_constant (p:K[X]) : JetCap (C p) 0 := by
  intro i j h
  have e:j≠0:=by omega
  simp [coeff_C,e]

theorem jet_Y : JetCap (Y : B) 1 := by
  intro i j h
  have e:j≠1:=by omega
  simp [coeff_X,Ne.symm e]

/-- A degree drop in just the constant spatial layer bounds all higher Taylor layers. -/
theorem jet_band (p : B) (m:ℕ) (upper : p.natDegree ≤ m + 4)
    (first : ∀ j,m < j → (p.coeff j).coeff 0=0) : JetCap p m := by
  intro i j e
  by_cases z:i=0
  · subst i; exact first j (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (upper.trans_lt (by omega)),coeff_zero]

/-- The native linear shear produces this homogeneous resolved block. Both algebraic order
and the ordinate cap are explicit, independent of the number of exterior points. -/
theorem jet_scored_block (A B₁ lin : B) (c : K[X]) (J s d e k : ℕ)
    (free : JetCap A 4) (slope : JetCap B₁ 0) (shear : JetCap lin 1)
    (edge : e = d - J) (grade : d ≤ J + s) (kr : k + e ≤ s) (kn : k + e ≤ d) :
    JetCap (C c*lin^e*A^k*B₁^(s-e-k)*(Y : B)^(d-e-k)) (J+3*s) := by
  have h := jet_mul (jet_mul (jet_mul (jet_mul (jet_constant c) (jet_pow shear e))
    (jet_pow free k)) (jet_pow slope (s-e-k))) (jet_pow jet_Y (d-e-k))
  apply jet_mono h
  simp only [zero_add,Nat.mul_one,Nat.mul_zero,add_zero]
  omega

/-- Generic exterior slope and free forms, specialized at the centre, and their homogeneous shear.
All bounds are on actual coefficients of arbitrary spatial degree. -/
theorem native_jet_inputs (A B₁ : B) (den dd : K[X])
    (Amax:A.natDegree ≤ 5) (Bmax:B₁.natDegree ≤ 4) (den0 : den.coeff 0=0)
    (A0 : ∀ j,4< j → (A.coeff j).coeff 0=0) (B0 : ∀ j,0< j → (B₁.coeff j).coeff 0=0) :
    JetCap A 4 ∧ JetCap B₁ 0 ∧ JetCap (C den*A+C dd*Y*B₁) 1 := by
  have capA := jet_band A 4 (Amax.trans (by decide)) A0
  have capB := jet_band B₁ 0 (by simpa using Bmax) B0
  refine ⟨capA,capB,?_⟩
  apply jet_add
  · apply jet_band _ 1 ((natDegree_C_mul_le _ _).trans Amax)
    intro j hj
    rw [coeff_C_mul,mul_coeff_zero,den0,zero_mul]
  · have h := jet_mul (jet_mul (jet_constant dd) jet_Y) capB
    simpa using h

#print axioms jet_scored_block
#print axioms native_jet_inputs
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
end UnitOfReceiverExteriorJets6411

-- Source unit ReceiverGradedJets6411.lean
section UnitOfReceiverGradedJets6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
open B6402SeedCoordinates B6401ResLineOrd B6407HomogeneousShear B6407GradedShear B6402QuotientSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
local notation (priority := high) "X" => Polynomial.X

theorem jet_sum {K ι : Type*} [CommRing K] (s:Finset ι) (p:ι→ K[X][X]) (n:ℕ)
    (h:∀ a∈s,JetCap (p a) n) : JetCap (∑ a∈s,p a) n := by
  intro i j b
  rw [finsetSum_coeff,finsetSum_coeff]
  exact Finset.sum_eq_zero (fun a ha => h a ha i j b)

private theorem padded_mul {R : Type*} [CommRing R] (F G H:R[X]) (n m:ℕ)
    (hn:G.natDegree ≤ n) (hm:H.natDegree ≤ m) (hf:F.natDegree ≤ 1) :
    resultant F (G*H) 1 (n+m)=resultant F G 1 n*resultant F H 1 m := by
  let g:=G.natDegree
  let h:=H.natDegree
  have nr : n=g+(n-g) := by dsimp only [g];omega
  have mr : m=h+(m-h) := by dsimp only [h];omega
  have lhs : n+m=(g+h)+((n-g)+(m-h)) := by dsimp only [g,h];omega
  have mul := resultant_mul_right F G H 1 hf
  rw [lhs,resultant_add_right_deg _ _ _ _ _ (natDegree_mul_le),mul]
  rw [nr,resultant_add_right_deg _ _ _ _ _ (by rfl : G.natDegree ≤ g)]
  rw [mr,resultant_add_right_deg _ _ _ _ _ (by rfl : H.natDegree ≤ h)]
  simp only [←nr,←mr,pow_add]
  ring

private theorem padded_pow {R : Type*} [CommRing R] (F H:R[X]) (n:ℕ)
    (hH:H.natDegree ≤ 1) (hf:F.natDegree ≤ 1) :
    resultant F (H^n) 1 n=(resultant F H 1 1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,padded_mul F (H^n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
      ih,pow_succ]

private theorem diagonal_coeff {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ) (h:Homogeneous d G) :
    G.coeff k=C ((G.coeff k).coeff (d-k))*X^(d-k) := by
  rw [C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro j
  by_cases e:j=d-k
  · subst j; simp
  · rw [coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm e),h _ _ (by omega)]

private theorem diagonal_vanish {R:Type*} [CommRing R] (G:R[X][X]) (d k:ℕ)
    (h:Homogeneous d G) (dk:d< k) : G.coeff k=0 := by
  apply Polynomial.ext
  intro j
  rw [h _ _ (by omega),coeff_zero]

private theorem mapped_homogeneous {R B:Type*} [CommRing R] [CommRing B] (φ:R→+*B)
    (G:R[X][X]) (d:ℕ) (h:Homogeneous d G) : Homogeneous d (G.map (Polynomial.mapRingHom φ)) := by
  intro k j e
  simp only [coeff_map,Polynomial.coe_mapRingHom,h k j e,map_zero]

private theorem res_mapped_shear {K:Type*} [CommRing K] [CharP K 2] (F:K[X][X][X])
    (a b:K[X]) : resultant F (nativeLinear a b) 1 1=C a*F.coeff 0+C b*X*F.coeff 1 := by
  rw [resultant_deg1_char2]
  simp [Finset.sum_range_succ,nativeLinear,coeff_mul_X,add_comm]

/-- Evaluate any one grade of the actual shear basis in the chart around a fixed spatial centre. -/
theorem resolved_graded_jets6411 {K:Type*} [CommRing K] [CharP K 2]
    (F G : K[X][X][X]) (a b:K[X]) (J s d e:ℕ)
    (linear:F.natDegree ≤ 1) (gdeg:G.natDegree ≤ s-e) (graded:Homogeneous (d-e) G)
    (ee:e=d-J) (es:e ≤ s) (ds:d ≤ J+s)
    (free:JetCap (F.coeff 0) 4) (slope:JetCap (F.coeff 1) 0)
    (shear:JetCap (C a*F.coeff 0+C b*X*F.coeff 1) 1) :
    JetCap (resultant F (nativeLinear a b^e*G) 1 s) (J+3*s) := by
  classical
  let lin:=nativeLinear a b
  have ldeg : lin.natDegree ≤ 1 := by
    dsimp only [lin,nativeLinear]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · rw [natDegree_C]; decide
  have lp : (lin^e).natDegree ≤ e := (natDegree_pow_le_of_le e ldeg).trans (by simp)
  change JetCap (resultant F (lin^e*G) 1 s) _
  have h := padded_mul F (lin^e) G e (s-e) lp gdeg linear
  rw [Nat.add_sub_of_le es] at h
  rw [h,padded_pow F lin e ldeg linear,show resultant F lin 1 1=_ from res_mapped_shear F a b,
    resultant_deg1_char2,Finset.mul_sum]
  apply jet_sum
  intro k hk
  have ks : k ≤ s-e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases dk:k ≤ d-e
  · rw [diagonal_coeff G _ _ graded]
    have ej := jet_scored_block (F.coeff 0) (F.coeff 1) (C a*F.coeff 0+C b*X*F.coeff 1)
      ((G.coeff k).coeff (d-e-k)) J s d e k free slope shear ee ds (by omega) (by omega)
    convert ej using 1 <;> ring
  · rw [diagonal_vanish G _ _ graded (by omega),zero_mul,zero_mul,mul_zero]
    intro i j _;simp


private theorem mapped_line {R B:Type*} [CommRing R] [CommRing B] (φ:R→+*B) (a b:R) :
    (nativeLinear a b).map (Polynomial.mapRingHom φ)=nativeLinear (φ a) (φ b) := by
  simp only [nativeLinear,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Polynomial.coe_mapRingHom]

/-- The same bound for the entire graded source after an arbitrary spatial coordinate
homomorphism (in particular after Taylor expansion at a constant algebraic root). -/
theorem native_graded_jet_cap6411 {K F:Type*} [CommRing K] [CharP K 2] [Field F] [CharP F 2]
    (φ:F[X][X]→+*K[X]) (f:K[X][X][X]) (a:F[X][X]) (w W s q T J:ℕ) (hw:0< w)
    (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ F)
    (linear:f.natDegree ≤ 1) (free:JetCap (f.coeff 0) 4) (slope:JetCap (f.coeff 1) 0)
    (shear:JetCap (C (φ a)*f.coeff 0+C (φ a.derivative)*X*f.coeff 1) 1) :
    JetCap (resultant f ((gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J+3*s) := by
  classical
  let Ds:=Grades w W s q T J a.natDegree (seedDegree a)
  let r : Ds→ℕ:=fun d=>cut J d.val.val
  let B (d:Ds):=(gradedSlice a w W s q T J u d).map (Polynomial.mapRingHom φ)
  let H (d:Ds):=nativeLinear (φ a) (φ a.derivative)^(r d)*B d
  have term (d:Ds):JetCap (resultant f (H d) 1 s) (J+3*s) := by
    obtain ⟨_,sl,_,_⟩:= source_bounds hw
      (extend w (W-tax w a.natDegree J d.val.val) (s-cut J d.val.val) q
        (T-cut J d.val.val*(q+seedDegree a)) (d.val.val-cut J d.val.val) (fun i => u ⟨d,i⟩))
    have gr := diagonal_source hw (fun i => u ⟨d,i⟩)
    change Homogeneous (d.val.val-r d) (gradedSlice a w W s q T J u d) at gr
    change (gradedSlice a w W s q T J u d).natDegree ≤ s-r d at sl
    have rr := d.property.2.1
    change r d ≤ s at rr
    exact resolved_graded_jets6411 f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) linear
      (natDegree_map_le.trans sl) (mapped_homogeneous φ _ _ gr) rfl rr
      (by dsimp only [r,cut] at rr;omega) free slope shear
  have gs : (gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)=∑ d:Ds,H d := by
    change (∑ d:Ds,nativeLinear a a.derivative^(r d)*gradedSlice a w W s q T J u d).map _=_
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,mapped_line,H,B]
  rw [gs]
  have addRes : resultant f (∑ d:Ds,H d) 1 s=∑ d:Ds,resultant f (H d) 1 s := by
    simp only [resultant_deg1_char2,finsetSum_coeff,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [addRes]
  exact jet_sum _ _ _ (fun d _ => term d)

#print axioms native_graded_jet_cap6411
#print axioms resolved_graded_jets6411
end ProximityPrize.SubmissionBinaryLower.ReceiverExteriorJets6411
end UnitOfReceiverGradedJets6411

-- Source unit ReceiverGenericPole6411.lean
section UnitOfReceiverGenericPole6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

/-- Spatial divisibility at enough distinct labels over F descends to the polynomial family itself,
with the seed an indeterminate over L. -/
theorem generic_divisor_interpolate6411 {F L : Type*} [Field F] [Field L]
    (ι : F→+*L) (A : F[X][X]) (g : L[X]) (s : Finset F)
    (short : ∀ i : ℕ, (A.coeff i).natDegree< s.card)
    (good : ∀ z∈s,g ∣ (A.map (evalRingHom z)).map ι) :
    g.map (C : L→+*L[X]) ∣ A.map (Polynomial.mapRingHom ι) := by
  classical
  let B (z:F) := ((A.map (evalRingHom z)).map ι).map (C : L→+*L[X])
  let w (z:F) := (Lagrange.basis s id z).map ι
  have identity : A.map (Polynomial.mapRingHom ι) = ∑ z∈s, C (w z)*B z := by
    apply Polynomial.ext
    intro i
    have h := congrArg (Polynomial.map ι)
      (Lagrange.eq_interpolate (s:=s) (v:=id) (f:=A.coeff i)
        (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast short i)))
    simp only [Lagrange.interpolate_apply,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,id_eq] at h
    simp only [Polynomial.coeff_map,Polynomial.coe_mapRingHom,finsetSum_coeff,coeff_C_mul,
      B,w,Polynomial.coe_evalRingHom]
    simpa only [mul_comm] using h
  rw [identity]
  apply Finset.dvd_sum
  intro z hz
  exact dvd_mul_of_dvd_right (_root_.map_dvd (Polynomial.mapRingHom (C : L→+*L[X])) (good z hz)) _

/-- An odd unreduced multiplicity of a polynomial family forces every logarithmic denominator
satisfying the derivative relation to vanish at that spatial point. -/
theorem log_relation_at_odd6411 {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    (a d r : R[X]) (x:R) (m:ℕ) (odd:m%2=1)
    (ar:a=(X-C x)^m*r) (rx:r.eval x≠0)
    (relation:d*a.derivative=d.derivative*a) : d.eval x=0 := by
  have n : m=m-1+1:=by omega
  let t : R[X] := X-C x
  have dt : t.derivative=1 := by simp [t,derivative_sub]
  have tz : t.eval x=0:=by simp [t]
  have tn : t≠0:= X_sub_C_ne_zero x
  have cast : (m:R[X])=1 := by rw [CharP.cast_eq_mod _ 2,odd,Nat.cast_one]
  change a=t^m*r at ar
  have fact : t^m=t^(m-1)*t := by rw [←pow_succ];congr 1
  have da : a.derivative=t^(m-1)*(r+t*r.derivative) := by
    rw [ar,derivative_mul,derivative_pow,dt,mul_one,map_natCast,cast,one_mul,fact]
    ring
  rw [da,ar,fact] at relation
  have short : d*(r+t*r.derivative)=d.derivative*(t*r) := by
    apply mul_left_cancel₀ (pow_ne_zero (m-1) tn)
    linear_combination relation
  have e := congrArg (Polynomial.eval x) short
  simp only [eval_mul,eval_add,tz,zero_mul,add_zero,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_right rx

#print axioms generic_divisor_interpolate6411
#print axioms log_relation_at_odd6411
end ProximityPrize.SubmissionBinaryLower.ReceiverPencil6411
end UnitOfReceiverGenericPole6411

-- Source unit ReceiverExterior6411.lean
section UnitOfReceiverExterior6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6407ExteriorNative ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

/-- At a fixed cubic divisor of the slope leading form, the native syzygy makes both free
coefficients above degree one vanish modulo the square after clearing its spatial denominator. -/
theorem free_quartic_square_cost (D : KerD45Data) (S : KerD45Syzygy D) (mid : D.gj 1=0)
    (d : L[X]) (multi : d^3 ∣ (D.gj 2).map jK) :
    ∀ j : ℕ, 2≤ j → d^2∣(S.p.comp (X^2)).map jK*(D.f0.coeff j).map jK := by
  classical
  obtain ⟨e,ae⟩ := multi
  have ad : d^2∣((D.gj 2).map jK).derivative := by
    rw [ae,derivative_mul,derivative_pow]
    refine ⟨C (3:L)*d.derivative*e+d*e.derivative,?_⟩
    ring
  have aq : d^2∣(D.gj 2).map jK := ⟨d*e,by rw [ae]; ring⟩
  obtain ⟨c,b⟩ := (even_odd_pair_eq_zero_iff (D.Cj 1) (D.Bj 1)).mp mid
  have hsyz := S.hsyz 1
  rw [c,b,mul_zero,mul_zero,add_zero,add_zero] at hsyz
  have p1 := (mul_eq_zero.mp hsyz).resolve_left S.hp
  intro j hj
  by_cases upper : 5< j
  · rw [coeff_eq_zero_of_natDegree_lt (D.f0_natDegree_le.trans_lt upper),Polynomial.map_zero,mul_zero]
    exact dvd_zero _
  interval_cases j <;> try omega
  · have hc : D.f0.coeff 2=(D.Pj 1).comp (X^2) := D.f0_coeff_even 1
    rw [hc,p1,zero_comp,Polynomial.map_zero,mul_zero]
    exact dvd_zero _
  · have hc : D.f0.coeff 3=(D.Bj 1).comp (X^2) := D.f0_coeff_odd 1
    rw [hc,b,zero_comp,Polynomial.map_zero,mul_zero]
    exact dvd_zero _
  · have hc : D.f0.coeff 4=(D.Pj 2).comp (X^2) := D.f0_coeff_even 2
    have prod := congrArg (Polynomial.map jK) (syzygy_derivative S 2)
    simp only [derivative_mul,Polynomial.map_add,Polynomial.map_mul,←derivative_map] at prod
    rw [hc,←prod]
    exact dvd_add (dvd_mul_of_dvd_left ad _) (dvd_mul_of_dvd_left aq _)
  · have hc : D.f0.coeff 5=(D.Bj 2).comp (X^2) := D.f0_coeff_odd 2
    rw [hc,←gj_derivative,←derivative_map]
    exact dvd_mul_of_dvd_right ad _

#print axioms free_quartic_square_cost
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverExterior6411

-- Source unit ReceiverPoleCount6411.lean
section UnitOfReceiverPoleCount6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
variable {L : Type*} [Field L] [CharP L 2]

private theorem ordPower (x:L) (p:L[X]) (pn:p≠0) (k:ℕ) :
    (p^k).rootMultiplicity x=k*(p.rootMultiplicity x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k pn) pn),ih,Nat.succ_mul]

/-- Every odd exterior pole with nonvanishing slope constant is a pole of the shared receiver.
The exact order of the unreduced receiver numerator is also determined. -/
theorem receiver_odd_exterior_pole (a c N b d u : L[X]) (μ x : L) (hn : μ≠0)
    (an : a≠0) (dn : d≠0) (hx : N.eval x≠0) (cx : c.eval x≠0)
    (odd : a.rootMultiplicity x%2=1)
    (m : C μ*b^4=(a^3*(N*c)).derivative) (rep : u*a=d*b) :
    d.eval x=0 ∧ 4*b.rootMultiplicity x+1=3*a.rootMultiplicity x := by
  have cn : c≠0 := fun hz => cx (by simp [hz])
  have Nn : N≠0 := fun hz => hx (by simp [hz])
  let Q := a^3*(N*c)
  have Qn : Q≠0 := mul_ne_zero (pow_ne_zero _ an) (mul_ne_zero Nn cn)
  have od : Q.rootMultiplicity x=3*a.rootMultiplicity x := by
    dsimp only [Q]
    rw [rootMultiplicity_mul Qn,rootMultiplicity_mul (mul_ne_zero Nn cn),ordPower _ _ an,
      rootMultiplicity_eq_zero cx,rootMultiplicity_eq_zero hx,zero_add,add_zero]
  obtain ⟨neq,dord⟩ := (derivative_local_orders x Q Qn).1 (by rw [od]; omega)
  have bn : b≠0 := fun hz => neq (by rw [←m,hz,zero_pow (by decide),mul_zero])
  have un : u≠0 := by
    intro hz
    rw [hz,zero_mul] at rep
    exact mul_ne_zero dn bn rep.symm
  have h := congrArg (Polynomial.rootMultiplicity x) m
  change (C μ*b^4).rootMultiplicity x=Q.derivative.rootMultiplicity x at h
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ bn)),
      rootMultiplicity_C,zero_add,ordPower _ _ bn,dord,od] at h
  have count := congrArg (Polynomial.rootMultiplicity x) rep
  rw [rootMultiplicity_mul (mul_ne_zero un an),rootMultiplicity_mul (mul_ne_zero dn bn)] at count
  constructor
  · by_contra none
    rw [rootMultiplicity_eq_zero none] at count
    omega
  · omega

#print axioms receiver_odd_exterior_pole
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfReceiverPoleCount6411
