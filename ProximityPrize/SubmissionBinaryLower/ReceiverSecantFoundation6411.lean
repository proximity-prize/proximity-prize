import ProximityPrize.SubmissionBinaryLower.ZeroMiddleBootstrapNative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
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

private theorem term_bound (l:K) (c a b : K[X]) (hc:c.natDegree≤4495920)
    (ha:a.natDegree≤301620) (hb:b.natDegree≤301620) : (C l*c*a*b).natDegree≤5099160 := by
  have t := natDegree_mul_le (p:=C l*c*a) (q:=b)
  have u := natDegree_mul_le (p:=C l*c) (q:=a)
  have v := natDegree_C_mul_le l c
  omega

private theorem determinant_zero (A B C₀ a b c : K[X]) (l m n : K)
    (degA : A.natDegree≤4495920) (degB : B.natDegree≤4495920) (degC : C₀.natDegree≤4495920)
    (dega:a.natDegree≤301620) (degb:b.natDegree≤301620) (degc:c.natDegree≤301620)
    (T : Finset I) (many:5099160<3*T.card)
    (atSite:∀ i∈T, ∃ y₀ y₁ y₂:K,
      (X-C (BinaryIRSProfile.domain i))^3 ∣ A+a*C y₀ ∧
      (X-C (BinaryIRSProfile.domain i))^3 ∣ B+b*C y₁ ∧
      (X-C (BinaryIRSProfile.domain i))^3 ∣ C₀+c*C y₂ ∧ l*y₀+m*y₁+n*y₂=0) :
    C l*A*b*c+C m*B*c*a+C n*C₀*a*b=0 := by
  let Q := C l*A*b*c+C m*B*c*a+C n*C₀*a*b
  have deg : Q.natDegree≤5099160 :=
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

private theorem source_degrees (D : KerD45Data) (hi : D.W_F≤5544494) :
    (D.gj 0).natDegree≤4495920 ∧ (D.gj 2).natDegree≤301620 := by
  have c:=D.natDegree_gj_le 0
  have a:=D.natDegree_gj_le 2
  change (D.gj 0).natDegree≤D.W_F+1-1048575 at c
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at a
  omega

private theorem high_count {A : Type*} [DecidableEq A] (T : Finset A) (k : A→ℕ) :
    (T.filter fun i => 2≤k i).card=(T.filter fun i => k i=2).card+(T.filter fun i => 3≤k i).card := by
  rw [←Finset.card_union_of_disjoint (s:=T.filter fun i => k i=2)
    (t:=T.filter fun i => 3≤k i)]
  · apply congrArg Finset.card
    ext i
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hi : i∈T <;> simp only [hi,false_and,true_and,or_self] <;> omega
  · apply Finset.disjoint_left.mpr
    intro i x y
    have a := (Finset.mem_filter.mp x).2
    have b := (Finset.mem_filter.mp y).2
    omega

private theorem local_cube {D : KerD45Data} (mid : D.gj 1=0) (i : I) (hi : 2≤D.k i) :
    (X-C (BinaryIRSProfile.domain i))^3 ∣ D.gj 0+D.gj 2*C ((D.y i)^4) := by
  have h := native_receiver_power D mid i
  rw [add_comm,←map_pow] at h
  exact (pow_dvd_pow _ (by omega : 3≤2*D.k i-1)).trans h

/-- Three evaluations of a zero-middle native family share one affine pencil after raising the seed to the fourth power. -/
theorem zero_middle_seed_secant6411 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z₀ z₁ z₂ : K} {P₀ P₁ P₂ : K[X]} {A₀ A₁ A₂ : Finset I}
    (d₀ : NativeAt f z₀ P₀ A₀) (d₁ : NativeAt f z₁ P₁ A₁) (d₂ : NativeAt f z₂ P₂ A₂)
    (low : LowRepresentative d₀) (geom : B6407SmallGateOrdinary.Geometry f)
    (clean : MiddleStable f z₀) (mid : d₀.D.gj 1=0) :
    C ((z₁^q)^4-(z₂^q)^4)*d₀.D.gj 0*d₁.D.gj 2*d₂.D.gj 2+
    C ((z₂^q)^4-(z₀^q)^4)*d₁.D.gj 0*d₂.D.gj 2*d₀.D.gj 2+
    C ((z₀^q)^4-(z₁^q)^4)*d₂.D.gj 0*d₀.D.gj 2*d₁.D.gj 2=0 := by
  classical
  let T := (Finset.univ : Finset I).filter fun i => 2≤d₀.D.k i
  have card : T.card=d₀.D.n2+d₀.D.n3 := by
    unfold T KerD45Data.n2 KerD45Data.n3
    exact high_count Finset.univ d₀.D.k
  have plane := (native_representative_beta_gates d₀ low geom).2
  change d₀.D.W_F+1-5*1048575+2*(d₀.D.n0+d₀.D.n1)<433774 at plane
  have part := d₀.D.n_sum_eq_N
  change d₀.D.n0+d₀.D.n1+d₀.D.n2+d₀.D.n3=2097152 at part
  have lo := d₀.D.hWF_lo
  change 5242875≤d₀.D.W_F+1 at lo
  have many : 5099160<3*T.card := by omega
  have hz := d₀.generic_middle_zero clean mid
  have m₁ : d₁.D.gj 1=0 := by rw [d₁.middle_specialization,hz,Polynomial.map_zero]
  have m₂ : d₂.D.gj 1=0 := by rw [d₂.middle_specialization,hz,Polynomial.map_zero]
  have b₀ := source_degrees d₀.D low.degreeHi
  have cap : f.WF≤5544494 := d₀.weight ▸ low.degreeHi
  have b₁ := source_degrees d₁.D (d₁.weight.trans_le cap)
  have b₂ := source_degrees d₂.D (d₂.weight.trans_le cap)
  apply determinant_zero _ _ _ _ _ _ _ _ _ b₀.1 b₁.1 b₂.1 b₀.2 b₁.2 b₂.2 T many
  intro i hi
  have h₀ : 2≤d₀.D.k i := (Finset.mem_filter.mp hi).2
  have h₁ : 2≤d₁.D.k i := by rw [d₁.orders,←d₀.orders]; exact h₀
  have h₂ : 2≤d₂.D.k i := by rw [d₂.orders,←d₀.orders]; exact h₀
  refine ⟨(d₀.D.y i)^4,(d₁.D.y i)^4,(d₂.D.y i)^4,local_cube mid i h₀,
    local_cube m₁ i h₁,local_cube m₂ i h₂,?_⟩
  rw [d₀.received,d₁.received,d₂.received]
  simp only [fourth_add,mul_pow]
  ring

#print axioms zero_middle_seed_secant6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
