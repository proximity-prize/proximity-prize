import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaGeometricRows6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogRoot6430
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
set_option Elab.async false
/-!
The fourth power comparison can be sharpened at a positive numerator
root by removing its leading locator correction. The logarithm used
here has support on the three factors already present in the beta sum.
-/
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}

private theorem quartic_clean42 (a b c M s R d e V : E) (dn : d≠0)
    (form : s=M*e^8+d^8)
    (quartic : c=a*V^4+b*V^2+a*M^3*s*R^4/d^8) :
    a*(V+M*R*e^2/d^2)^4 = c+b*V^2+a*M^3*R^4 := by
  have frac : a*M^3*s*R^4/d^8 = a*(M*R*e^2/d^2)^4+a*M^3*R^4 := by
    rw [form]
    field_simp [dn]

  rw [show (V+M*R*e^2/d^2)^4 = V^4+(M*R*e^2/d^2)^4 from
    add_pow_char_pow V (M*R*e^2/d^2) 2 2, quartic, frac]
  linear_combination -(CharTwo.add_self_eq_zero (b*V^2)) - (CharTwo.add_self_eq_zero (a*M^3*R^4))

local notation "I" => BinaryIRSProfile.Index
private theorem locator_simple42 (i : I) :
    Ndom ≠ 0 ∧ Ndom.rootMultiplicity (BinaryIRSProfile.domain i) = 1 := by
  obtain ⟨line, mu, _⟩ := locator_structure
  have dn : Ndom.derivative ≠ 0 := by rw [line]; exact C_ne_zero.mpr mu
  have nn : Ndom ≠ 0 := fun z => dn (by rw [z, derivative_zero])
  have d := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
    (BinaryIRSProfile.domain i) dn
  rw [line, rootMultiplicity_C] at d
  have p := (rootMultiplicity_pos nn).mpr (locator_root i)
  exact ⟨nn, by omega⟩

private theorem odd_plane42 (x : K) (a b c M R V W : E)
    (an : a≠0) (bn : b≠0) (Mn : M≠0) (Rn : R≠0) (vn : V≠0)
    (corr : a*W^4=c+b*V^2+a*M^3*R^4)
    (hb : ord x b=ord x a) (hc : 0≤ ord x c) (hm : ord x M=1)
    (odd : ord x V%2=1) (neg : ord x a+2*ord x V<0 ∨ ord x a+3+4*ord x R<0) : False := by
  let U := b*V^2
  let T := a*M^3*R^4
  have un : U≠0 := mul_ne_zero bn (pow_ne_zero _ vn)
  have tn : T≠0 := mul_ne_zero (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn)
  have hu : ord x U=ord x a+2*ord x V := by
    unfold U; rw [ord_mul _ bn (pow_ne_zero _ vn),ord_pow x vn,hb]; ring
  have ht : ord x T=ord x a+3+4*ord x R := by
    unfold T
    rw [ord_mul _ (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn),
         ord_mul _ an (pow_ne_zero _ Mn),ord_pow _ Mn,ord_pow _ Rn,hm]; ring
  have low : U+T≠0 ∧ ord x (U+T)=min (ord x U) (ord x T) := by
    by_cases hl : ord x U< ord x T
    · rw [min_eq_left hl.le]
      exact ord_add_of_lt x un tn hl
    have hr : ord x T< ord x U := by omega
    rw [add_comm,min_eq_right hr.le]
    exact ord_add_of_lt x tn un hr
  have sum : U+T+c≠0 ∧ ord x (U+T+c)=ord x (U+T) := by
    by_cases hz : c=0
    · rw [hz,add_zero]
      exact ⟨low.1,rfl⟩
    exact ord_add_of_lt x low.1 hz (by omega)
  change a*W^4=c+U+T at corr
  rw [add_assoc,add_comm c] at corr
  rw [←corr] at sum
  have wn : W≠0 := by
    intro w
    exact sum.1 (by rw [w,zero_pow (by decide),mul_zero])
  rw [ord_mul _ an (pow_ne_zero _ wn),ord_pow _ wn] at sum
  omega

private theorem k1_shape42 {a H ρ τ y θ γ m : ℤ}
    (B : BetaNodeOrders 1 a H ρ τ y θ γ m)
    (D : 8*a+20*ρ-8*τ = -8) (lo : H≤ a) : H+1=a ∧ m%2=1 ∧ 0< m ∧ (a<2*m ∨ a+3+4*ρ<0) := by
  have hp := B.off_numerator_pole
  have ha := B.leading_nonnegative
  have ht := B.numerator_order
  have hw := B.wronskian_order
  have hd := B.determinant_order
  have hl := B.middle_lower
  have hc := B.middle_wronskian_contact
  have hm := B.plane_pole
  have hmin : betaContactConstant 1 ≤ a+3+y+4*ρ-8*τ ∨
      a-4*m ≤ a+3+y+4*ρ-8*τ ∨ 1+H-2*m ≤ a+3+y+4*ρ-8*τ := by
    by_contra! h
    have := (B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,h.2.1,h.2.2⟩))).1
    omega
  norm_num [betaNodePoleAllowance,betaContactConstant,betaWronskianConstant] at hp hm hmin hc
  by_cases z : τ=0
  · have := hp z (by omega); omega
  have hy : y=1 := B.source_order.trans (ite_eq_left (by omega))
  clear B
  have eq : m=2*τ-ρ-1 := by rcases hmin with h|h|h <;> omega
  omega

theorem NativeFlatBetaData.k1_lower42 (B : NativeFlatBetaData S p q r) (i : I)
    (liftY : K[X]) (bn : D.gj 1≠0)
    (row : BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
        (ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
        (ord (BinaryIRSProfile.domain i) B.R) (B.d.rootMultiplicity (BinaryIRSProfile.domain i))
        (B.source.rootMultiplicity (BinaryIRSProfile.domain i)) (q.rootMultiplicity (BinaryIRSProfile.domain i))
        (ord (BinaryIRSProfile.domain i) B.rootK) (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap liftY))) :
    let x := BinaryIRSProfile.domain i
    D.k i=1 → 8*((D.gj 2).rootMultiplicity x:ℤ)+20*ord x B.R-8*(B.d.rootMultiplicity x:ℤ) = -8 →
      ((D.gj 2).rootMultiplicity x:ℤ)+1≤ ord x (planeMap (D.gj 1)/planeMap Ndom) := by
  intro x one hard
  rw [one] at row
  generalize hx : BinaryIRSProfile.domain i = x' at row
  rw [←hx] at row
  dsimp only [x] at hard ⊢
  by_contra! bad
  obtain ⟨hb,odd,positive,neg⟩ := k1_shape42 row hard (by omega)
  obtain ⟨mn,ms⟩ := locator_simple42 i
  have nz (P : K[X]) (hn : P ≠ 0) : planeMap P ≠ 0 :=
    fun y => hn ((IsFractionRing.injective K[X] E) (by simpa using y))
  have vm : ord x (planeMap Ndom)=1 := by rw [ord_algebraMap,ms,Nat.cast_one]
  rw [ord_div _ (nz _ bn) (nz _ mn),vm] at hb
  rw [show BinaryIRSProfile.domain i=x from rfl] at hb odd positive neg
  have vn : planeValue S≠0 := by
    intro h
    rw [h,zero_add,ord_algebraMap] at positive
    omega
  have ve : ord x (planeValue S+planeMap liftY)=ord x (planeValue S) := by
    by_cases z : planeMap liftY=0
    · rw [z,add_zero]
    by_cases h : planeValue S+planeMap liftY=0
    · rw [h] at odd
      simp [ord] at odd
      rw [← C_1,rootMultiplicity_C] at odd
      omega
    have y : 0≤ ord x (planeMap liftY) := by rw [ord_algebraMap]; positivity
    have h' := min_le_ord_add x vn z h
    exact (ord_add_of_lt x vn z (by omega)).2
  rw [ve] at odd neg
  have eq := quartic_clean42 (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
    (planeMap Ndom) (planeMap B.source) B.R (planeMap B.d) (planeMap B.e) (planeValue S)
    (nz _ B.d_ne) (by simpa only [map_add,map_mul,map_pow] using congrArg planeMap B.source_form)
    B.quartic_value
  apply odd_plane42 x _ _ _ _ _ _ _ (nz _ D.g2_ne_zero) (nz _ bn) (nz _ mn) B.R_ne vn eq
  · rw [ord_algebraMap x (D.gj 2)]; omega
  · rw [ord_algebraMap]; positivity
  · exact vm
  · omega
  · rw [ord_algebraMap]; omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
