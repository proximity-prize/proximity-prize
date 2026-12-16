import ProximityPrize.SubmissionBinaryLower.BetaLog41
import ProximityPrize.SubmissionBinaryLower.BetaKOne42
set_option Elab.async false
/-!
In the inseparable-log case, a pole of odd order in the corrected
quartic would have a derivative of strictly negative order. The derivative
identity makes that impossible. This excludes the low middle order
for type-two sites with positive R order and equality in betaD.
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

private theorem quartic_clean43 (a b c M s R d e V : E) (dn : d≠0)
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
private theorem locator_simple43 (i : I) :
    Ndom ≠ 0 ∧ Ndom.rootMultiplicity (BinaryIRSProfile.domain i) = 1 := by
  obtain ⟨line, mu, _⟩ := locator_structure
  have dn : Ndom.derivative ≠ 0 := by rw [line]; exact C_ne_zero.mpr mu
  have nn : Ndom ≠ 0 := fun z => dn (by rw [z, derivative_zero])
  have d := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
    (BinaryIRSProfile.domain i) dn
  rw [line, rootMultiplicity_C] at d
  have p := (rootMultiplicity_pos nn).mpr (locator_root i)
  exact ⟨nn, by omega⟩

private theorem regular_correction43 (x : K) (a M s R d e V : E)
    (an : a≠0) (Rn : R≠0) (dn : d≠0) (en : e≠0)
    (form : s=M*e^8+d^8)
    (da : 0≤ ord x (∂ (a*V))) (dl : ∂ (a*s*R)=0)
    (ha : 0≤ ord x a) (hr : 2≤ ord x R) (hd : 1≤ ord x d) (he : ord x e=0)
    (wn : a*(V+M*R*e^2/d^2)≠0)
    (bad : ord x (a*(V+M*R*e^2/d^2))= 1-2*ord x R) : False := by
  let wq := V+M*R*e^2/d^2
  let baseq := a*s*R
  let denq := 1/(e^3*d)
  let auxq := a*R*(d/e)^6
  have jn : auxq≠0 := mul_ne_zero (mul_ne_zero an Rn) (pow_ne_zero _ (div_ne_zero dn en))
  have j0 : 0≤ ord x auxq := by
    unfold auxq
    rw [ord_mul _ (mul_ne_zero an Rn) (pow_ne_zero _ (div_ne_zero dn en)),ord_mul _ an Rn,
      ord_pow _ (div_ne_zero dn en),ord_div _ dn en]
    omega
  have j1 : ∂ auxq=0 ∨ 0≤ ord x (∂ auxq) := by
    by_cases jz : ∂ auxq=0
    · exact Or.inl jz
    right
    have h := rational_derivative_lower_order x jn jz
    omega
  have ident : baseq*denq^2 = a*wq+(a*V+auxq) := by
    dsimp only [baseq,denq,wq,auxq]
    rw [form,mul_add a V]
    calc
      _ = a*(M*R*e^2/d^2)+a*R*(d/e)^6 := by field_simp [dn,en]
      _ = _ := by linear_combination -(CharTwo.add_self_eq_zero (a*V))
  have de : ∂ baseq*denq^2=∂ (a*wq)+(∂ (a*V)+∂ auxq) := by
    have h := congrArg rationalDerivative ident
    rwa [rationalDerivative_mul,rationalDerivative_square,mul_zero,add_zero,
         rationalDerivative_add,rationalDerivative_add] at h
  have hbase : ∂ (a*V)+∂ auxq=0 ∨ 0≤ ord x (∂ (a*V)+∂ auxq) := by
    by_cases h : ∂ (a*V)+∂ auxq=0
    · exact Or.inl h
    exact Or.inr (by simpa using general_ord_add_lower x h (Or.inr da) j1)
  have lo := rational_derivative_odd_order x wn (by omega)
  change ∂ baseq=0 at dl
  rw [dl,zero_mul] at de
  have eq : ∂ (a*V)+∂ auxq=∂ (a*wq) := by
    calc
      _ = ∂ (a*wq)+(∂ (a*wq)+(∂ (a*V)+∂ auxq)) := by rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
      _ = _ := by rw [←de,add_zero]
  rw [eq] at hbase
  have hh := hbase.resolve_left lo.1
  dsimp only [wq] at hh
  omega

private theorem pole43 (x : K) (a b c M R V W : E)
    (an : a≠0) (bn : b≠0) (Mn : M≠0) (Rn : R≠0) (vn : V≠0)
    (corr : a*W^4=c+b*V^2+a*M^3*R^4)
    (ha : 0≤ ord x a) (hb : ord x a+2≤ ord x b ∧ ord x b≤ ord x a+5)
    (hc : 0≤ ord x c) (hm : ord x M=1) (hr : 2≤ ord x R)
    (hv : -ord x V=2*ord x a+4*ord x R-1) : a*W≠0 ∧ ord x (a*W)=1-2*ord x R := by
  let U := b*V^2
  let T := a*M^3*R^4
  have un : U≠0 := mul_ne_zero bn (pow_ne_zero _ vn)
  have tn : T≠0 := mul_ne_zero (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn)
  have hu : -3*ord x a-8*ord x R+4≤ ord x U ∧ ord x U≤ -3*ord x a-8*ord x R+7 := by
    unfold U; rw [ord_mul _ bn (pow_ne_zero _ vn),ord_pow x vn]; omega
  have ht : 11≤ ord x T := by
    unfold T
    rw [ord_mul _ (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn),
         ord_mul _ an (pow_ne_zero _ Mn),ord_pow _ Mn,ord_pow _ Rn]
    omega
  have low := ord_add_of_lt x un tn (by omega)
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
  refine ⟨mul_ne_zero an wn,?_⟩
  rw [ord_mul _ an wn]
  omega

private theorem k2_shape43 {a H ρ τ y θ γ m : ℤ}
    (B : BetaNodeOrders 2 a H ρ τ y θ γ m)
    (hr : 2≤ρ) (ht : 8*a+20*ρ-8*τ=0) (lo : H≤ a+4) : a+1≤ H ∧ m=2*a+4*ρ-1 := by
  have ha := B.leading_nonnegative
  have hmid := B.middle_high (by decide)
  have hc := B.middle_wronskian_contact
  have hw := B.wronskian_order
  have hd := B.determinant_order
  have hp := B.plane_pole
  have hmin := B.third_term_alternative
  have hy : y=1 := B.source_order.trans (ite_eq_left (by omega))
  norm_num [betaContactConstant,betaWronskianConstant] at hc hp hmin
  rcases hmin with h|h|h <;> omega

theorem NativeFlatBetaData.k2_deep47 (B : NativeFlatBetaData S p q r) (i : I)
    (liftY : K[X]) (bn : D.gj 1≠0)
    (row : BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
        (ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
        (ord (BinaryIRSProfile.domain i) B.R) (B.d.rootMultiplicity (BinaryIRSProfile.domain i))
        (B.source.rootMultiplicity (BinaryIRSProfile.domain i)) (q.rootMultiplicity (BinaryIRSProfile.domain i))
        (ord (BinaryIRSProfile.domain i) B.rootK) (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap liftY))) :
    let x := BinaryIRSProfile.domain i
    D.k i=2 → 2≤ ord x B.R →
    8*((D.gj 2).rootMultiplicity x:ℤ)+20*ord x B.R-8*(B.d.rootMultiplicity x:ℤ)=0 → ∂ B.logBase41=0 →
      ((D.gj 2).rootMultiplicity x:ℤ)+5≤ ord x (planeMap (D.gj 1)/planeMap Ndom) := by
  intro x two hr ht dl
  have ha := row.leading_nonnegative
  rw [two] at row
  dsimp only [x] at ht hr ha ⊢
  by_contra! bad
  obtain ⟨hb,pole⟩ := k2_shape43 row hr ht (by omega)
  obtain ⟨mn,ms⟩ := locator_simple43 i
  have nz (P : K[X]) (hn : P ≠ 0) : planeMap P ≠ 0 :=
    fun y => hn ((IsFractionRing.injective K[X] E) (by simpa using y))
  have vm : ord x (planeMap Ndom)=1 := by rw [ord_algebraMap,ms,Nat.cast_one]
  rw [show BinaryIRSProfile.domain i=x from rfl] at hb pole ha hr ht bad
  rw [ord_div _ (nz _ bn) (nz _ mn),vm] at hb bad
  have vn : planeValue S≠0 := by
    intro h
    rw [h,zero_add,ord_algebraMap] at pole
    omega
  have ve : ord x (planeValue S+planeMap liftY)=ord x (planeValue S) := by
    by_cases z : planeMap liftY=0
    · rw [z,add_zero]
    by_cases h : planeValue S+planeMap liftY=0
    · rw [h] at pole
      simp [ord] at pole
      rw [← C_1,rootMultiplicity_C] at pole
      omega
    have y : 0≤ ord x (planeMap liftY) := by rw [ord_algebraMap]; positivity
    have h' := min_le_ord_add x vn z h
    exact (ord_add_of_lt x vn z (by omega)).2
  rw [ve] at pole
  have form : planeMap B.source=planeMap Ndom * planeMap B.e^8 + planeMap B.d^8 := by
    simpa only [map_add,map_mul,map_pow] using congrArg planeMap B.source_form
  have eq := quartic_clean43 (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
    (planeMap Ndom) (planeMap B.source) B.R (planeMap B.d) (planeMap B.e) (planeValue S)
    (nz _ B.d_ne) form B.quartic_value
  have van : 0≤ ord x (planeMap (D.gj 2)) := by rw [ord_algebraMap]; positivity
  have out := pole43 x _ _ _ _ _ _ _ (nz _ D.g2_ne_zero) (nz _ bn) (nz _ mn) B.R_ne vn eq van
    (by rw [ord_algebraMap]; omega) (by rw [ord_algebraMap]; positivity) vm hr (by rw [ord_algebraMap]; omega)
  have ez := beta_source_root_classification _ _ _ _ _ locator_structure.2.1
    B.coprime B.source_form B.source_derivative x
  have ev := (ez.1 ((rootMultiplicity_pos B.d_ne).mp (by omega))).1
  apply regular_correction43 x (planeMap (D.gj 2)) (planeMap Ndom) (planeMap B.source)
    B.R (planeMap B.d) (planeMap B.e) (planeValue S) (nz _ D.g2_ne_zero) B.R_ne
    (nz _ B.d_ne) (nz _ B.e_ne) form _ dl van hr _ _ out.1 out.2
  · rw [native_plane_coefficient_derivative,ord_algebraMap]; positivity
  · rw [ord_algebraMap]; omega
  · rw [ord_algebraMap,rootMultiplicity_eq_zero ev,Nat.cast_zero]

theorem NativeFlatBetaData.k2_deep43 (B : NativeFlatBetaData S p q r) (i : I)
    (liftY : K[X]) (bn : D.gj 1≠0)
    (row : BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
        (ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
        (ord (BinaryIRSProfile.domain i) B.R) (B.d.rootMultiplicity (BinaryIRSProfile.domain i))
        (B.source.rootMultiplicity (BinaryIRSProfile.domain i)) (q.rootMultiplicity (BinaryIRSProfile.domain i))
        (ord (BinaryIRSProfile.domain i) B.rootK) (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap liftY))) :
    let x := BinaryIRSProfile.domain i
    D.k i=2 → ((D.gj 2).rootMultiplicity x:ℤ)=3 → ord x B.R=2 →
    (B.d.rootMultiplicity x:ℤ)=8 → ∂ B.logBase41=0 →
      8≤ ord x (planeMap (D.gj 1)/planeMap Ndom) := by
  intro x two ha hr ht dl
  exact B.k2_deep47 i liftY bn row two (by dsimp only [x] at hr; omega)
    (by dsimp only [x] at ha hr ht; omega) dl |>.trans' (by dsimp only [x] at ha; omega)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

