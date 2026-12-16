import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 40000
set_option Elab.async false
set_option maxRecDepth 5900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
local notation "ι" => algebraMap L[X] EL
local notation (priority := high) "X" => Polynomial.X

private theorem nz (f : K[X]) (h : f≠0) : planeMap f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

noncomputable def terminalLowLocator (D : KerD45Data) : L[X] :=
  ∏ x∈squarePolarLowNodes D, (X-C x)

private theorem locator_nonzero (s : Finset L) : (∏ x∈s,(X-C x):L[X])≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _)

theorem terminalLowLocator_ne (D : KerD45Data) : terminalLowLocator D≠0 :=
  locator_nonzero _

theorem terminalLowLocator_degree (D : KerD45Data) :
    (terminalLowLocator D).natDegree=D.n0+D.n1 := by
  unfold terminalLowLocator
  rw [natDegree_prod _ _ (by intro x hx; exact X_sub_C_ne_zero _)]
  exact (Finset.sum_const_nat (fun x _ => natDegree_X_sub_C x)).trans
    ((mul_one _).trans (squarePolarLowNodes_card D))

theorem terminalLowLocator_order (D : KerD45Data) (x : L) :
    ord x (ι (terminalLowLocator D))=squarePolarAllowance D x := by
  unfold terminalLowLocator squarePolarAllowance
  generalize squarePolarLowNodes D=s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,map_one,ord_one]; simp
  | @insert y t ht ih =>
    rw [Finset.prod_insert ht,ord_algebraMap,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (locator_nonzero t)),
      rootMultiplicity_X_sub_C,Nat.cast_add,←ord_algebraMap,ih]
    by_cases same : x=y
    · subst y
      simp [ht]
    · simp [same,Ne.symm same]

theorem terminalReducedDenominator_order (v : EL) (x : L) :
    ord x (ι (ratModel v).denom)=max 0 (-ord x v) := by
  rw [ord_algebraMap,←neg_ord_eq_denom_mult]
  omega

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def terminalY (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  planeMap (alphaY (C A.eta) B.num B.den)

theorem terminalY_ne (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    A.terminalY B≠0 := nz _ (alphaY_separable (c:=C A.eta) B.coprime).ne_zero

noncomputable def TerminalData.fourthErrA (data : TerminalData A B r) : E :=
  (planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2)))*
    (A.terminalZ B)^2*data.S^2/(A.terminalV B)

noncomputable def TerminalData.fourthErrB (data : TerminalData A B r) : E :=
  (planeMap (A.secondG B)/(A.terminalD B))*data.S*A.terminalY B*
    planeMap A.layer.den*B.next*(A.terminalV B)

theorem TerminalData.fourthErrA_ne (data : TerminalData A B r) : data.fourthErrA≠0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (nz _ B.den_ne) (mul_ne_zero (pow_ne_zero _ (nz _ (C_ne_zero.mpr A.gamma_ne))) (nz _ D.g2_ne_zero)))
    (pow_ne_zero _ data.terminalZ_ne)) (pow_ne_zero _ data.S_ne)) data.terminalV_ne

theorem TerminalData.fourthErrB_ne (data : TerminalData A B r) : data.fourthErrB≠0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (nz _ data.secondG_ne) data.den_ne) data.S_ne) (A.terminalY_ne B))
    (nz _ A.layer.den_ne)) B.next_ne) data.terminalV_ne

theorem TerminalData.fourth_error_identity (data : TerminalData A B r) :
    A.terminalV B*data.S*A.terminalY B+planeMap B.den*(A.terminalD B*A.terminalV B)^4=
      data.fourthErrA+data.fourthErrB := by
  unfold TerminalData.fourthErrA TerminalData.fourthErrB terminalY
  exact data.companion

private theorem terminal_second_order_arithmetic (f y l : ℤ)
    (sum : -l≤2*f+y) (yf : y≤1) (low : 0≤ l) : -l≤ f := by omega

theorem TerminalData.terminalD_order_lower (data : TerminalData A B r)
    (bn : D.gj 1≠0) (x : L) :
    -squarePolarAllowance D x≤ ord x (ext (A.terminalD B)) := by
  have f := (A.factor_orders bn x).1
  have sep := alphaY_separable (c:=C A.eta) B.coprime
  have y : ord x (ext (A.terminalY B))≤1 := by
    unfold terminalY
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable (sep.map (f:=algebraMap K L)) x
  have q : ext A.layer.next=(ext B.next)^2*ext (A.terminalY B) := by
    have e : A.layer.next=B.next^2*A.terminalY B := B.factor
    simpa only [map_mul,map_pow] using congrArg ext e
  have n := (_root_.map_ne_zero ext).mpr B.next_ne
  have ny := (_root_.map_ne_zero ext).mpr (A.terminalY_ne B)
  rw [q,ord_mul x (pow_ne_zero 2 n) ny,ord_pow x n] at f
  have w : 0≤ ord x (ext (A.terminalCross B)) := by
    have eq : A.terminalCross B=planeMap (C A.gamma*A.cross B) := by
      unfold terminalCross
      rw [map_mul]
    rw [eq,extended_polynomial_order]
    positivity
  have low : 0≤ squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> decide
  unfold terminalD
  rw [map_mul,ord_mul x n ((_root_.map_ne_zero ext).mpr data.terminalCross_ne)]
  have b := terminal_second_order_arithmetic _ _ _ f y low
  linarith only [b,w]

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
