import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.R6966ProofHelperWeightCap
import ProximityPrize.SubmissionLower.R6966ProofNativeAffineTariff
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.Z6969Pack0560
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969FastHist
import ProximityPrize.SubmissionLower.Z6969FastPrice


set_option Elab.async false


set_option Elab.async false





-- Source: Research6969.PrefixMiddleTransfer
section Z6969Source0684
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Prefix6969MiddleTransfer
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet Equation jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Far6969RescueGeometry (Model Family OnSurface word)
open Prefix6969Main (Pricing Band)
open Prefix6969Rescue (EarlyPrice graphShape)
open Research6969 _root_.Research6966 Research6966
open scoped Classical BigOperators

abbrev fee : ℕ := 231489655095942611
abbrev ordCredit : ℕ := 131528572298280
abbrev seedCredit : ℕ := 1592972508796
abbrev grade : ℕ := 342
abbrev width : ℕ := 6105

structure Packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geo : ∀ q∈parents,Parent q
  terminal : ∀ q∈parents,TerminalBanks.Pass Crt (word M) 179623 Research6969.SpreadCatalogue.shape q
  degree_cap : projected.natDegree ≤ grade
  seed_cap : K1_14_4.seedDegree projected ≤ width
  bill : paid.card+ordCredit*projected.natDegree+seedCredit*K1_14_4.seedDegree projected≤fee
  cover : ∀ z∈Γ,z∈paid ∨ ∃q∈parents,OnSurface F q z






structure Budget (mp : Pricing) (rp : EarlyPrice) where
  mDegree : ℕ
  mWidth : ℕ
  rDegree : ℕ
  rWidth : ℕ
  marked : Bool

def Budget.extra {mp rp} (b : Budget mp rp) : ℕ :=
  if b.marked then
    (JointLedger.coefficient b.rDegree-rp.credit 1)*b.rWidth+2*b.rDegree^2
  else
    (JointRouted.seedWeight 133870 rp.seed^2-rp.credit 0)*b.rDegree+
    (2*JointRouted.seedWeight 133870 rp.seed*JointRouted.ordWeight 133870 (rp.degree-1)-rp.credit 1)*b.rWidth

def Budget.adjust {mp rp} (b : Budget mp rp) : ℕ :=
  (ordCredit-mp.retainedCredit 0)*b.mDegree+(seedCredit-mp.retainedCredit 1)*b.mWidth

structure Budget.Valid {mp rp} (b : Budget mp rp) (main : Prefix6969Main.Plan)
    (rescue : Prefix6969Rescue.Plan) : Prop where
  mDegree : main.history main.last 0 < (b.mDegree : ℚ)+1
  mWidth : main.history main.last 1 < (b.mWidth : ℚ)+1
  rDegree : rescue.history rp.stop 0 < (b.rDegree : ℚ)+1
  rWidth : rescue.history rp.stop 1 < (b.rWidth : ℚ)+1
  grade : b.mDegree ≤ grade
  width : b.mWidth ≤ width
  tame : b.marked=true → b.rDegree<64 ∧ (2*b.rDegree-1)*b.rWidth<p
  fee : mp.fee+rp.fee+b.extra+b.adjust≤fee

end
end Lower6960.Prefix6969MiddleTransfer
end Z6969Source0684




-- Source: Research6969.PrefixNearLowWeight
section Z6969Source0688
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.Prefix6969Early
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet jetAt L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open Far6969RescueGeometry (Model Family)
open Research6966

abbrev lowFee : ℕ := 21000000000000000
abbrev seed (i : Fin 56) : ℕ := i.val+1
def threshold (i : Fin 56) : ℕ :=
  ![308035,308026,308012,307992,307967,307936,307899,307857,307809,307755,307696,307631,307560,307484,307402,307312,307214,307110,307001,306885,306764,306637,306503,306364,306219,306068,305911,305748,305580,305405,305224,305038,304845,304647,304443,304233,304016,303794,303566,303332,303093,302847,302595,302338,302074,301805,301529,301248,300961,300668,300369,300064,299753,299436,299114,298785] i
private def votes (i : Fin 56) : ℕ := 179623-(threshold i-1-128483)
private def bad (i : Fin 56) : ℕ := 3*(seed i+p*seed i)
private def upper (i : Fin 56) : ℕ :=
  ((262144-179623)*((2*133658-1)*seed i)+179623)^2/(179623-133658)^2

private theorem receipt (i : Fin 56) :
    0<votes i ∧ bad i≤lowFee ∧ 262144*upper i≤(lowFee-bad i)*votes i := by
  fin_cases i <;> decide +kernel



























































end
end Lower6960.Prefix6969Early
end Z6969Source0688


-- Source: Research6969.PrefixMainHeightFast
section Z6969Source0690
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Lower6960.Prefix6969Main.Pricing
noncomputable section

open K1 (p)

private def ratio (a : ℕ) : ℚ := (a : ℚ) / ((p+1 : ℕ) : ℚ)
private def slope (b : Band) : ℚ := 2*(1+2*b.lambda)
private def constant (b : Band) : ℚ := b.mu-(1+2*b.lambda)

def quadratic (b : Band) (a : ℕ) : ℚ := ratio a * slope b
def linear (b : Band) (a : ℕ) : ℚ := slope b - ratio a * constant b

private def raw (b : Band) (a : ℕ) (g : ℚ) : ℚ :=
  (1-ratio a*g)*(slope b*g+constant b)
























































































def CriticalHeight (b : Band) (a k h : ℕ) : Prop :=
  0 < k ∧ k ≤ 80 ∧
    (k = 1 ∨ 0 ≤ linear b a - quadratic b a * (2*(k:ℚ)-1)) ∧
    (k = 80 ∨ linear b a - quadratic b a * (2*(k:ℚ)+1) ≤ 0) ∧
    max 0 (1-(a:ℚ)*k/((p+1:ℕ):ℚ)) * b.curveUnit k ≤ h

instance (b : Band) (a k h : ℕ) : Decidable (CriticalHeight b a k h) := by
  unfold CriticalHeight
  infer_instance

def CriticalTable (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) : Prop :=
  ∀ i : Fin s.count, CriticalHeight b (x.degreeRate i) (ks.getD i 0) (x.heightRate i)

instance (b : Band) (x : Pricing) (s : Plan) (ks : List ℕ) :
    Decidable (CriticalTable b x s ks) := by
  unfold CriticalTable
  infer_instance







end
end Lower6960.Prefix6969Main.Pricing
end Z6969Source0690



namespace Lower6960.Prefix6969MiddleTransfer
open K1_14 (Seeds Equation Jet)
theorem prime_of_irred {G : Jet} (irr : Irreducible G) : Prime G := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  exact irr.prime
end Lower6960.Prefix6969MiddleTransfer
