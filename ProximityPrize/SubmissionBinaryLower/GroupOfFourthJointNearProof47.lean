import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTangentCapture47
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part2
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT3Part3
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarListDeg23_6410
import ProximityPrize.SubmissionBinaryLower.GroupOfLargeScalar6430
set_option Elab.async false

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K : Type} [Field K] [CharP K 2]
section
noncomputable section
private theorem seedW {P:BiPoly (Polynomial K)} {q h:ℕ} (x:K) (y:K[X])
    (hy:y.natDegree≤ q) (hp:WtLE 0 q 1 h P) (i j:ℕ) :
    (((lineShiftHom x y P).coeff j).coeff i).natDegree≤ h := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro l hl
  by_contra hn
  have hh:=P64C6Weights.lineShift_weight P x y q h hp hy i j l hn
  simp only [zero_mul,zero_add,one_mul] at hh
  omega


open B6407Prefix

theorem lift_order [Fintype K] (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X])
    {s d q H T:ℕ} (hy:y.natDegree≤ q) (hf:mixed q F≤ H) (hg:mixed q G≤ T)
    (room:T+s*H+H < Fintype.card K)
    (ordinary:∀z:K, (fibre F x y 1).eval z ≠ 0 →
      OrdinaryOrder ((lineShiftHom x y (resultant F G 1 s)).map (mapRingHom (evalRingHom z))) d)
    (hn:fibre F x y 1≠0) : OrdGE (resultant F G 1 s) x y d := by
  intro i j ij
  let Q:=lineShiftHom x y (resultant F G 1 s)
  let a:=(Q.coeff j).coeff i
  suffices h : a*fibre F x y 1=0 from (mul_eq_zero.mp h).resolve_right hn
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
  · intro z
    rw [id_eq,eval_mul]
    by_cases hz:(fibre F x y 1).eval z=0
    · rw [hz,mul_zero]
    have o:=ordinary z hz i j ij
    simp only [coeff_map,coe_mapRingHom,coe_evalRingHom] at o
    exact mul_eq_zero_of_left o _
  · exact natDegree_mul_le.trans_lt ((Nat.add_le_add (seedW x y hy
      (resultant_weight F G q H T s hf hg) i j) (fibre_cap x y hy hf 1)).trans_lt room)

end
end
section
noncomputable section

theorem power_law [Fintype K] (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X])
    {s d q H T:ℕ} (hy:y.natDegree≤ q) (hf:mixed q F≤ H) (hg:mixed q G≤ T)
    (room:T+s*H+H < Fintype.card K)
    (lin:F.natDegree=1) (gdeg:G.natDegree≤ s) (ev:s%2=0)
    (inv:contactDeriv F=0) (ginv:contactDeriv G=0)
    (tests:TangentTests F G x y s d) : PowerLaw F G x y s d := by
  constructor
  · apply lift_order F G x y hy hf hg room
    intro z hn
    exact ordinary47 F G x y s d lin gdeg ev inv ginv z hn
      (fun a b ab => powerShear_eval _ _ _ _ _ z hn (tests a b ab))
  · intro z P onF fit hn
    exact fitted47 F G x y s d lin gdeg ev inv ginv z P onF fit hn
      (fun a b ab => powerShear_eval _ _ _ _ _ z hn (tests a b ab))

end
end
section
noncomputable section

open B6401KerDOrders B6407Prefix
theorem zero_site (x:K) (P:K[X]) (f:BiPoly K) :
    ((shiftBi x (P.eval x) f).coeff 0).coeff 0 = (f.eval P).eval x := by
  let Q:=P.comp (C x+X) - C (P.eval x)
  have q:Q.eval 0=0:=by simp [Q,eval_comp]
  have r:=congrArg (fun p:K[X]=>p.eval 0) (sd_e x (P.eval x) P f)
  change ((shiftBi x _ f).eval Q).eval 0=_ at r
  have b (R:BiPoly K) : (R.eval Q).eval 0 = (R.map (evalRingHom 0)).eval (Q.eval 0) :=
    (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) Q).symm
  rw [b,q,←coeff_zero_eq_eval_zero,
    coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
  exact r

open B6402HardFactor B6407NativeLabelAssembly B6407Table4Common
open B6407HybridP64 (linePow eval_linePow)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "F" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I→ F} {q:ℕ} {g:Model u₀ u₁ q}
variable {z:F} {P:F[X]} {A:Finset I} (d:NativeAt g z P A)
private theorem slope47 : d.D.F.natDegree≤1 := by
  rw [d.contact]
  exact natDegree_map_le.trans g.slope.le

private theorem shape47 : d.D.F=C d.D.f0+C d.D.f1*X := by
  apply Polynomial.ext
  intro j
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1]
  rcases j with _|⟨j⟩
  · simp [KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
  rw [coeff_eq_zero_of_natDegree_lt ((slope47 d).trans_lt (by omega))]
  simp [coeff_mul_X]


set_option maxHeartbeats 270000 in
include d in
theorem fit_unit (i:I) (hk:g.k i=0) (hit:i∈A) :
    (fibre g.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z ≠ 0 := by
  let x:=BinaryIRSProfile.domain i
  have fit:d.D.P.eval x=d.D.y i:=(d.fullFits i).mp (d.fitSet.symm ▸ hit)
  have fity:(linePow u₀ u₁ q i).eval z=d.D.y i:= by rw [eval_linePow,d.received]
  unfold fibre
  rw [←sd_coeff,sd_F,←d.contact,fity]
  rw [←KerD45Data.f1]
  intro hn
  rw [←fit,zero_site] at hn
  have hv:=d.D.hFvan
  rw [←KerD45Data.F] at hv
  rw [shape47 d] at hv
  simp only [evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at hv
  have fz:=congrArg (fun p:F[X]=>p.eval x) hv
  rw [eval_add,eval_mul,hn,zero_mul,add_zero,eval_zero] at fz
  apply d.exactOrder i
  rw [d.orders,hk]
  apply native_order_converse (k:=0) x (d.D.y i) d.D.f_coord d.D.f0 d.D.f1 (by simpa only [KerD45Data.F] using shape47 d)
  · intro j k jk
    rw [show j=0 by omega,show k=0 by omega,←fit,zero_site]
    exact fz
  · intro j k jk
    rw [show j=0 by omega,show k=0 by omega,←fit,zero_site]
    exact hn

end
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
section
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace JointNear47

private theorem g2_src_early :
    affineMoments 1048575 2364 15758 2365 =
      ![2797795, 4409324920, 0, 4623505673326540, 8198631435226287055, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_src_8607 :
    affineMoments 1048575 2364 15758 15757 =
      ![34463179, 291313540000, 0, 305464055580268324, 3230206891239802652815, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2364 15758 2365 6696 0 2364 0 2365 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_src_full :
    affineMoments 1048575 2364 15758 15758 =
      ![34465543, 291350789548, 0, 305503114522269358, 3230822342988912945553, 0, 0, 0] := by
  rw [show (15758 : ℕ) = 15757 + 1 by decide, momentsNext, g2_src_8607]
  decide +kernel

private theorem g2_src_moments :
    moments 1048575 2364 15758 =
      (34465543, 291350789548, 305503114522269358, 3230822342988912945553) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

private theorem g2_cof_early :
    affineMoments 1048575 2363 15753 2364 =
      ![2795430, 4403734060, 0, 4617643240097470, 8184772643072765575, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_cof_8602 :
    affineMoments 1048575 2363 15753 15752 =
      ![34437968, 291006025342, 0, 305141603443370934, 3225768786631233458569, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2363 15753 2364 6694 0 2363 0 2364 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_cof_full :
    affineMoments 1048575 2363 15753 15753 =
      ![34440331, 291043247318, 0, 305180633474064431, 3226383587674717423313, 0, 0, 0] := by
  rw [show (15753 : ℕ) = 15752 + 1 by decide, momentsNext, g2_cof_8602]
  decide +kernel

private theorem g2_cof_moments :
    moments 1048575 2363 15753 =
      (34440331, 291043247318, 305180633474064431, 3226383587674717423313) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

private theorem g2_loc_4192_1550 :
    rankKerD 0 2364 = 0 ∧ localMoment 0 2364 = 0 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_4192_1549 :
    rankKerD 0 2363 = 0 ∧ localMoment 0 2363 = 0 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3596_1550 :
    rankKerD 5343 2364 = 54779434124 ∧ localMoment 5343 2364 = 241753393048857 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3595_1549 :
    rankKerD 5342 2363 = 54738255623 ∧ localMoment 5342 2363 = 241514572348337 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3060_1550 :
    rankKerD 5532 2364 = 59111478932 ∧ localMoment 5532 2364 = 268182473794323 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3058_1549 :
    rankKerD 5530 2363 = 59044446289 ∧ localMoment 5530 2363 = 267778175708461 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3000_1550 :
    rankKerD 5343 2364 = 54779434124 ∧ localMoment 5343 2364 = 241753393048857 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_2998_1549 :
    rankKerD 5341 2363 = 54715797055 ∧ localMoment 5341 2363 = 241379700578077 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3850_1550 :
    rankKerD 6697 2364 = 89544080757 ∧ localMoment 6697 2364 = 474785085938693 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem g2_loc_3847_1549 :
    rankKerD 6694 2363 = 89425686115 ∧ localMoment 6694 2363 = 473946892942265 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem gate_joint_J1 :
    rankKerD 10686 2364 = 242358833339 ∧ localMoment 10686 2364 = 1924836161661505 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem gate_joint_J0 :
    rankKerD 10685 2363 = 242219381039 ∧ localMoment 10685 2363 = 1923480712299421 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

noncomputable def gate2Weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (L:ℕ) : ℕ :=
  10686 * A6430 + 378 * (regular f).card + 4036 * L + 2708 * (three f).card + 10686 * (Joint47 f).card - 1

noncomputable def gate2Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if f.k i = 0 then 0
  else if f.k i = 1 then (if i ∈ Joint47 f then 10686 else 5343)
  else if f.k i = 2 then (if i ∈ regular f then 5532 else 5343)
  else 6697

noncomputable def gate2Miss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 189 else 0

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2364 : ℤ) * (T + 1) - q * localMoment m 2364 -
    ((rankKerD (m - k) 2363 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 2363)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ M : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 0 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 5343 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 5343 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 5532 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 6697 3 +
  (M:ℤ)*(gate2LocalCost q T H 10686 1-gate2LocalCost q T H 5343 1)

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ M : ℕ) : ℤ :=
  let T := 181717902 * q
  ((W + 1) * (((T : ℤ) + 1) * 34465543 - q * 291350789548) -
    (((T : ℤ) + 1) * 305503114522269358 - q * 3230822342988912945553)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 34440331 - q * 291043247318) -
    (((T : ℤ) - H + 1) * 305180633474064431 - q * 3226383587674717423313)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ M +
    (nᵣ : ℤ) * (feeRows 5532 2364 189 15757 : ℤ) * ((T : ℤ) + 2364 * H + 1) +
    (n₀:ℤ)*27095841*((T:ℤ)+17086*H+1))

def gate2EncodedMargin (q : ℕ) (upper : Bool) (t n₀ n₁ n₃ nₑ L M : ℤ) : ℤ :=
  if q = 1 then
    if upper = false then
      -1876629736407884619830 + 6258133512496920 * t + 13275626436883184 * n₀ + 8162043403397294 * n₁ - 7493956114796868 * n₃ + 65608837686 * nₑ + 18490273830918996 * L + 13240302187316620 * M
    else
      -1876446912182101890422 + 6258132272645004 * t + 13246308984995024 * n₀ + 8162117883935750 * n₁ - 7493021610265308 * n₃ + 141706393038 * nₑ + 18495277873251972 * L + 13240052603861044 * M
  else
    if upper = false then
      -3753259462491200994632 + 12516266990553509 * t + 26551252800683912 * n₀ + 16324086761877452 * n₁ - 14987912188352686 * n₃ + 131217675372 * nₑ + 36980547560082360 * L + 26480604301765406 * M
    else
      -3752893814039635535816 + 12516264510849677 * t + 26492617896907592 * n₀ + 16324235722954364 * n₁ - 14986043179289566 * n₃ + 283412786076 * nₑ + 36990555644748312 * L + 26480105134854254 * M

theorem gate2_exact_endpoint (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t L : ℤ) (n₀ n₁ n₃ nᵣ nₑ M : ℕ) (partition : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152) :
    gate2ExactMargin q (10686 * A6430 - 1 + 378 * (nᵣ : ℤ) + 4036 * L + 2708 * (n₃ : ℤ) + 10686*M)
      (t + 5242874) ((if upper then 41 else 5) * q) n₀ n₁ n₃ nᵣ nₑ M =
    gate2EncodedMargin q upper t n₀ n₁ n₃ nₑ L M := by
  have part : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [gate2ExactMargin, gate2EncodedMargin, gate2GroupedCost, gate2LocalCost, feeRows, A6430,
      g2_loc_4192_1550.1, g2_loc_4192_1550.2, g2_loc_4192_1549.1, g2_loc_4192_1549.2,
      g2_loc_3596_1550.1, g2_loc_3596_1550.2, g2_loc_3595_1549.1, g2_loc_3595_1549.2,
      g2_loc_3060_1550.1, g2_loc_3060_1550.2, g2_loc_3058_1549.1, g2_loc_3058_1549.2,
      g2_loc_3000_1550.1, g2_loc_3000_1550.2, g2_loc_2998_1549.1, g2_loc_2998_1549.2,
      g2_loc_3850_1550.1, g2_loc_3850_1550.2, g2_loc_3847_1549.1, g2_loc_3847_1549.2, gate_joint_J1.1, gate_joint_J1.2, gate_joint_J0.1, gate_joint_J0.2, part] <;>
    ring

theorem gate2_endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ M : ℕ)
    (hp : 0 < q) (hl : 5 * q ≤ H) (hi : H ≤ 41 * q)
    (p0 : 0 < gate2ExactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ M)
    (p1 : 0 < gate2ExactMargin q W WF (41 * q) n₀ n₁ n₃ nᵣ nₑ M) :
    0 < gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M := by
  have eq : (36 * (q : ℤ)) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M =
      ((41 * (q : ℤ)) - H) * gate2ExactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ M +
      ((H : ℤ)-5*q) * gate2ExactMargin q W WF (41 * q) n₀ n₁ n₃ nᵣ nₑ M := by
    unfold gate2ExactMargin gate2GroupedCost gate2LocalCost
    push_cast; ring
  by_contra! hle
  have hL : 36 * (q : ℤ) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1 : 0 ≤ (H : ℤ)-5*q := by omega
  have h2 : 0 ≤ 41 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ)-5*q ∨ 0 < 41 * (q : ℤ) - H by omega) with a | a
  · have := mul_pos a p1; have := mul_nonneg h2 p0.le; omega
  · have := mul_pos a p0; have := mul_nonneg h1 p1.le; omega

def Gate2Pass (q : ℕ) (t n₀ n₁ n₃ nₑ L M : ℤ) : Prop :=
  0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ L M ∧
  0 < gate2EncodedMargin q true t n₀ n₁ n₃ nₑ L M

theorem gate2_failure_bounds (q : ℕ) (hq : q = 1 ∨ q = 2)
    (t n₀ n₁ n₃ nₑ L M : ℕ) (hfail : ¬Gate2Pass q t n₀ n₁ n₃ nₑ L M) :
    100000*t+211665*n₀+130422*n₁+295459*L+200000*M ≤ 29987053000+119748*n₃ := by
  unfold Gate2Pass at hfail
  push Not at hfail
  by_cases h0 : 0 < gate2EncodedMargin q false t n₀ n₁ n₃ nₑ L M
  · have h1 := hfail h0
    rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega
  · have h1 : gate2EncodedMargin q false t n₀ n₁ n₃ nₑ L M ≤ 0 := le_of_not_gt h0
    rcases hq with rfl | rfl <;> unfold gate2EncodedMargin at h1 <;> omega

def Gate2Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 25213 ∧
    E.card ≤ 2097152 * (41 * q) ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 181814826 * q) ∧
    weightedSupportDegree Q wY ≤ 26598693830 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (5343 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 154693960)

theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 15757 ≤ W) (r : q * 15757 ≤ T + 1) :
    (linearDimension 1048575 W 2364 q T 15757 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 34465543 - q * 291350789548) -
        (((T : ℤ) + 1) * 305503114522269358 - q * 3230822342988912945553) := by
  have ss := dimension_eq_moments 1048575 W 2364 q T 15757 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 15752 ≤ W - WF) (r : q * 15752 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 2363 q (T - H) 15752 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 34440331 - q * 291043247318) -
        (((T : ℤ) - H + 1) * 305180633474064431 - q * 3226383587674717423313) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 2363 q (T - H) 15752 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g2_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs

theorem gate2_local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    let exc2 := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
    (∑ i : I, gate2LocalCost q T H (gate2Depth f i) (f.k i)) =
      gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card := by
  dsimp only
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      gate2LocalCost q T H (gate2Depth f i) (f.k i) =
      (if i ∈ s0 then gate2LocalCost q T H 0 0 else 0) +
      (if i ∈ s1 then gate2LocalCost q T H 5343 1 else 0) +
      (if i ∈ s2e then gate2LocalCost q T H 5343 2 else 0) +
      (if i ∈ s2r then gate2LocalCost q T H 5532 2 else 0) +
      (if i ∈ s3 then gate2LocalCost q T H 6697 3 else 0) +
      (if i ∈ Joint47 f then gate2LocalCost q T H 10686 1-gate2LocalCost q T H 5343 1 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    by_cases hj : i ∈ Joint47 f
    · have hki := joint_one47 hj
      have nr := notreg (by omega)
      simp [s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
    interval_cases hki : f.k i
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
    · by_cases hr : i ∈ regular f <;> simp [s0, s1, s2e, s2r, s3, hki, hr, gate2Depth,hj]
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem gate2_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5550000)
    (L:ℕ) (Az : Finset I) (low:L≤(Az.filter fun i=>f.k i=0).card) (many : A6430 ≤ Az.card) (forced : three f ⊆ Az) (joint:Joint47 f ⊆ Az)
    :
    gate2Weight f L < ∑ i : I, if i ∈ Az then 2 * fitOrder (gate2Depth f i) (f.k i) 7361 else 2 * gate2Miss f i := by
  have hsplit (i : I) :
      ((if i ∈ Az then 2 * fitOrder (gate2Depth f i) (f.k i) 7361 else 2 * gate2Miss f i : ℕ) : ℤ) =
        (if i ∈ regular f then (378 : ℤ) else 0) +
        (if i ∈ three f then (2708 : ℤ) else 0) +
        (if i ∈ Az then (10686 : ℤ) + (if f.k i = 0 then 4036 else 0) else 0) +
        (if i ∈ Joint47 f then (10686:ℤ) else 0) := by
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    by_cases hj : i ∈ Joint47 f
    · have hki := joint_one47 hj
      have nr := notreg (by omega)
      have hA:=joint hj
      simp [hA,nr,three,hki,gate2Depth,fitOrder,hj]
    by_cases hA : i ∈ Az
    · interval_cases hki : f.k i
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, fitOrder,hj]
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, fitOrder,hj]
      · by_cases hr : i ∈ regular f <;> simp [hA, hr, three, hki, gate2Depth, fitOrder,hj]
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, fitOrder,hj]
    · have n3 : i ∉ three f := fun h3 => hA (forced h3)
      by_cases hr : i ∈ regular f <;> simp [hA, hr, n3, gate2Miss,hj]
  have hsum : ((∑ i : I, if i ∈ Az then 2 * fitOrder (gate2Depth f i) (f.k i) 7361 else 2 * gate2Miss f i : ℕ) : ℤ) =
      378 * ((regular f).card : ℤ) + 2708 * ((three f).card : ℤ) + 10686 * (Az.card : ℤ) +
      4036 * ((Az.filter fun i => f.k i = 0).card : ℤ) + 10686*((Joint47 f).card:ℤ) := by
    rw [Nat.cast_sum]
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring

  apply Int.ofNat_lt.mp
  rw [hsum]
  unfold gate2Weight A6430 at *
  omega

theorem gate2_rooms_aux (wf nr n₃ L M:ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5550000)
    (hnr : 2097152 - 7152 - 179966 ≤ nr) :
    let W := 10686 * 1479141 + 378 * nr + 4036 * L + 2708 * n₃ + 10686*M - 1
    1048575 * 15757 ≤ W ∧ 1048575 * 15752 ≤ W - wf ∧ wf ≤ W := by
  dsimp only; omega

theorem gate2_wmax_aux (wf nr n₃ L M Wq : ℕ) (hwfLo : 5242874 ≤ wf) (hwfHi : wf ≤ 5550000)
    (hn₃ : n₃ ≤ 5070) (hL:L≤680) (hM:M≤7152)
    (hwt : Wq + 378 * nr ≤
      (10686 * 1479141 + 378 * nr + 4036 * L + 2708 * n₃ + 10686*M -1) +
        2364 * (wf - 1048574)) :
    Wq ≤ 26598693830 := by
  omega

def gateWitness (q : ℕ) : CapWitness :=
  ⟨true,720,8511584994,200,178,430388,9072602184,(if q=1 then 8511686460 else 17023372920),0,0⟩

open B6407NativeLabelAssembly
theorem pay47 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Gate2Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (1650000000000000000*q) := by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (1649999999900000000*q) :=
    SliceTicket.lineOrder Q 5343 25213 (181814826*q) 26598693830 154693960
      (gateWitness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S \ E,fun _ => 1649999999900000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one]; omega

end JointNear47
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace JointNear47

theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5550000)
    (height : mixed q f.F ≤ 41 * q) (kcap : ∀ i, f.k i ≤ 3)
    (lower : 5*q ≤ mixed q f.F) (n0 : count f.k 0 ≤ 680)
    (pCap : count f.k 0 + count f.k 1 ≤ 7152)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 179966)
    (vCap : (three f).card ≤ 5070)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, A6430 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (joint:∀z∈S,Joint47 f ⊆ Az z)
    (L:ℕ) (hL:L≤ count f.k 0)
    (low:∀ z∈S,L≤((Az z).filter fun i=>f.k i=0).card)
    (unitfit:∀ z∈S,∀ i,f.k i=0 → i∈Az z → (fibre f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z ≠ 0)
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 64000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      (100000*(f.WF-5242874)+211665*count f.k 0+130422*count f.k 1+295459*L+200000*(Joint47 f).card ≤ 29987053000+119748*count f.k 3) := by
  let exc2 := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  have h3eq : (three f).card = count f.k 3 := rfl
  have hpart : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exc2.card = 2097152 := by
    have hp : ∀ i : I,
        (if f.k i = 0 then 1 else 0) + (if f.k i = 1 then 1 else 0) +
        (if f.k i = 3 then 1 else 0) + (if i ∈ regular f then 1 else 0) +
        (if f.k i = 2 ∧ i ∉ regular f then 1 else 0) = 1 := by
      intro i
      have hk := kcap i
      have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
      interval_cases hki : f.k i
      · simp [notreg (by decide)]
      · simp [notreg (by decide)]
      · by_cases hr : i ∈ regular f <;> simp [hr]
      · simp [notreg (by decide)]
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i (_ : i ∈ Finset.univ) => hp i)
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, BinaryLargeGap.index_card] at hs
    have hreg : (Finset.univ.filter fun i : I => i ∈ regular f) = regular f := by ext i; simp
    rw [hreg] at hs
    exact hs
  by_cases hpass : Gate2Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card L (Joint47 f).card
  · left
    let H := mixed q f.F
    let T := 181717902 * q
    let W := gate2Weight f L
    have capM : (Joint47 f).card≤7152 := by
      have l : (Joint47 f).card≤ count f.k 1 := Finset.card_le_card
        (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,joint_one47 hi⟩)
      omega
    have hWint : (W : ℤ) =
        10686 * A6430 - 1 + 378 * ((regular f).card : ℤ) +
        4036 * L + 2708 * (count f.k 3 : ℤ) + 10686*((Joint47 f).card:ℤ) := by
      dsimp only [W, gate2Weight, A6430]
      rw [h3eq]
      omega
    have hWFint : ((f.WF - 5242874 : ℕ) : ℤ) + 5242874 = (f.WF : ℤ) := by omega
    have hp0 : 0 < gate2ExactMargin q W f.WF (5 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card := by
      have he := gate2_exact_endpoint q hq false (f.WF - 5242874 : ℕ) L (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card hpart
      rw [ite_eq_right Bool.false_ne_true, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.1
    have hp1 : 0 < gate2ExactMargin q W f.WF (41 * q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card := by
      have he := gate2_exact_endpoint q hq true (f.WF - 5242874 : ℕ) L (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card hpart
      rw [ite_eq_left rfl, ← hWint, hWFint] at he
      exact he.symm ▸ hpass.2
    have hpos : 0 < gate2ExactMargin q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card :=
      gate2_endpoint_positive q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (Joint47 f).card
        (by rcases hq with rfl | rfl <;> decide) lower height hp0 hp1
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 179966 := by rw [← h3eq]; exact evCap
    have hRegLo : 2097152 - 7152 - 179966 ≤ (regular f).card := by omega
    obtain ⟨hsr, hcr, hWle⟩ := gate2_rooms_aux f.WF (regular f).card (three f).card L (Joint47 f).card wfLo wfHi hRegLo
    have hrt : q * 15757 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 15752 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate2LocalCost q T H (gate2Depth f i) (f.k i) =
          (Fintype.card (Seeds (gate2Depth f i) 2364 q T) : ℤ) -
            Fintype.card (Seeds (gate2Depth f i - f.k i) 2363 q (T - H)) := by
      have hd : gate2Depth f i ≤ 10686 := by unfold gate2Depth; split_ifs <;> omega
      have hr1 : q * (2364 + 2 * gate2Depth f i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (2363 + 2 * (gate2Depth f i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate2Depth f i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate2Depth f i) 2364 q T hr1
      have b := seeds_exact (gate2Depth f i - f.k i) 2363 q (T - H) hr2
      unfold gate2LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 2364 q T 15757 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 2363 q (T - H) 15752 (by decide) hcr).2
    have hse := gate2_src_linear_eq W q T hsr hrt
    have hce := gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    let R := ↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hRdepth (r : R) : gate2Depth f r.val = 5532 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hTestsSum :
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2364 189 15757 (T + 2364 * H))) =
          (regular f).card * (feeRows 5532 2364 189 15757 * (T + 2364 * H + 1)) := by
      have heq (r : R) :
          Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2364 189 15757 (T + 2364 * H)) =
            feeRows 5532 2364 189 15757 * (T + 2364 * H + 1) := by
        rw [hRdepth r, B6402RegularSystem.card_tests 5532 2364 189 15757 _ (by decide) (by decide)]
        rfl
      simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRcard]
    have hx : Fintype.card ({i : I // f.k i = 0} × Box 7361 (T+17086*H)) =
        count f.k 0 * (27095841 * (T+17086*H+1)) := by
      rw [Fintype.card_prod,box_card,Fintype.card_subtype]
      rfl
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 2364 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 2364 189 15757 (T + 2364 * H))) +
          Fintype.card ({i : I // f.k i = 0} × Box 7361 (T+17086*H)) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 2363 q (T - H) 15752) <
        Fintype.card (TotalSlots wY W 2364 q T 15757) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 2363 q (T - H)) := by
      rw [f.fw, hTestsSum,hx]
      have hlin : (linearDimension wY (W - f.WF) 2363 q (T - H) 15752 2 : ℤ) +
          2 * ((∑ i, gate2LocalCost q T H (gate2Depth f i) (f.k i)) +
            ((regular f).card : ℤ) * (feeRows 5532 2364 189 15757 : ℤ) * ((T : ℤ) + 2364 * H + 1) +
            (count f.k 0:ℤ)*27095841*((T:ℤ)+17086*H+1)) <
          (linearDimension wY W 2364 q T 15757 1 : ℤ) := by
        rw [gate2_local_cost_grouped f T H kcap]
        change (linearDimension 1048575 (W - f.WF) 2363 q (T - H) 15752 2 : ℤ) + _ <
          (linearDimension 1048575 W 2364 q T 15757 1 : ℤ)
        rw [hse, hce]
        unfold gate2ExactMargin at hpos
        dsimp only [T, H, W, exc2] at hpos ⊢
        linarith only [hpos]
      simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
      have hcast : (((regular f).card * (feeRows 5532 2364 189 15757 * (T + 2364 * H + 1)) : ℕ) : ℤ) =
          ((regular f).card : ℤ) * (feeRows 5532 2364 189 15757 : ℤ) * ((T : ℤ) + 2364 * H + 1) := by
        push_cast; ring
      have hcast2 : (((count f.k 0 * (27095841 * (T+17086*H+1)) : ℕ) : ℤ)) =
          (count f.k 0:ℤ)*27095841*((T:ℤ)+17086*H+1) := by
        push_cast; ring
      omega
    have law (i:I) (_ : f.k i=0) (G:ContactPoly (Polynomial K)) (gd:G.natDegree≤2364)
        (gi:contactDeriv G=0) (gz:mixed q G≤ T)
        (tests:TangentTests f.F G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 2364 7361) :
        PowerLaw f.F G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 2364 7361 := by
      have room:T+2364*H+H< Fintype.card K := by
        rw [BF64.card_ext3]
        unfold T H
        rcases hq with rfl|rfl <;> omega
      exact power_law f.F G _ _ (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i)
        (show mixed q f.F ≤ H from le_rfl) gz room f.slope gd (by decide) f.invariant gi tests
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := capture47
      (w := wY) (W := W) (WF := f.WF) (s := 2364) (q := q) (T := T) (H := H) (J := 15757) (d := 7361)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 189) (regular f) 189
      (fun i hi => ⟨⟨i, hi⟩, rfl, rfl⟩)
      (fun i hi => by
        by_cases hr : i ∈ regular f
        · exact ⟨⟨i, hr⟩, rfl, by simp [gate2Miss, hr]⟩
        · exact (hi (by simp [gate2Miss, hr])).elim)
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => (Finset.mem_filter.mp r.property).2.1)
      (fun r => (Finset.mem_filter.mp r.property).2.2) law hsurp
    have hEcard : E.card ≤ 2097152 * (41 * q) := by
      have hRle : Fintype.card R ≤ 2097152 := by
        rw [hRcard]; exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
      exact exc.trans (Nat.mul_le_mul hRle height)
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 181814826 * q := by
      intro j a
      have : T + 2364 * H ≤ 181814826 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 26598693830 := by
      have h1 : weightedSupportDegree Q wY + 378 * (regular f).card ≤
          W + 2364 * (f.WF - 1048574) := by simpa only [show wY - 1 = 1048574 by decide] using wt
      exact gate2_wmax_aux f.WF (regular f).card (three f).card L (Joint47 f).card (weightedSupportDegree Q wY) wfLo wfHi vCap (hL.trans n0) capM h1
    have hRoot : ∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      exact roots z he (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i)
        (unitfit z hz) (gate2_load f kcap wfLo wfHi L (Az z) (low z hz) (many z hz) (forced z hz) (joint z hz))
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (5343 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 154693960 := by
      intro z hz
      have hsite (i : I) (hi:i∈Az z) :
          (10686 : ℤ) + 2364 * B6402ResidualGap.charge (f.k i) +
            (if i ∈ three f then (2708 : ℤ) else 0) + (if i ∈ Joint47 f then (10686:ℤ) else 0) - (if f.k i=0 then (961 : ℤ) else 0) ≤
            lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
        have o := ord i (fun hk h => unitfit z hz i hk hi (by rw [h, eval_zero]))
        have hk := kcap i
        have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
        unfold payOrder resultantOrder gate2Depth at o
        unfold B6402ResidualGap.charge
        rw [min_eq_left hk]
        by_cases hj : i ∈ Joint47 f
        · have h:=joint_one47 hj
          have nr:=notreg (by omega)
          simp [h,hj,three,nr] at o ⊢
          omega
        interval_cases h : f.k i
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
        · by_cases hr : i ∈ regular f <;> simp [h, hr, three,hj] at o ⊢ <;> omega
        · have nr := notreg (by decide); simp [h, nr, three,hj] at o ⊢; omega
      have hsumL := Finset.sum_le_sum (fun i hi => hsite i hi)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (forced z hz),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (joint z hz),
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at hsumL
      simp only [nsmul_eq_mul] at hsumL
      have hcg := charge_gap_identity f kcap (Az z)
      have hgg := gapHi z hz
      rw [← hcg] at hgg
      have hfl : wY - 1 ≤ f.WF := f.lower
      have hintW : (weightedSupportDegree Q wY : ℤ) + 378 * ((regular f).card : ℤ) ≤
          (10686 * A6430 - 1 + 378 * ((regular f).card : ℤ) +
            4036 * L + 2708 * ((three f).card : ℤ) + 10686*((Joint47 f).card:ℤ)) +
          2364 * ((f.WF : ℤ) - 1048574) := by
        have := Int.ofNat_le.mpr wt
        push_cast [Nat.cast_sub hfl] at this
        rw [hWint, ← h3eq, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
        linarith only [this]
      push_cast at hsumL ⊢
      change _ ≤ (154693960 : ℤ)
      dsimp only [A6430] at hintW ⊢
      have aa : ((Az z).filter fun i=>f.k i=0).card ≤ count f.k 0 := by
        apply Finset.card_le_card
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      omega
    exact ⟨Q, E, qn, qd, hEcard, hSeed, hWmax, hRoot, hDef⟩
  · right
    exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card L (Joint47 f).card hpass

end JointNear47
end
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
