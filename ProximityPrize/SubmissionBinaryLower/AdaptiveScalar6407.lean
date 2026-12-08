import ProximityPrize.SubmissionBinaryLower.UniformUpperScalar6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407AdaptiveScalar

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402OrderProfile
open B6407HybridP64 (A)
open B6401FactorBound (G_val cLiftZ)
open B6402HardAuxiliary B6402DimensionBudget B6402InterpolationPrice
open B6407UniformUpperBudget B6407UniformUpperScalar
open B6407HardScalarResidual (fits)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def rankLoss (k : ℕ) : ℤ :=
  (rankKerD (mi M B k) Slope:ℤ)-(rankKerD (mi M B k-k) (Slope-1):ℤ)

def width (n₂ : ℕ) : ℕ := 2*((M-B)*A+B*n₂)-1

/-- The seed-free ticket's arithmetic test on the four site counts. -/
def ProfilePaid (WF n₀ n₁ n₂ n₃ : ℕ) : Prop :=
  let W₀ := width n₂
  (n₀:ℤ)*rankLoss 0+(n₁:ℤ)*rankLoss 1+(n₂:ℤ)*rankLoss 2+(n₃:ℤ)*rankLoss 3+
    (n₂:ℤ)*421504 <
    (varsKerDExact wY W₀ Slope:ℤ)-(varsKerDExact wY (W₀-WF) (Slope-1):ℤ)

noncomputable def Covered {u : I→K} (f : Model u (fun _=>0) 1) : Prop :=
  ProfilePaid f.WF (count f.k 0) (count f.k 1) (count f.k 2) (count f.k 3)

private theorem order_cap {u : I→K} (f : Model u (fun _=>0) 1) (i : I) : f.k i≤3 :=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)

private theorem marked_count {u : I→K} (f : Model u (fun _=>0) 1) :
    (marked f.k).card=count f.k 2 := by
  apply congrArg Finset.card
  ext i
  simp only [marked,count,Finset.mem_filter,Finset.mem_univ,true_and,min_eq_left (order_cap f i)]

private theorem price_misses (a b c : ℕ) (eq : (a:ℤ)+(b:ℤ)=(c:ℤ)) :
    (a:ℤ)*421504+(b:ℤ)*159680≤(c:ℤ)*421504 := by
  omega

attribute [local irreducible] varsKerDExact rankKerD rankLoss

private theorem pays {u : I→K} (f : Model u (fun _=>0) 1) (covered : Covered f) :
    Paid f (width (marked f.k).card) := by
  have z := partition (F:=K) (D:=I) f.k BinaryIRSProfile.domain f.F
  have sum : ((regular f.k BinaryIRSProfile.domain f.F).card:ℤ)+
      ((exceptional f.k BinaryIRSProfile.domain f.F).card:ℤ)=(count f.k 2:ℤ) := by
    rw [marked_count f] at z
    exact_mod_cast z
  have par := BinaryLargeGap.weighted_partition f.k Finset.univ rankLoss
  have trunc (i : I) : min (f.k i) 3=f.k i := min_eq_left (order_cap f i)
  simp_rw [trunc] at par
  have eq : (∑ i,rankLoss (f.k i))=(count f.k 0:ℤ)*rankLoss 0+(count f.k 1:ℤ)*rankLoss 1+
      (count f.k 2:ℤ)*rankLoss 2+(count f.k 3:ℤ)*rankLoss 3 := par
  have point (i : I) :
      localSize (mi M B (f.k i)) Slope 0 0-localSize (mi M B (f.k i)-f.k i) (Slope-1) 0 (0-0) =
        rankLoss (f.k i) := by
    simp only [rankLoss,localSize,Nat.cast_zero,zero_add,zero_mul,mul_one,sub_zero,Nat.sub_zero]
  let reg := (regular f.k BinaryIRSProfile.domain f.F).card
  let exc := (exceptional f.k BinaryIRSProfile.domain f.F).card
  have extra : (reg:ℤ)*421504+(exc:ℤ)*159680≤(count f.k 2:ℤ)*421504 :=
    price_misses reg exc (count f.k 2) sum
  let primary := (count f.k 0:ℤ)*rankLoss 0+(count f.k 1:ℤ)*rankLoss 1+
    (count f.k 2:ℤ)*rankLoss 2+(count f.k 3:ℤ)*rankLoss 3
  let W₀ := width (count f.k 2)
  let space := (varsKerDExact wY W₀ Slope:ℤ)-(varsKerDExact wY (W₀-f.WF) (Slope-1):ℤ)
  have rowPaid : primary+(reg:ℤ)*421504+(exc:ℤ)*159680<space := by
    calc
      _ = primary+((reg:ℤ)*421504+(exc:ℤ)*159680) := add_assoc _ _ _
      _ ≤ primary+(count f.k 2:ℤ)*421504 := add_le_add_right extra primary
      _ < _ := covered
  unfold Paid
  simp only [point,sourceSize,Nat.cast_zero,zero_add,zero_mul,mul_one,sub_zero,Nat.sub_zero,
    Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one,
    show regularCost J Slope M B=421504 by decide +kernel,
    show exceptionalCost Slope B=159680 by decide +kernel,Nat.cast_ofNat,marked_count f]
  rw [eq]
  exact rowPaid

theorem list_of_covered {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (covered : Covered f)
    (S : Finset (K[X])) (degree : ∀ P∈S,P.natDegree≤wY)
    (many : ∀ P∈S,A≤(fits u P).card) (roots : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤22778 := by
  let n := (marked f.k).card
  have cap : n≤2097152 := by
    have h := Finset.card_le_univ (marked f.k)
    rwa [BinaryLargeGap.index_card] at h
  have w : width n≤W := by
    change 2*(6336*1482269+64*n)-1≤19051748223
    omega
  have j : width n/(wY-1)≤J := (Nat.div_le_div_right w).trans (by decide +kernel)
  have load : width n<2*((M-B)*A+B*n) := by
    change 2*(6336*1482269+64*n)-1<2*(6336*1482269+64*n)
    omega
  exact list_with_budget F₀ f lift _ j load (pays f covered) S degree many roots

def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ B6407SpatialStationary.SpatialStationary f →
    B6407ScalarShell.SmallAlphabet F₀ f → ¬B6407RegularMissProtocol.UniformEven F₀ f → ¬UpperUniform f → ¬Covered f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (B6407ScalarConcentration.distant u anchor)).card≤660 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,B6407ScalarShell.LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) → False

theorem scalar_reduction (rest : RemainingScalar) : B6407UniformUpperScalar.RemainingScalar := by
  intro u F₀ f lift lo hi res outside spatial small notEven notUpper S anchor size mem near degree many shell roots gap dense
  by_cases covered : Covered f
  · have h := list_of_covered F₀ f lift covered S degree many roots
    omega
  · exact rest u F₀ f lift lo hi res outside spatial small notEven notUpper covered S anchor size mem near degree many
      shell roots gap dense

theorem protocol_of_uncovered_scalar (labels : B6407LabelAlphabet.RemainingLabels)
    (band1b : B6407HardFactorResidual.Band1bLabels)
    (scalar : RemainingScalar) (band1bS : B6407HardScalarResidual.Band1bScalar) : ProtocolClaim 6408 78705137 268435456 :=
  B6407UniformUpperScalar.protocol_outside_uniform_tickets labels band1b (scalar_reduction scalar) band1bS

end ProximityPrize.SubmissionBinaryLower.B6407AdaptiveScalar
