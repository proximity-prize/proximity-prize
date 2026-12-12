import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfileBudget6407
import ProximityPrize.SubmissionBinaryLower.Band1Moments6410
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.ScalarEquation

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410Band1b

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6410HybridP64 (A)
open B6407HybridP64 (linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

open B6407MixedTotal (regular three)

noncomputable def weight {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2*(3000*A+100*(regular f).card+1050*(three f).card)-1

noncomputable def primaryDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  3000+(if i∈regular f then 100 else 0)+(if i∈three f then 1050 else 0)

noncomputable def missDepth {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i∈regular f then 100 else 0

/-- The dimension inequality for the Band 1b mixed total-degree ticket (64.10, `s=700, br=100, J=8680`). -/
def Surplus {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  let H := mixed q f.F
  let T := 100000000*q
  (∑ i,Fintype.card (Seeds (primaryDepth f i) 700 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3100 700 100 8680 (T+700*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 699 q (T-H) 8675) <
    Fintype.card (TotalSlots wY (weight f) 700 q T 8680)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 699 q (T-H))

end ProximityPrize.SubmissionBinaryLower.B6410Band1b

namespace ProximityPrize.SubmissionBinaryLower.B6410Band1b

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402PrimarySystem
open B6402HardFactor B6402MixedDegree B6402SeedCoordinates B6402FilteredJets B6402LocalMoments
open B6407TotalDegree
open B6407GateOrdinary (count)
open scoped Classical BigOperators
open B6407MixedTotal (regular three)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 700 : ℤ)*(T+1) - q*(localMoment m 700) -
    ((rankKerD (m-k) 699 : ℤ)*((T:ℤ)-H+1) - q*(localMoment (m-k) 699))

def groupedLocalCost (q T H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let c := localCost q T H 3000 2
  2097152*c+(n₀:ℤ)*(localCost q T H 3000 0-c)+
    n₁*(localCost q T H 3000 1-c)+n₃*(localCost q T H 4050 3-c)+
    nᵣ*(localCost q T H 3100 2-c)

private theorem sum_ite_card_local {J : Type} [Fintype J] [DecidableEq J]
    (p : J → Prop) [DecidablePred p] (c : ℤ) :
    (∑ i : J, if p i then c else 0) = ((Finset.univ.filter p).card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem sum_ite_mem_card_local {J : Type} [Fintype J] [DecidableEq J]
    (S : Finset J) (c : ℤ) :
    (∑ i : J, if i ∈ S then c else 0) = (S.card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem local_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,localCost q T H (primaryDepth f i) (f.k i)) =
      groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card := by
  classical
  let c := localCost q T H 3000 2
  have p (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      c+(if f.k i=0 then localCost q T H 3000 0-c else 0)+
      (if f.k i=1 then localCost q T H 3000 1-c else 0)+
      (if f.k i=3 then localCost q T H 4050 3-c else 0)+
      (if i∈regular f then localCost q T H 3100 2-c else 0) := by
    have h := kcap i
    interval_cases k : f.k i <;>
      simp [primaryDepth,regular,three,k,c] <;>
      split_ifs <;> simp [c]
  simp only [p,Finset.sum_add_distrib]
  rw [sum_ite_mem_card_local (regular f),sum_ite_card_local,sum_ite_card_local,sum_ite_card_local,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card]
  rfl

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J→ℕ) :
    (∑ i : J,((f i:ℤ)-(g i:ℤ))) = (((∑ i : J,f i):ℕ):ℤ)-(((∑ i : J,g i):ℕ):ℤ) := by
  simp only [Finset.sum_sub_distrib,Nat.cast_sum]

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv≤2*V) (hi : 2*C≤lc)
    (b : (lc:ℤ)+2*((P:ℤ)-A+R)<lv) : P+R+C<V+A := by omega

theorem surplus_of_linear_budget {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (sourceRoom : wY*8680≤weight f) (cofactorRoom : wY*8675≤weight f-f.WF)
    (budget : let T := 100000000*q
              let H := mixed q f.F
      (linearDimension wY (weight f-f.WF) 699 q (T-H) 8675 2 : ℤ)+
          2*((∑ i,localCost q T H (primaryDepth f i) (f.k i))+
            (regular f).card*(B6407TotalDegree.feeRows 3100 700 100 8680)*(T+700*H+1)) <
        (linearDimension wY (weight f) 700 q T 8680 1 : ℤ)) :
    Surplus f := by
  classical
  let H := mixed q f.F
  let T := 100000000*q
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have depth (i : I) : primaryDepth f i≤4150 := by
    unfold primaryDepth
    split_ifs <;> decide
  have room1 (i : I) : q*(700+2*primaryDepth f i)≤T+1 := by
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (depth i)) 700)
    rcases hq with rfl|rfl <;> dsimp [T] at * <;> omega
  have room2 (i : I) : q*(699+2*(primaryDepth f i-f.k i))≤T-H+1 := by
    have h := (Nat.sub_le (primaryDepth f i) (f.k i)).trans (depth i)
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 699)
    rcases hq with rfl|rfl <;> dsimp [T,H] at * <;> omega
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 700 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i-f.k i) 699 q (T-H)) := by
    have a := seeds_exact (primaryDepth f i) 700 q T (room1 i)
    have b := seeds_exact (primaryDepth f i-f.k i) 699 q (T-H) (room2 i)
    unfold localCost
    zify [hT] at a b
    omega
  have low := (linearDimension_bounds wY (weight f) 700 q T 8680 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (weight f-f.WF) 699 q (T-H) 8675 (by decide) cofactorRoom).2
  dsimp only at budget
  change (linearDimension wY (weight f-f.WF) 699 q (T-H) 8675 2 : ℤ)+
          2*((∑ i,localCost q T H (primaryDepth f i) (f.k i))+
            (regular f).card*(B6407TotalDegree.feeRows 3100 700 100 8680)*(T+700*H+1)) <
        (linearDimension wY (weight f) 700 q T 8680 1 : ℤ) at budget
  simp only [local_eq] at budget
  rw [sum_int_sub] at budget
  unfold Surplus
  change (∑ i,Fintype.card (Seeds (primaryDepth f i) 700 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 3100 700 100 8680 (T+700*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 699 q (T-H) 8675) <
    Fintype.card (TotalSlots wY (weight f) 700 q T 8680)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 699 q (T-H))
  rw [B6402RegularSystem.card_tests 3100 700 100 8680 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  change _+2*(_- _+(((regular f).card*(feeRows 3100 700 100 8680*(T+700*H+1)):ℕ):ℤ)) < _
  push_cast
  rw [←mul_assoc ((regular f).card:ℤ)]
  push_cast at budget
  exact budget

end ProximityPrize.SubmissionBinaryLower.B6410Band1b
namespace ProximityPrize.SubmissionBinaryLower.B6410Band1b

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6402HardFactor B6402MixedDegree
open B6407GateOrdinary (count)
open B6407TotalDegree B6402LocalMoments B6401ContactKerD
open scoped BigOperators
open B6407MixedTotal (regular three)
open B6410Band1Moments (source_moments cofactor_moments)
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxRecDepth 6000

private theorem local_3000_700 : rankKerD 3000 700 = 5627718050 ∧ localMoment 3000 700 = 12619710211975 := by decide +kernel
private theorem local_3000_699 : rankKerD 3000 699 = 5620570400 ∧ localMoment 3000 699 = 12601651192075 := by decide +kernel
private theorem local_2999_699 : rankKerD 2999 699 = 5616618050 ∧ localMoment 2999 699 = 12589064144425 := by decide +kernel
private theorem local_2998_699 : rankKerD 2998 699 = 5612667099 ∧ localMoment 2998 699 = 12576485487977 := by decide +kernel
private theorem local_4050_700 : rankKerD 4050 700 = 10556287325 ∧ localMoment 4050 700 = 31033835714125 := by decide +kernel
private theorem local_4047_699 : rankKerD 4047 699 = 10526211422 ∧ localMoment 4047 699 = 30920698165833 := by decide +kernel
private theorem local_3100_700 : rankKerD 3100 700 = 6030558100 ∧ localMoment 3100 700 = 13923131700275 := by decide +kernel
private theorem local_3098_699 : rankKerD 3098 699 = 6014687249 ∧ localMoment 3098 699 = 13876340019277 := by decide +kernel

def exactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let T := 100000000*q
  ((W+1)*(((T:ℤ)+1)*5836041-q*26334673890) -
    (((T:ℤ)+1)*27613878661694850-q*160126753795103198775)) -
  ((W-WF+2)*(((T:ℤ)-H+1)*5824562-q*26266891344) -
    (((T:ℤ)-H+1)*27542803585327462-q*159622071371246068219)) -
  2*(groupedLocalCost q T H n₀ n₁ n₃ nᵣ+
    nᵣ*(feeRows 3100 700 100 8680)*(T+700*H+1))

/-- The integer margin at the endpoints of the mixed-height window. -/
def encodedMargin (q : ℕ) (upper : Bool) (WF n₀ n₁ n₃ nₑ : ℤ) : ℤ :=
  if q=1 then
    if upper = false then
      -3215704466011650389142+582429909810408*WF+1580616719600096*n₀+790171925314196*n₁-594383986949546*n₃+6914234700*nₑ
    else
      -3215655104712052172538+582429321529646*WF+1580625054251194*n₀+790181058339994*n₁-594131202184692*n₃+16845352600*nₑ
  else
    if upper = false then
      -6431408899865532601230+1164859813796254*WF+3161233423393590*n₀+1580343842726490*n₁-1188767967955088*n₃+13828469400*nₑ
    else
      -6431310177266336168022+1164858637234730*WF+3161250092695786*n₀+1580362108778086*n₁-1188262398425380*n₃+33690705200*nₑ

attribute [local irreducible] rankKerD localMoment

theorem exact_endpoint (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool)
    (W WF : ℤ) (n₀ n₁ n₃ nᵣ nₑ : ℕ)
    (partition : n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (weight : W=2*(3000*1481627+100*(nᵣ:ℤ)+1050*(n₃:ℤ))-1) :
    exactMargin q W WF ((if upper then 106 else 5)*q) n₀ n₁ n₃ nᵣ=
      encodedMargin q upper WF n₀ n₁ n₃ nₑ := by
  rw [weight]
  have part : (nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ := by omega
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [exactMargin,encodedMargin,groupedLocalCost,localCost,feeRows,
      local_3000_700.1, local_3000_700.2, local_3000_699.1, local_3000_699.2, local_2999_699.1, local_2999_699.2, local_2998_699.1, local_2998_699.2, local_4050_700.1, local_4050_700.2, local_4047_699.1, local_4047_699.2, local_3100_700.1, local_3100_700.2, local_3098_699.1, local_3098_699.2,part] <;>
    ring

theorem endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ : ℕ)
    (hp : 0<q) (lo : 5*q≤H) (hi : H≤106*q)
    (p : 0<exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ)
    (p' : 0<exactMargin q W WF (106*q) n₀ n₁ n₃ nᵣ) :
    0<exactMargin q W WF H n₀ n₁ n₃ nᵣ := by
  have eq : (101*(q:ℤ))*exactMargin q W WF H n₀ n₁ n₃ nᵣ =
      ((106*(q:ℤ))-H)*exactMargin q W WF (5*q) n₀ n₁ n₃ nᵣ +
      ((H:ℤ)-5*q)*exactMargin q W WF (106*q) n₀ n₁ n₃ nᵣ := by
    unfold exactMargin groupedLocalCost localCost
    push_cast
    ring
  by_contra! n
  have left : 101*(q:ℤ)*exactMargin q W WF H n₀ n₁ n₃ nᵣ≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) n
  have lop : 0≤(H:ℤ)-5*q := by omega
  have hip : 0≤106*(q:ℤ)-H := by omega
  have either : 0<(H:ℤ)-5*q ∨ 0<106*(q:ℤ)-H := by omega
  rcases either with a|a
  · have a0 := mul_pos a p'
    have a1 := mul_nonneg hip p.le
    omega
  · have a0 := mul_pos a p
    have a1 := mul_nonneg lop p'.le
    omega

private theorem source_linear_eq (W q T : ℕ) (h : 1048575*8680≤W) (r : q*8680≤T+1) :
    (linearDimension 1048575 W 700 q T 8680 1 : ℤ) =
      ((W:ℤ)+1)*(((T:ℤ)+1)*5836041-q*26334673890)-
        (((T:ℤ)+1)*27613878661694850-q*160126753795103198775) := by
  have ss := dimension_eq_moments 1048575 W 700 q T 8680 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [source_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

private theorem cofactor_linear_eq (W WF q T H : ℕ) (hW : WF≤W) (hT : H≤T)
    (h : 1048575*8675≤W-WF) (r : q*8675≤T-H+1) :
    (linearDimension 1048575 (W-WF) 699 q (T-H) 8675 2 : ℤ) =
      ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*5824562-q*26266891344)-
        (((T:ℤ)-H+1)*27542803585327462-q*159622071371246068219) := by
  have cs := dimension_eq_moments 1048575 (W-WF) 699 q (T-H) 8675 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [cofactor_moments] at cs
  dsimp only at cs
  zify [hW,hT] at cs
  linear_combination cs

private theorem endpoint_cofactor_room (q H : ℕ) (hq : q=1 ∨ q=2)
    (hi : H≤106*q) : q*8675≤100000000*q-H+1 := by
  rcases hq with rfl|rfl <;> omega

theorem surplus_of_exact_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (kcap : ∀ i,f.k i≤3)
    (sourceRoom : wY*8680≤weight f) (cofactorRoom : wY*8675≤weight f-f.WF)
    (pos : 0<exactMargin q (weight f) f.WF (mixed q f.F) (count f.k 0)
      (count f.k 1) (count f.k 3) (regular f).card) : Surplus f := by
  classical
  let T := 100000000*q
  let H := mixed q f.F
  let W := weight f
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hW : f.WF≤W := by
    have c : 1≤W-f.WF := (by decide : 1≤wY*8675).trans cofactorRoom
    omega
  have rt : q*8680≤T+1 := by rcases hq with rfl|rfl <;> decide
  have rc : q*8675≤T-H+1 := endpoint_cofactor_room q H hq height
  apply surplus_of_linear_budget hq f height sourceRoom cofactorRoom
  dsimp only
  rw [local_cost_grouped f _ _ kcap]
  have se := source_linear_eq W q T sourceRoom rt
  have ce := cofactor_linear_eq W f.WF q T H hW hT cofactorRoom rc
  change (linearDimension 1048575 (W-f.WF) 699 q (T-H) 8675 2:ℤ)+
    2*(groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card+
      (regular f).card*(feeRows 3100 700 100 8680)*(T+700*H+1)) <
    (linearDimension 1048575 W 700 q T 8680 1:ℤ)
  rw [se,ce]
  unfold exactMargin at pos
  dsimp only [T,H,W] at pos ⊢
  linarith only [pos]

end ProximityPrize.SubmissionBinaryLower.B6410Band1b

namespace ProximityPrize.SubmissionBinaryLower.B6410Band1b

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6410HybridP64 (A)
open B6407HybridP64 (linePow arklibBoundPowQ)
open scoped Classical BigOperators
open B6407MixedTotal (regular three regular_capture_cleared)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2400
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem regular_enum {J : Type} [DecidableEq J] (S : Finset J) :
    ∃ reg : Fin S.card→J, (∀ r,reg r∈S) ∧ ∀ i∈S,∃ r,reg r=i := by
  let e : Fin S.card≃↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val,fun r => (e r).property,?_⟩
  intro i hi
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

private theorem regular_site {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i∈regular f) : f.k i=2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 ∧ primaryDepth f i=3100 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i∉three f := fun hd => by
    have eq := fibre.1.symm.trans (Finset.mem_filter.mp hd).2
    exact (by decide : (2:ℕ)≠3) eq
  exact ⟨fibre.1,fibre.2,by (simp only [primaryDepth,ite_eq_left h,ite_eq_right nt] <;> rfl)⟩

private theorem tests_const {R : Type} [Fintype R] (m : R→ℕ) (s J T : ℕ)
    (h : ∀ i,m i=3100) :
    (∑ i,Fintype.card (B6402RegularSystem.Tests (m i) s 100 J T)) =
      Fintype.card R*Fintype.card (B6402RegularSystem.Tests 3100 s 100 J T) := by
  simp only [h,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_univ]

private theorem model_equation_cleared {u₀ u₁ : I→K} {q : ℕ}
    (f : Model u₀ u₁ q) (s J T H : ℕ) (hs : 1≤s) (hT : H≤T) (height : mixed q f.F≤H)
    (surplus : (∑ i,Fintype.card (Seeds (primaryDepth f i) s q T))+
      (regular f).card*Fintype.card (B6402RegularSystem.Tests 3100 s 100 J (T+s*H))+
      Fintype.card (TotalSlots wY (weight f-f.WF) (s-1) q (T-mixed q f.F) (J-5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J)+
      ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) (s-1) q (T-H))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤J+4*s ∧
      E.card≤2097152*H ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤T+s*H) ∧
      weightedSupportDegree Q wY+2*100*(regular f).card≤weight f+s*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primaryDepth f i) (f.k i) s≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*100 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  let y := linePow u₀ u₁ q
  let R := Fin (regular f).card
  obtain ⟨reg,mem,onto⟩ := regular_enum (regular f)
  have facts (r : R) := regular_site f (reg r) (mem r)
  have num :
      (∑ i,Fintype.card (Seeds (primaryDepth f i) s q T))+
        (∑ r : R,Fintype.card (B6402RegularSystem.Tests (primaryDepth f (reg r)) s 100 J (T+s*H)))+
        Fintype.card (TotalSlots wY (weight f-wdeg wY f.F) (s-1) q (T-mixed q f.F) (J-5)) <
      Fintype.card (TotalSlots wY (weight f) s q T J)+
        (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) (s-1) q (T-H))) := by
    have eq := tests_const (fun r : R => primaryDepth f (reg r)) s J (T+s*H) (fun r => (facts r).2.2)
    rw [eq,show Fintype.card R=(regular f).card from Fintype.card_fin _,f.fw]
    exact surplus
  have cover (i : I) (hi : i∈regular f) : ∃ r : R,reg r=i ∧ 100=100 := by
    obtain ⟨r,hr⟩ := onto i hi
    exact ⟨r,hr,rfl⟩
  have marks (i : I) (hi : missDepth f i≠0) :
      ∃ r : R,reg r=i ∧ 100=missDepth f i := by
    by_cases hh : i∈regular f
    · obtain ⟨r,hr⟩ := onto i hh
      exact ⟨r,hr,by simp only [missDepth,ite_eq_left hh]⟩
    · exact (hi (by simp only [missDepth,ite_eq_right hh])).elim
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,cap⟩ := regular_capture_cleared
    (w:=wY) (W:=weight f) (WF:=f.WF) (s:=s) (q:=q) (T:=T) (H:=H) (J:=J)
    (by decide) hs hT BinaryIRSProfile.domain y
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (primaryDepth f) (missDepth f)
    reg (fun _ => 100) marks (regular f) (three f) 3000 100 1050 A
    (by decide) (by decide) cover (fun _ => rfl) (fun _ => rfl) le_rfl f.fc f.F f.eq height f.irreducible f.slope f.invariant
    f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd (fun r => (facts r).1) (fun r => (facts r).2.1) num
  have r := Finset.card_le_univ (regular f)
  rw [BinaryLargeGap.index_card] at r
  rw [show Fintype.card R=(regular f).card from Fintype.card_fin _] at ec
  have exc : E.card≤2097152*H := ec.trans (Nat.mul_le_mul_right H r)
  refine ⟨Q,E,proper,qcap,exc,sc,wt,ordQ,?_⟩
  intro z P Az safe
  exact cap z safe P Az

/-- Native P64 interpolation and cleared capture for the Band 1b total-degree ticket. -/
theorem capturing_equation_cleared {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q) (surplus : Surplus f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤11740 ∧
      E.card≤2097152*(106*q) ∧ (∀ j a,((Q.coeff j).coeff a).natDegree≤100074200*q) ∧
      weightedSupportDegree Q wY+2*100*(regular f).card≤weight f+700*(f.WF-(wY-1)) ∧
      (∀ i,resultantOrder (primaryDepth f i) (f.k i) 700≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*100 else 0)) ∧
      ∀ (z : K) (P : K[X]) (Az : Finset I),z∉E →
        P.natDegree≤wY → evalContact (evalZContact f.F z) P=0 →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        A≤Az.card → three f⊆Az → BCHKSSubstitutionVanish.triEval Q z P=0 := by
  let H := mixed q f.F
  let T := 100000000*q
  have ht : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  obtain ⟨Q,E,n,d,loss,sc,wt,ordQ,cap⟩ := model_equation_cleared f 700 8680 T H (by decide) ht le_rfl surplus
  refine ⟨Q,E,n,d.trans (by decide),loss.trans (Nat.mul_le_mul_left _ height),?_,wt,ordQ,cap⟩
  intro j a
  have h1 := (sc j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 700 height) T)
  exact h1.trans (by dsimp [T]; rcases hq with rfl|rfl <;> omega)

end ProximityPrize.SubmissionBinaryLower.B6410Band1b

namespace ProximityPrize.SubmissionBinaryLower.B6410Band1b

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407LabelFibre (exceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem
open B6407NativeLabelAssembly B6407TotalDegree B6407MixedGradedShear
open B6410HybridP64 (A)
open B6407HybridP64 (linePow BadOn6407)
open B6401FactorBound (G_val)
open scoped Classical BigOperators
open B6407MixedTotal (regular three)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem order_at (k r t l : ℕ) (hk : k≤3)
    (eq : resultantOrder (3000+r+t) k 700≤l+2*r) :
    (2*3000:ℤ)+2*t+700*(2*(k:ℤ)-1)≤l := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight_aux (d r t wf wfCap wpCap cA : ℕ) (hc : 1≤cA)
    (hi : wf≤wfCap) (ht : t≤21142)
    (wt : d+2*100*r≤2*(cA+100*r+1050*t)-1+700*wf)
    (room : 2*(cA+1050*21142)-1+700*wfCap≤wpCap) : d≤wpCap := by
  omega

theorem cleaned_weight {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {WFcap WPcap : ℕ}
    (hi : f.WF≤WFcap) (n3 : (three f).card≤21142)
    (wt : weightedSupportDegree Q wY+2*100*(regular f).card≤weight f+700*(f.WF-(wY-1)))
    (room : 2*(3000*A+1050*21142)-1+700*(WFcap-(wY-1))≤WPcap) :
    weightedSupportDegree Q wY≤WPcap :=
  cleaned_weight_aux (weightedSupportDegree Q wY) (regular f).card (three f).card
    (f.WF-(wY-1)) (WFcap-(wY-1)) WPcap (3000*A) (by decide)
    (Nat.sub_le_sub_right hi _) n3 wt room

theorem cleaned_deficit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} {gapMax : ℕ}
    (kcap : ∀ i,f.k i≤3) (forced : three f⊆Az)
    (wt : weightedSupportDegree Q wY+2*100*(regular f).card≤weight f+700*(f.WF-(wY-1)))
    (ordQ : ∀ i,resultantOrder (primaryDepth f i) (f.k i) 700≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*100 else 0))
    (gap : G_val f.WF f.k Az≤(gapMax:ℤ)) :
    (weightedSupportDegree Q wY:ℤ)-
      (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
      2*(3000:ℤ)*((Az.card:ℤ)-A)≤(700*gapMax:ℕ) := by
  classical
  have site (i : I) :
      (2*3000:ℤ)+(if i∈three f then (2*1050:ℤ) else 0)+700*(2*(f.k i:ℤ)-1)≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i∈regular f then 100 else 0)
      (if i∈three f then 1050 else 0) (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i))
      (kcap i) (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
    push_cast at h
    norm_num [mul_ite,mul_zero] at h ⊢
    exact h
  have sumL := Finset.sum_le_sum (s:=Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
    Finset.sum_const,Finset.sum_const,←Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) := by
    have hsum : (∑ i∈Az,B6402ResidualGap.charge (f.k i)) =
        (((Az.filter fun i => f.k i = 1).card + 3 * (Az.filter fun i => f.k i = 2).card +
          5 * (Az.filter fun i => 3 ≤ f.k i).card : ℕ) : ℤ) -
        ((Az.filter fun i => f.k i = 0).card : ℤ) := by
      have term (i : I) : B6402ResidualGap.charge (f.k i) = (if f.k i = 1 then (1:ℤ) else 0) +
          (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) -
          (if f.k i = 0 then 1 else 0) := by
        unfold B6402ResidualGap.charge; split_ifs <;> omega
      simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    unfold G_val
    omega
  have chEq : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold B6402ResidualGap.charge
    rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have wI : (weightedSupportDegree Q wY:ℤ)+2*100*(regular f).card≤
      2*(3000*A+100*(regular f).card+1050*(three f).card)-1+700*((f.WF:ℤ)-(wY-1:ℕ)) := by
    have h := Int.ofNat_le.mpr wt
    unfold weight at h
    have hpos : 1≤2*(3000*A+100*(regular f).card+1050*(three f).card) :=
      ((by decide : 1≤3000*A).trans (Nat.le_add_right _ _)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))
    have hwf := f.lower
    push_cast [Nat.cast_sub hpos,Nat.cast_sub hwf] at h
    exact h
  have hG : (f.WF:ℤ)-(wY-1:ℕ)-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤gapMax := cg ▸ gap
  push_cast at sumL hG ⊢
  nlinarith only [wI,sumL,hG]

end ProximityPrize.SubmissionBinaryLower.B6410Band1b
namespace ProximityPrize.SubmissionBinaryLower.B6410Band1b
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6410HybridP64 (A)
open B6407HybridP64 (BadOn6407 linePow)
open B6401FactorBound (G_val)
open B6407MixedTotal (regular three)
open P64LineOrder (lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private def witnessBand1b (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,134,1624484208,485,882,432170,1364264386,1624531169,0,0⟩ else ⟨true,134,1624484208,485,882,432170,1364264386,3249062338,0,0⟩

private theorem price_band1b {q : ℕ} (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 3000 11740 12310572399 22959300 q ((100000000+74200)*q)
      (137000000000000000*q) (witnessBand1b q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem charge_gap (wf : ℕ) (k : I → ℕ) (Az : Finset I) :
    (wf : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (k i) = G_val wf k Az := by
  classical
  have hsum : (∑ i ∈ Az, B6402ResidualGap.charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : B6402ResidualGap.charge (k i) = (if k i = 1 then (1 : ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) -
        (if k i = 0 then 1 else 0) := by
      unfold B6402ResidualGap.charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val
  rw [hsum]
  ring

private theorem weight_int {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (weight f:ℤ)=2*(3000*1481627+100*((regular f).card:ℤ)+1050*((three f).card:ℤ))-1 := by
  unfold weight
  have positive : 1≤2*(3000*A+100*(regular f).card+1050*(three f).card) :=
    ((by decide : 1≤3000*A).trans (Nat.le_add_right _ _)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  push_cast [Nat.cast_sub positive] <;> rfl

private theorem gap_counts_arith (gmax wf c0 c1 c2 c3 n0 n1 n2 n3 az : ℕ)
    (hpart : c0 + c1 + c2 + c3 = az) (le0 : c0 ≤ n0) (le1 : c1 ≤ n1) (le2 : c2 ≤ n2)
    (le3 : c3 ≤ n3) (ge3 : n3 ≤ c3) (hA : (1481627 : ℤ) ≤ (az : ℤ))
    (gapLo : 20972 ≤ (wf : ℤ) - 1048574 - (-(c0 : ℤ) + c1 + 3 * c2 + 5 * c3))
    (gapHi : (wf : ℤ) - 1048574 - (-(c0 : ℤ) + c1 + 3 * c2 + 5 * c3) ≤ (gmax:ℤ)) :
    (5514427 - (wf : ℤ) ≤ 4 * (n0 : ℤ) + 2 * (n1 : ℤ) - 2 * (n3 : ℤ)) ∧
    ((wf : ℤ) - (1048574+(gmax:ℤ)) ≤ (n1 : ℤ) + 3 * (n2 : ℤ) + 5 * (n3 : ℤ)) := by
  constructor <;> omega

/-- From a single `z` with `three f ⊆ Az z`, `20972 ≤ G_val f.WF f.k (Az z) ≤ 32799`,
we get BOTH `4*n0 + 2*n1 - 2*n3 ≥ 5514427 - f.WF` AND `n1 + 3*n2 + 5*n3 ≥ f.WF - 1081373`. -/
theorem edge_gap_fit {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i≤3) (Az : Finset I) (many : A≤Az.card) (forced : three f⊆Az) :
    3*1481627+1048574+G_val f.WF f.k Az-(f.WF:ℤ)≤4*(B6407GateOrdinary.count f.k 0:ℤ)+
      2*(B6407GateOrdinary.count f.k 1:ℤ)-2*(B6407GateOrdinary.count f.k 3:ℤ) := by
  have ch_eq : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  let c0 := (Az.filter fun i => f.k i=0).card
  let c1 := (Az.filter fun i => f.k i=1).card
  let c2 := (Az.filter fun i => f.k i=2).card
  let c3 := (Az.filter fun i => f.k i=3).card
  have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Az j=(Az.filter fun i => f.k i=j).card := by
    unfold BinaryLargeGap.fittedCount
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,min_eq_left (kcap i)]
  have hpart : c0+c1+c2+c3=Az.card := by
    have h := BinaryLargeGap.weighted_partition f.k Az (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    rw [fc 0,fc 1,fc 2,fc 3] at h
    exact_mod_cast h.symm
  have hch : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=-(c0:ℤ)+(c1:ℤ)+3*(c2:ℤ)+5*(c3:ℤ) := by
    have hmin : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=
        ∑ i∈Az,B6402ResidualGap.charge (min (f.k i) 3) :=
      Finset.sum_congr rfl fun i _ => by rw [min_eq_left (kcap i)]
    have h := BinaryLargeGap.weighted_partition f.k Az B6402ResidualGap.charge
    rw [←hmin,fc 0,fc 1,fc 2,fc 3] at h
    rw [h]
    norm_num [B6402ResidualGap.charge]
    ring
  have le0 : c0≤B6407GateOrdinary.count f.k 0 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le1 : c1≤B6407GateOrdinary.count f.k 1 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le2 : c2≤B6407GateOrdinary.count f.k 2 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le3 : c3≤B6407GateOrdinary.count f.k 3 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ge3 : B6407GateOrdinary.count f.k 3≤c3 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨forced hi,(Finset.mem_filter.mp hi).2⟩
  have hA : (1481627:ℤ)≤(Az.card:ℤ) := by exact_mod_cast many
  have hw : (wY-1:ℕ)=1048574 := by decide
  rw [ch_eq,hch,hw]
  omega

private theorem gap_forces_counts (gmax : ℕ) {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i≤3) (Az : Finset I) (many : A≤Az.card) (forced : three f⊆Az)
    (gapLo : 20972≤G_val f.WF f.k Az) (gapHi : G_val f.WF f.k Az≤(gmax:ℤ)) :
    (5514427-(f.WF:ℤ)≤4*(B6407GateOrdinary.count f.k 0:ℤ)+2*(B6407GateOrdinary.count f.k 1:ℤ)-
      2*(B6407GateOrdinary.count f.k 3:ℤ)) ∧
    ((f.WF:ℤ)-(1048574+(gmax:ℤ))≤(B6407GateOrdinary.count f.k 1:ℤ)+3*(B6407GateOrdinary.count f.k 2:ℤ)+
      5*(B6407GateOrdinary.count f.k 3:ℤ)) := by
  have ch_eq : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  let c0 := (Az.filter fun i => f.k i=0).card
  let c1 := (Az.filter fun i => f.k i=1).card
  let c2 := (Az.filter fun i => f.k i=2).card
  let c3 := (Az.filter fun i => f.k i=3).card
  have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Az j=(Az.filter fun i => f.k i=j).card := by
    unfold BinaryLargeGap.fittedCount
    apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter,min_eq_left (kcap i)]
  have hpart : c0+c1+c2+c3=Az.card := by
    have h := BinaryLargeGap.weighted_partition f.k Az (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    rw [fc 0,fc 1,fc 2,fc 3] at h
    exact_mod_cast h.symm
  have hch : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=-(c0:ℤ)+(c1:ℤ)+3*(c2:ℤ)+5*(c3:ℤ) := by
    have hmin : (∑ i∈Az,B6402ResidualGap.charge (f.k i))=
        ∑ i∈Az,B6402ResidualGap.charge (min (f.k i) 3) :=
      Finset.sum_congr rfl fun i _ => by rw [min_eq_left (kcap i)]
    have h := BinaryLargeGap.weighted_partition f.k Az B6402ResidualGap.charge
    rw [←hmin,fc 0,fc 1,fc 2,fc 3] at h
    rw [h]
    norm_num [B6402ResidualGap.charge]
    ring
  have le0 : c0≤B6407GateOrdinary.count f.k 0 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le1 : c1≤B6407GateOrdinary.count f.k 1 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le2 : c2≤B6407GateOrdinary.count f.k 2 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have le3 : c3≤B6407GateOrdinary.count f.k 3 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have ge3 : B6407GateOrdinary.count f.k 3≤c3 :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨forced hi,(Finset.mem_filter.mp hi).2⟩
  have hA : (1481627:ℤ)≤(Az.card:ℤ) := by exact_mod_cast many
  have hw : (wY-1:ℕ)=1048574 := by decide
  rw [ch_eq,hch,hw] at gapLo gapHi
  exact gap_counts_arith gmax f.WF c0 c1 c2 c3 _ _ _ _ Az.card hpart le0 le1 le2 le3 ge3 hA gapLo gapHi

private theorem reg_lo_arith (gmax wf n0 n1 n2 n3 nr ne : ℕ)
    (lo : 5420101 ≤ wf) (hN : n0 + n1 + n2 + n3 = 2097152) (regs : nr ≤ n2)
    (hcard : nr + ne = n2) (hch : ne + 3 * n3 ≤ 63426)
    (hHighOrd : (wf : ℤ) - (1048574+(gmax:ℤ)) ≤ (n1 : ℤ) + 3 * (n2 : ℤ) + 5 * (n3 : ℤ)) :
    n0 + n1 + n3 + nr + ne = 2097152 ∧ wf ≤ 2*nr+(3272578+gmax) := by
  omega

private theorem rooms_aux (wf reg n3 : ℕ) (low : 5420101≤wf)
    (wide : wf≤2*reg+3305377) (narrow : wf≤5470000 → wf≤2*reg+3299577) :
    1048575*8680≤2*(3000*1481627+100*reg+1050*n3)-1 ∧
    1048575*8675≤2*(3000*1481627+100*reg+1050*n3)-1-wf := by
  by_cases h : wf≤5470000
  · have := narrow h; omega
  · omega

theorem mixed_lower {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : 5*q≤mixed q f.F := by
  let a := (f.F.coeff 1).coeff 4
  have ne : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    have eq := f.quartic
    rw [z,natDegree_zero] at eq
    exact (by decide : (0:ℕ)≠4) eq
  have h := (mixed_le_iff q (mixed q f.F) f.F).mp le_rfl 1 4 a.natDegree
    (leadingCoeff_ne_zero.mpr ne)
  omega

private theorem mul3_le_44420 (n : ℕ) (h : 3 * n ≤ 63426) : n ≤ 21142 := by omega

/-- Direct card bound for the Band 1b complement (`WF > 5514427`, `20972 ≤ G ≤ 32799`, low charge). -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (ht : mixed q f.F≤106*q)
    (lo : 5420101≤f.WF) (hi : f.WF<5872020)
    (pass : ∀ upper : Bool, 0 < encodedMargin q upper f.WF (B6407GateOrdinary.count f.k 0)
      (B6407GateOrdinary.count f.k 1) (B6407GateOrdinary.count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (lowCharge : B6407LabelAlphabet.charge f≤63426)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤32799)
    (gapNarrow : f.WF≤5470000 → ∀ z∈S,G_val f.WF f.k (Az z)≤26999) :
    S.card≤138000000000000000*q := by
  classical
  have kcap (i : I) : f.k i≤3 :=
    BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have h3_forced : (three f).card = (B6407LabelAlphabet.forced f).card := by
    unfold three B6407LabelAlphabet.forced
    congr 1
  have n3Le : (three f).card≤21142 := by
    rw [h3_forced]
    exact mul3_le_44420 _ ((Nat.le_add_left _ _).trans lowCharge)
  obtain ⟨Sbad, hSbad_mem, bad_card⟩ :
      ∃ Sbad : Finset K,
        (∀ z, z ∈ Sbad ↔ ∃ i ∈ three f, z ∈ S ∧ (B6407LabelFibre.leading f i).eval z = 0) ∧
        Sbad.card ≤ 21142 * (106 * q) := by
    refine ⟨(three f).biUnion fun i => S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0, ?_, ?_⟩
    · intro z
      simp only [Finset.mem_biUnion, Finset.mem_filter]
    · have ze (i : I) (hi3 : i ∈ three f) : (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card ≤ 106 * q := by
        have hex : B6407LabelFibre.exceptional f i :=
          B6407LabelFibre.order_three_exceptional f i (Finset.mem_filter.mp hi3).2
        have nz : B6407LabelFibre.leading f i ≠ 0 := B6407LabelFibre.leading_ne f i hex
        have dg : (B6407LabelFibre.leading f i).natDegree ≤ 106 * q :=
          B6407LabelFibre.leading_seed_cap f ht i
        calc (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card
            ≤ (B6407LabelFibre.leading f i).roots.toFinset.card := by
              apply Finset.card_le_card; intro z hz
              rw [Multiset.mem_toFinset, Polynomial.mem_roots nz, Polynomial.IsRoot.def]
              exact (Finset.mem_filter.mp hz).2
          _ ≤ (B6407LabelFibre.leading f i).roots.card := Multiset.toFinset_card_le _
          _ ≤ (B6407LabelFibre.leading f i).natDegree := Polynomial.card_roots' _
          _ ≤ 106 * q := dg
      calc ((three f).biUnion fun i => S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card
          ≤ ∑ i ∈ three f, (S.filter fun z => (B6407LabelFibre.leading f i).eval z = 0).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ three f, (106 * q) := Finset.sum_le_sum ze
        _ = (three f).card * (106 * q) := by simp
        _ ≤ 21142 * (106 * q) := Nat.mul_le_mul_right _ n3Le
  have forced_of_not_bad : ∀ z∈S, z∉Sbad → three f⊆Az z := by
    intro z hzS hzNot i hi3
    have safe : (B6407LabelFibre.leading f i).eval z≠0 := by
      intro h0
      exact hzNot ((hSbad_mem z).mpr ⟨i, hi3, hzS, h0⟩)
    exact (agree z hzS i).mpr
      (B6407LabelFibre.order_three_fits f i (Finset.mem_filter.mp hi3).2 z safe (P z) (van z hzS))
  by_cases hemp : (S\Sbad).Nonempty
  · obtain ⟨z₀,hz₀⟩ := hemp
    have hz₀S : z₀∈S := (Finset.mem_sdiff.mp hz₀).1
    have hforced0 : three f⊆Az z₀ := forced_of_not_bad z₀ hz₀S (Finset.mem_sdiff.mp hz₀).2
    obtain ⟨hLowOrd,hHighOrd⟩ := gap_forces_counts 32799 f kcap (Az z₀) (many z₀ hz₀S) hforced0
      (gap z₀ hz₀S).1 (gap z₀ hz₀S).2
    have narrowOrd (small : f.WF≤5470000) := (gap_forces_counts 26999 f kcap (Az z₀) (many z₀ hz₀S) hforced0
      (gap z₀ hz₀S).1 (gapNarrow small z₀ hz₀S)).2
    have hN : B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1+
        B6407GateOrdinary.count f.k 2+B6407GateOrdinary.count f.k 3=2097152 := by
      have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
      simp only [Finset.sum_const,Finset.card_univ,BinaryLargeGap.index_card,nsmul_eq_mul,mul_one] at h
      have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j=B6407GateOrdinary.count f.k j := by
        unfold BinaryLargeGap.fittedCount B6407GateOrdinary.count
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,min_eq_left (kcap i)]
      rw [fc 0,fc 1,fc 2,fc 3] at h
      exact_mod_cast h.symm
    have regs : (regular f).card≤B6407GateOrdinary.count f.k 2 := by
      unfold regular B6407GateOrdinary.count
      apply Finset.card_le_card; intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
    have hcard : (regular f).card + (B6407LabelAlphabet.exceptions f).card = B6407GateOrdinary.count f.k 2 := by
      have hdisj : Disjoint (regular f) (B6407LabelAlphabet.exceptions f) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      unfold B6407GateOrdinary.count
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_union, regular, B6407LabelAlphabet.exceptions,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hx : B6407LabelFibre.exceptional f i
        · exact Or.inr ⟨h, hx⟩
        · exact Or.inl ⟨h, hx⟩
    have h3c : (three f).card = B6407GateOrdinary.count f.k 3 := by
      unfold three B6407GateOrdinary.count
      congr 1
    have hch : (B6407LabelAlphabet.exceptions f).card + 3 * B6407GateOrdinary.count f.k 3 ≤ 63426 := by
      rw [← h3c, h3_forced]
      exact lowCharge
    obtain ⟨part, regLo⟩ := reg_lo_arith 32799 f.WF (B6407GateOrdinary.count f.k 0)
      (B6407GateOrdinary.count f.k 1) (B6407GateOrdinary.count f.k 2)
      (B6407GateOrdinary.count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card
      lo hN regs hcard hch hHighOrd
    have narrowReg (small : f.WF≤5470000) := (reg_lo_arith 26999 f.WF (B6407GateOrdinary.count f.k 0)
      (B6407GateOrdinary.count f.k 1) (B6407GateOrdinary.count f.k 2)
      (B6407GateOrdinary.count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card
      lo hN regs hcard hch (narrowOrd small)).2
    have rooms := rooms_aux f.WF (regular f).card (three f).card lo regLo narrowReg
    have srcRoom : wY*8680≤weight f := rooms.1
    have cofRoom : wY*8675≤weight f-f.WF := rooms.2
    have surp : Surplus f := surplus_of_exact_margin hq f ht kcap srcRoom cofRoom (by
      have w := weight_int f
      rw [h3c] at w
      have p₀ := pass false
      have p₁ := pass true
      rw [←exact_endpoint q hq false _ _ _ _ _ _ _ part w] at p₀
      rw [←exact_endpoint q hq true _ _ _ _ _ _ _ part w] at p₁
      exact endpoint_positive q _ _ _ _ _ _ _ (by omega) (mixed_lower f) ht p₀ p₁)
    obtain ⟨Q,E,proper,qcap,exc,upper,wt,ordQ,cap⟩ := capturing_equation_cleared hq f ht surp
    have qw : weightedSupportDegree Q wY≤12310572399 :=
      cleaned_weight hi.le n3Le wt (by decide)
    let G := (S\E)\Sbad
    have memS {z : K} (hz : z∈G) : z∈S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1
    have notE {z : K} (hz : z∈G) : z∉E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).2
    have notB {z : K} (hz : z∈G) : z∉Sbad := (Finset.mem_sdiff.mp hz).2
    have forced (z : K) (hz : z∈G) : three f⊆Az z := forced_of_not_bad z (memS hz) (notB hz)
    have roots (z : K) (hz : z∈G) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
      have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
        rw [B6407HybridP64.eval_linePow]; exact agree z (memS hz) i
      exact cap z (P z) (Az z) (notE hz) (deg z (memS hz)) (van z (memS hz)) fit (many z (memS hz)) (forced z hz)
    have deficit (z : K) (hz : z∈G) :
        (weightedSupportDegree Q wY:ℤ)-
          (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
          2*(3000:ℤ)*((Az z).card-1481627)≤22959300 :=
      cleaned_deficit kcap (forced z hz) wt ordQ (gap z (memS hz)).2
    have gcard : G.card≤137000000000000000*q := by
      have hqcard := B6410CapSound.priced_labels u₀ u₁ 3000 11740 (100074200*q) 12310572399 22959300 q
        (137000000000000000*q) (witnessBand1b q) hq (price_band1b hq) Q proper qw qcap upper
        G P Az (fun z hz => deg z (memS hz)) roots (fun z hz => many z (memS hz))
        (fun z hz => agree z (memS hz)) (fun z hz => bad z (memS hz)) deficit
      exact_mod_cast hqcard
    have sub : S⊆G∪(E∪Sbad) := by
      intro z hz
      by_cases hE : z∈E
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hE)
      · by_cases hB : z∈Sbad
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hB)
        · exact Finset.mem_union_left _ (by
            change z∈(S\E)\Sbad
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,hE⟩,hB⟩)
    have tot := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add gcard ((Finset.card_union_le _ _).trans (Nat.add_le_add exc bad_card))))
    rcases hq with rfl|rfl <;> omega
  · have sub : S⊆Sbad := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have sc := (Finset.card_le_card sub).trans bad_card
    rcases hq with rfl|rfl <;> omega

/-- Scalar list bound for the Band 1b complement (`WF > 5514427`, `20972 ≤ G ≤ 32799`, low charge). -/
theorem scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (ht : mixed 1 f.F ≤ 106 * 1) (lo : 5420101 ≤ f.WF) (hi : f.WF < 5872020)
    (pass : ∀ upper : Bool, 0 < encodedMargin 1 upper f.WF (B6407GateOrdinary.count f.k 0)
      (B6407GateOrdinary.count f.k 1) (B6407GateOrdinary.count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (lowCharge : B6407LabelAlphabet.charge f ≤ 63426)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, A ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
    (gap : ∀ P ∈ S,
      20972 ≤ G_val f.WF f.k (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) ∧
      G_val f.WF f.k (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) ≤ 32799)
    (gapNarrow : f.WF≤5470000 → ∀ P∈S,G_val f.WF f.k (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)≤26999) :
    S.card ≤ 11740 := by
  classical
  by_cases hemp : S.Nonempty
  · obtain ⟨P₀, hP₀⟩ := hemp
    let Az (P : K[X]) : Finset I := Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i
    have kcap (i : I) : f.k i ≤ 3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have h3_forced : (three f).card = (B6407LabelAlphabet.forced f).card := by
      unfold three B6407LabelAlphabet.forced; congr 1
    obtain ⟨hLowOrd, hHighOrd⟩ := gap_forces_counts 32799 f kcap (Az P₀) (many P₀ hP₀) (forced P₀ hP₀)
      (gap P₀ hP₀).1 (gap P₀ hP₀).2
    have narrowOrd (small : f.WF≤5470000) := (gap_forces_counts 26999 f kcap (Az P₀) (many P₀ hP₀) (forced P₀ hP₀)
      (gap P₀ hP₀).1 (gapNarrow small P₀ hP₀)).2
    have hN : B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1 +
        B6407GateOrdinary.count f.k 2 + B6407GateOrdinary.count f.k 3 = 2097152 := by
      have h := BinaryLargeGap.weighted_partition f.k Finset.univ (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, BinaryLargeGap.index_card, nsmul_eq_mul, mul_one] at h
      have fc (j : ℕ) : BinaryLargeGap.fittedCount f.k Finset.univ j = B6407GateOrdinary.count f.k j := by
        unfold BinaryLargeGap.fittedCount B6407GateOrdinary.count
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, min_eq_left (kcap i)]
      rw [fc 0, fc 1, fc 2, fc 3] at h
      exact_mod_cast h.symm
    have regs : (regular f).card ≤ B6407GateOrdinary.count f.k 2 := by
      unfold regular B6407GateOrdinary.count
      apply Finset.card_le_card; intro i hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2.1⟩
    have hcard : (regular f).card + (B6407LabelAlphabet.exceptions f).card = B6407GateOrdinary.count f.k 2 := by
      have hdisj : Disjoint (regular f) (B6407LabelAlphabet.exceptions f) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      unfold B6407GateOrdinary.count; apply congrArg Finset.card; ext i
      simp only [Finset.mem_union, regular, B6407LabelAlphabet.exceptions, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : B6407LabelFibre.exceptional f i
        · exact Or.inr ⟨h, hx⟩
        · exact Or.inl ⟨h, hx⟩
    have h3c : (three f).card = B6407GateOrdinary.count f.k 3 := by
      unfold three B6407GateOrdinary.count; congr 1
    have hch : (B6407LabelAlphabet.exceptions f).card + 3 * B6407GateOrdinary.count f.k 3 ≤ 63426 := by
      rw [← h3c, h3_forced]; exact lowCharge
    obtain ⟨part, regLo⟩ := reg_lo_arith 32799 f.WF (B6407GateOrdinary.count f.k 0)
      (B6407GateOrdinary.count f.k 1) (B6407GateOrdinary.count f.k 2)
      (B6407GateOrdinary.count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card
      lo hN regs hcard hch hHighOrd
    have narrowReg (small : f.WF≤5470000) := (reg_lo_arith 26999 f.WF (B6407GateOrdinary.count f.k 0)
      (B6407GateOrdinary.count f.k 1) (B6407GateOrdinary.count f.k 2)
      (B6407GateOrdinary.count f.k 3) (regular f).card (B6407LabelAlphabet.exceptions f).card
      lo hN regs hcard hch (narrowOrd small)).2
    have rooms := rooms_aux f.WF (regular f).card (three f).card lo regLo narrowReg
    have surp : Surplus f := surplus_of_exact_margin (Or.inl rfl) f ht kcap rooms.1 rooms.2 (by
      have w := weight_int f; rw [h3c] at w
      have p₀ := pass false; have p₁ := pass true
      rw [← exact_endpoint 1 (Or.inl rfl) false _ _ _ _ _ _ _ part w] at p₀
      rw [← exact_endpoint 1 (Or.inl rfl) true _ _ _ _ _ _ _ part w] at p₁
      exact endpoint_positive 1 _ _ _ _ _ _ _ (by decide) (mixed_lower f) ht p₀ p₁)
    obtain ⟨Q, E, proper, qcap, exc, upper, _, _, cap⟩ := capturing_equation_cleared (Or.inl rfl) f ht surp
    have hroom : E.card + 100074200 * 1 < Fintype.card K := by
      rw [BF64.card_ext3]; omega
    exact (B6402ScalarEquation.count Q proper (100074200 * 1) upper E hroom S fun z hz P hP => by
      have hvan : evalContact (evalZContact f.F z) P = 0 := by
        rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
      have hfit (i : I) : i ∈ Az P ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u (fun _ => 0) 1 i).eval z := by
        rw [B6407HybridP64.eval_linePow]; simp [Az]
      exact cap z P (Az P) hz (deg P hP) hvan hfit (many P hP) (forced P hP)).trans qcap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; exact Nat.zero_le _

end ProximityPrize.SubmissionBinaryLower.B6410Band1b
