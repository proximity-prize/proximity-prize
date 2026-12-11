import ProximityPrize.SubmissionBinaryLower.H16JointProfiles6412
import ProximityPrize.SubmissionBinaryLower.MixedTotalSlotBounds6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412JointH16Total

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
  (rankKerD m 3164 : ℤ)*(T+1) - q*(localMoment m 3164) -
    ((rankKerD (m-k) 3163 : ℤ)*((T:ℤ)-H+1) - q*(localMoment (m-k) 3163))

private theorem sum_int_sub {J : Type} [Fintype J] (f g : J→ℕ) :
    (∑ i : J,((f i:ℤ)-(g i:ℤ))) = (((∑ i : J,f i):ℕ):ℤ)-(((∑ i : J,g i):ℕ):ℤ) := by
  simp only [Finset.sum_sub_distrib,Nat.cast_sum]

private theorem cardinal_surplus (P A R C V lc lv : ℕ)
    (lo : lv≤2*V) (hi : 2*C≤lc)
    (b : (lc:ℤ)+2*((P:ℤ)-A+R)<lv) : P+R+C<V+A := by omega

theorem surplus_of_linear_budget {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (height : mixed q f.F≤106*q)
    (sourceRoom : wY*39284≤weight f) (cofactorRoom : wY*39279≤weight f-f.WF)
    (budget : let T := 1061143704*q
              let H := mixed q f.F
      (linearDimension wY (weight f-f.WF) 3163 q (T-H) 39279 2 : ℤ)+
          2*((∑ i,localCost q T H (primaryDepth f i) (f.k i))+
            (regular f).card*(B6407TotalDegree.feeRows 13842 3164 236 39284)*(T+3164*H+1)) <
        (linearDimension wY (weight f) 3164 q T 39284 1 : ℤ)) :
    Surplus f := by
  classical
  let H := mixed q f.F
  let T := 1061143704*q
  have hT : H≤T := height.trans (Nat.mul_le_mul_right q (by decide))
  have depth (i : I) : primaryDepth f i≤17258 := by
    unfold primaryDepth
    split_ifs <;> decide
  have room1 (i : I) : q*(3164+2*primaryDepth f i)≤T+1 := by
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (depth i)) 3164)
    rcases hq with rfl|rfl <;> dsimp [T] at * <;> omega
  have room2 (i : I) : q*(3163+2*(primaryDepth f i-f.k i))≤T-H+1 := by
    have h := (Nat.sub_le (primaryDepth f i) (f.k i)).trans (depth i)
    have b := Nat.mul_le_mul_left q (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 3163)
    rcases hq with rfl|rfl <;> dsimp [T,H] at * <;> omega
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 3164 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i-f.k i) 3163 q (T-H)) := by
    have a := seeds_exact (primaryDepth f i) 3164 q T (room1 i)
    have b := seeds_exact (primaryDepth f i-f.k i) 3163 q (T-H) (room2 i)
    unfold localCost
    zify [hT] at a b
    omega
  have low := (linearDimension_bounds wY (weight f) 3164 q T 39284 (by decide) sourceRoom).1
  have high := (linearDimension_bounds wY (weight f-f.WF) 3163 q (T-H) 39279 (by decide) cofactorRoom).2
  dsimp only at budget
  change (linearDimension wY (weight f-f.WF) 3163 q (T-H) 39279 2 : ℤ)+
          2*((∑ i,localCost q T H (primaryDepth f i) (f.k i))+
            (regular f).card*(B6407TotalDegree.feeRows 13842 3164 236 39284)*(T+3164*H+1)) <
        (linearDimension wY (weight f) 3164 q T 39284 1 : ℤ) at budget
  simp only [local_eq] at budget
  rw [sum_int_sub] at budget
  unfold Surplus
  change (∑ i,Fintype.card (Seeds (primaryDepth f i) 3164 q T))+
    (regular f).card*Fintype.card (B6402RegularSystem.Tests 13842 3164 236 39284 (T+3164*H))+
    Fintype.card (TotalSlots wY (weight f-f.WF) 3163 q (T-H) 39279) <
    Fintype.card (TotalSlots wY (weight f) 3164 q T 39284)+
    ∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3163 q (T-H))
  rw [B6402RegularSystem.card_tests 13842 3164 236 39284 _ (by decide) (by decide)]
  apply cardinal_surplus _ _ _ _ _ _ _ low high
  change _+2*(_- _+(((regular f).card*(feeRows 13842 3164 236 39284*(T+3164*H+1)):ℕ):ℤ)) < _
  push_cast
  rw [←mul_assoc ((regular f).card:ℤ)]
  push_cast at budget
  exact budget

/-- Exact five-way local fee with the unmarked order-two cost as baseline. -/
def groupedLocalCost (q T H n₀ n₁ n₃ nᵣ : ℕ) : ℤ :=
  let c := localCost q T H 13606 2
  2097152*c+(n₀:ℤ)*(localCost q T H 13606 0-c)+
    n₁*(localCost q T H 13606 1-c)+n₃*(localCost q T H 17022 3-c)+
    nᵣ*(localCost q T H 13842 2-c)

theorem local_cost_grouped {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (T H : ℕ) (kcap : ∀ i,f.k i≤3) :
    (∑ i,localCost q T H (primaryDepth f i) (f.k i)) =
      groupedLocalCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card := by
  classical
  let c := localCost q T H 13606 2
  have p (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      c+(if f.k i=0 then localCost q T H 13606 0-c else 0)+
      (if f.k i=1 then localCost q T H 13606 1-c else 0)+
      (if f.k i=3 then localCost q T H 17022 3-c else 0)+
      (if i∈regular f then localCost q T H 13842 2-c else 0) := by
    have h := kcap i
    interval_cases k : f.k i <;>
      simp [primaryDepth,regular,three,k,c] <;>
      split_ifs <;> simp [c]
  simp only [p,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    BinaryLargeGap.index_card,count,groupedLocalCost]
  rfl

end ProximityPrize.SubmissionBinaryLower.B6412JointH16Total
