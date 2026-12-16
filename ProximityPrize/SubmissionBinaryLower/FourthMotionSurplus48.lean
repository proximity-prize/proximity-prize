import ProximityPrize.SubmissionBinaryLower.FourthMotionCharge48
set_option Elab.async false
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
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

private theorem fixed_tests_sum48 {R : Type} [Fintype R] (m s b J T : ℕ)
    (lo : 2*m≤ J+s) (hi : b≤ m) (n : ℕ) (g : R → ℕ)
    (cnt : Fintype.card R = n) (eq : ∀j,g j = m) :
    (∑j, Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
    n * (feeRows m s b J * (T+1)) := by
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, cnt,
    B6402RegularSystem.card_tests m s b J T lo hi]
  rfl

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48

variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
noncomputable def workload (U:Finset I) (L dt B:ℕ) := gate2Weight f U L+8288*dt+B
noncomputable def effective (U:Finset I) (L dt B:ℕ) := workload f U L dt B +2072*(f.WF-1048574)
noncomputable def exceptional := (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card
theorem part (kcap:∀i,f.k i≤3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptional f = 2097152 := by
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
  exact hpart

private theorem finalize {x y u v W R C cheap paid:ℕ} {ct dt:ℤ}
    (h1:u≤2*x) (h2:2*y≤ v) (h3:2*(cheap:ℤ)≤ ct) (h4:(paid:ℤ)≤ dt)
    (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct<(u:ℤ)) :
    W+C+(cheap+paid)+y< x+R := by omega

theorem surplus (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5551000)
    (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
    (small:count f.k 0+count f.k 1+count f.k 3+exceptional f≤90000)
    (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
    (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
    (L B o d:ℕ) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
    (pass:Pressure (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d) :
    let H:=mixed q f.F
    let T:=246247809*q
    let W:=workload f U L t.natDegree B
    let R:=↥(regular f);

        (∑ i, Fintype.card (Seeds (gate2Depth f U i) 2072 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f U r.val) 2072 156 13537 (T + 2072 * H))) +
          Fintype.card (E⊕p.Charge 2072 13537 (T+2072*H) 6688 9761) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 2071 q (T - H) 13532) <
        Fintype.card (TotalSlots wY W 2072 q T 13537) +
          ∑ i, Fintype.card (Seeds (gate2Depth f U i - f.k i) 2071 q (T - H)) := by
    let H:=mixed q f.F
    let T:=246247809*q
    let W:=workload f U L t.natDegree B
    have hpos:=positive f hq wfLo U L t.natDegree B o d height lower _ (part f kcap) pass
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    have hRegLo:2007000≤(regular f).card:=by have:=part f kcap;omega
    have hd:1048575*13537≤ W ∧ 1048575*13532≤ W-f.WF ∧ f.WF≤ W := by
      unfold W workload gate2Weight A48
      omega
    obtain ⟨hsr,hcr,hWle⟩:=hd
    have hrt : q * 13537 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
    have hrc : q * 13532 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
    have hloc (i : I) :
        gate2LocalCost q T H (gate2Depth f U i) (f.k i) =
          (Fintype.card (Seeds (gate2Depth f U i) 2072 q T) : ℤ) -
            Fintype.card (Seeds (gate2Depth f U i - f.k i) 2071 q (T - H)) := by
      have hd : gate2Depth f U i ≤ 9176 := by unfold gate2Depth; split_ifs <;> omega
      have hr1 : q * (2072 + 2 * gate2Depth f U i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
      have hr2 : q * (2071 + 2 * (gate2Depth f U i - f.k i)) ≤ T - H + 1 := by
        have := Nat.sub_le (gate2Depth f U i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a := seeds_exact (gate2Depth f U i) 2072 q T hr1
      have b := seeds_exact (gate2Depth f U i - f.k i) 2071 q (T - H) hr2
      unfold gate2LocalCost
      zify [hT] at a b
      linarith only [a, b]
    have hlow := (linearDimension_bounds wY W 2072 q T 13537 (by decide) hsr).1
    have hhigh := (linearDimension_bounds wY (W - f.WF) 2071 q (T - H) 13532 (by decide) hcr).2
    have hse := gate2_src_linear_eq W q T hsr hrt
    have hce := gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    let R := ↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hRdepth (r : R) : gate2Depth f U r.val = 4744 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hTestsSum :
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f U r.val) 2072 156 13537 (T + 2072 * H))) =
          (regular f).card * (feeRows 4744 2072 156 13537 * (T + 2072 * H + 1)) := by
      exact fixed_tests_sum48 4744 2072 156 13537 (T + 2072 * H) (by decide)
        (by decide) _ (fun r : R => gate2Depth f U r.val) hRcard hRdepth
    dsimp only
    rw [f.fw,hTestsSum,Fintype.card_sum]
    have hlin : (linearDimension wY (W - f.WF) 2071 q (T - H) 13532 2 : ℤ) +
          2 * ((∑ i, gate2LocalCost q T H (gate2Depth f U i) (f.k i)) +
            ((regular f).card : ℤ) * (feeRows 4744 2072 156 13537 : ℤ) * ((T : ℤ) + 2072 * H + 1) +
            slot q H (count f.k 0) U.card t.natDegree)+graphBill q o d <
          (linearDimension wY W 2072 q T 13537 1 : ℤ) := by
        rw [gate2_local_cost_grouped f U u1 T H kcap]
        change (linearDimension 1048575 (W - f.WF) 2071 q (T - H) 13532 2 : ℤ) + _ + _ <
          (linearDimension 1048575 W 2072 q T 13537 1 : ℤ)
        rw [hse, hce]
        unfold gate2ExactMargin at hpos
        dsimp only [T,H,W,exceptional,workload] at hpos ⊢
        linarith only [hpos]
    simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
    have hcast : (((regular f).card * (feeRows 4744 2072 156 13537 * (T + 2072 * H + 1)) : ℕ) : ℤ) =
          ((regular f).card : ℤ) * (feeRows 4744 2072 156 13537 : ℤ) * ((T : ℤ) + 2072 * H + 1) := by
        push_cast; ring

    have hx:=charge f U S P t p ed dd
    change (Fintype.card (p.Charge 2072 13537 (T+2072*H) 6688 9761):ℤ)
      ≤ slot q H (count f.k 0) U.card t.natDegree at hx
    rw [←hcast] at hlin
    exact finalize hlow hhigh cheap hx hlin

end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
