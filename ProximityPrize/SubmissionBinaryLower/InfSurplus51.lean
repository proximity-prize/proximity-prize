import ProximityPrize.SubmissionBinaryLower.BlockInfGain51
import ProximityPrize.SubmissionBinaryLower.FourthMotionSurplus48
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

private theorem fixed_tests_sum48 {R:Type} [Fintype R] (m s b J T:ℕ)
    (lo:2*m≤ J+s) (hi:b≤ m) (n:ℕ) (g:R→ℕ)
    (cnt:Fintype.card R=n) (eq: ∀j,g j=m):
    (∑j,Fintype.card (B6402RegularSystem.Tests (g j) s b J T)) =
    n*(feeRows m s b J*(T+1)):=by
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,cnt,
    B6402RegularSystem.card_tests m s b J T lo hi]
  rfl

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48
open Pole48.Infinity51

variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)

private theorem finalize51 {x y u v W R C cheap paid tests:ℕ} {ct dt cost discount:ℤ}
    (h1:u≤2*x) (h2:2*y≤ v) (h3:2*(cheap:ℤ)≤ ct) (h4:(paid:ℤ)+discount≤ dt)
    (h5:2*(tests:ℤ)≤ cost)
    (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+ct+cost-2*discount<(u:ℤ)):
    W+C+(tests+(cheap+paid))+y< x+R:=by omega

theorem tester_cap (q H e β:ℕ):
    2*(Fintype.card (Rows e (β*2072) (446245000*q+2072*H)):ℤ)≤ tester51 q H e β:=by
  have t:=card_bound e (β*2072) (446245000*q+2072*H)
  zify at t
  unfold tester51
  linarith only [t]

theorem surplus51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5556000)
    (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F) (kcap:∀i,f.k i≤3)
    (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
    (u1:∀i∈U,f.k i=1) (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
    (L B o d e β:ℕ) (bl:β≤1) (rule:Allowance f U S P t p β)
    (small:312*(count f.k 0+count f.k 1+count f.k 3+exceptional f)≤312*92000+B+8288*t.natDegree∧B≤120000000) (E:Type) [Fintype E] (cheap:(2:ℤ)*Fintype.card E≤ graphBill q o d)
    (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
    let H:=mixed q f.F
    let T:=446245000*q
    let W:=workload f U L t.natDegree B+10360*e
    let R:=↥(regular f);

        (∑ i,Fintype.card (Seeds (gate2Depth f U i) 2072 q T)) +
          (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f U r.val) 2072 156 13537 (T+2072*H))) +
          Fintype.card (Rows e (β*2072) (T+2072*H)⊕E⊕p.Charge 2072 13537 (T+2072*H) 7700 9761) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 2071 q (T - H) 13532) <
        Fintype.card (TotalSlots wY W 2072 q T 13537) +
          ∑ i,Fintype.card (Seeds (gate2Depth f U i - f.k i) 2071 q (T - H)):=by
    let H:=mixed q f.F
    let T:=446245000*q
    let W:=workload f U L t.natDegree B+10360*e
    have hpos:=positive51 f hq wfLo U L t.natDegree B o d e β bl height lower _ (part f kcap) pass
    have hT:H≤ T:=height.trans (Nat.mul_le_mul_right q (by decide))
    have hRegLo:312*2005152≤312*(regular f).card+B+8288*t.natDegree:=by have:=part f kcap;omega
    have hd:1048575*13537≤ W∧1048575*13532≤ W-f.WF∧f.WF≤ W:=by
      unfold W workload gate2Weight A48
      omega
    obtain ⟨hsr,hcr,hWle⟩:=hd
    have hrt:q*13537≤ T+1:=by rcases hq with rfl | rfl <;> decide
    have hrc:q*13532≤ T - H+1:=by rcases hq with rfl | rfl <;> omega
    have hloc (i:I):
        gate2LocalCost q T H (gate2Depth f U i) (f.k i) =
          (Fintype.card (Seeds (gate2Depth f U i) 2072 q T):ℤ) -
            Fintype.card (Seeds (gate2Depth f U i - f.k i) 2071 q (T - H)):=by
      have hd:gate2Depth f U i≤9176:=by unfold gate2Depth;split_ifs <;> omega
      have hr1:q*(2072+2*gate2Depth f U i)≤ T+1:=by rcases hq with rfl | rfl <;> omega
      have hr2:q*(2071+2*(gate2Depth f U i - f.k i))≤ T - H+1:=by
        have:=Nat.sub_le (gate2Depth f U i) (f.k i)
        rcases hq with rfl | rfl <;> omega
      have a:=seeds_exact (gate2Depth f U i) 2072 q T hr1
      have b:=seeds_exact (gate2Depth f U i - f.k i) 2071 q (T - H) hr2
      unfold gate2LocalCost
      zify [hT] at a b
      linarith only [a,b]
    have hlow:=(linearDimension_bounds wY W 2072 q T 13537 (by decide) hsr).1
    have hhigh:=(linearDimension_bounds wY (W - f.WF) 2071 q (T - H) 13532 (by decide) hcr).2
    have hse:=gate2_src_linear_eq W q T hsr hrt
    have hce:=gate2_cof_linear_eq W f.WF q T H hWle hT hcr hrc
    let R:= ↥(regular f)
    have hRcard:Fintype.card R=(regular f).card:=Fintype.card_coe _
    have hRdepth (r:R):gate2Depth f U r.val=4744:=by
      have hr:=(Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth,hr,r.property]
    have hTestsSum:
        (∑ r:R,Fintype.card (B6402RegularSystem.Tests (gate2Depth f U r.val) 2072 156 13537 (T+2072*H))) =
          (regular f).card*(feeRows 4744 2072 156 13537*(T+2072*H+1)):=by
      exact fixed_tests_sum48 4744 2072 156 13537 (T+2072*H) (by decide)
        (by decide) _ (fun r:R=> gate2Depth f U r.val) hRcard hRdepth
    dsimp only
    rw [f.fw,hTestsSum,Fintype.card_sum,Fintype.card_sum]
    have hlin:(linearDimension wY (W - f.WF) 2071 q (T - H) 13532 2:ℤ) +
          2*((∑ i,gate2LocalCost q T H (gate2Depth f U i) (f.k i)) +
            ((regular f).card:ℤ)*(feeRows 4744 2072 156 13537:ℤ)*((T:ℤ)+2072*H+1) +
            slot q H (count f.k 0) U.card t.natDegree)+graphBill q o d+
              tester51 q H e β-2*taper51 q H U.card t.natDegree β <
          (linearDimension wY W 2072 q T 13537 1:ℤ):=by
        rw [gate2_local_cost_grouped f U u1 T H kcap]
        change (linearDimension 1048575 (W - f.WF) 2071 q (T - H) 13532 2:ℤ)+_+_+_ - _ <
          (linearDimension 1048575 W 2072 q T 13537 1:ℤ)
        rw [hse,hce]
        unfold margin51 gate2ExactMargin at hpos
        dsimp only [T,H,W,exceptional,workload] at hpos ⊢
        push_cast at hpos ⊢
        linarith only [hpos]
    simp only [hloc,Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
    have hcast:(((regular f).card*(feeRows 4744 2072 156 13537*(T+2072*H+1)):ℕ):ℤ) =
          ((regular f).card:ℤ)*(feeRows 4744 2072 156 13537:ℤ)*((T:ℤ)+2072*H+1):=by
        push_cast;ring

    rw [←hcast] at hlin
    exact finalize51 hlow hhigh cheap rule (tester_cap q H e β) hlin

end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
