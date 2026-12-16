import ProximityPrize.SubmissionBinaryLower.FourthMotionEp148
import ProximityPrize.SubmissionBinaryLower.FourthMotionEp248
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

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48

variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
abbrev Data (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) :=
  Pole48.FixedData f.F BinaryIRSProfile.domain (linePow u₀ u₁ q) f.k U S P t (mixed q f.F)

theorem charge (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
    (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree) :
    (Fintype.card (p.Charge 2072 13537 (246247809*q+2072*mixed q f.F) 6688 9761):ℤ)
      ≤ slot q (mixed q f.F) (count f.k 0) U.card t.natDegree := by
  let H:=mixed q f.F
  let T:=246247809*q
  unfold Pole48.FixedData.Charge
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_prod,Pole48.Fixed.col_count,Fintype.card_prod,Pole48.Mandatory.count,
    Fintype.card_prod,Pole48.Mandatory.count,Fintype.card_prod,box_card,Fintype.card_subtype]
  simp only [Fintype.card_fin]
  unfold slot count
  rw [ed] at dd ⊢
  have v: ((p.D.natDegree:ℤ)+U.card) ≤ t.natDegree := by omega
  have h:=mul_le_mul_of_nonneg_right v
    (show (0:ℤ)≤1036^2*((246247809:ℤ)*q+23897*H+1) by positivity)
  dsimp only [H] at h
  rw [show (6688*(6688+1)/2:ℕ)=22368016 by decide,show (2072/2:ℕ)=1036 by decide]
  push_cast
  linarith only [h]

theorem positive (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (U:Finset I) (L dt B o d:ℕ)
    (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F)
    (nₑ:ℕ) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
    (pass:Pressure (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d) :
    0< gate2ExactMargin q ((gate2Weight f U L+8288*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
      (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d := by
  have W : ((gate2Weight f U L+8288*dt+B:ℕ):ℤ)=9176*A48-1+312*((regular f).card:ℤ)+4200*L+
      2556*(count f.k 3:ℤ)+10346*U.card+8288*dt+B:=by
    have hc:(three f).card=count f.k 3:=rfl
    unfold gate2Weight A48
    omega
  rw [W]
  have F : (f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
  rw [F]
  apply gate2_endpoint_positive _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
  · rcases hq with rfl|rfl
    · exact ep_1_5 _ _ _ _ _ _ _ _ _ _ _ _ part pass
    · exact ep_2_5 _ _ _ _ _ _ _ _ _ _ _ _ part pass
  · rcases hq with rfl|rfl
    · exact ep_1_42 _ _ _ _ _ _ _ _ _ _ _ _ part pass
    · exact ep_2_42 _ _ _ _ _ _ _ _ _ _ _ _ part pass

end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
