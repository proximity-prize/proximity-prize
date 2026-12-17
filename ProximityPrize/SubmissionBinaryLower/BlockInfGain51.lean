import ProximityPrize.SubmissionBinaryLower.FourthMotionCharge48
import ProximityPrize.SubmissionBinaryLower.BlockInfReady51
set_option autoImplicit false
section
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
open Pole48.Infinity51
section
def tester51 (q H e β:ℕ):ℤ:=
  (183188628+4293184*(β:ℤ))*e*(246247809*q+2072*H+1)
def taper51 (q H M dt β:ℕ):ℤ:=
  (1-(β:ℤ))*(1460000*dt+3750000*M)*(246247809*q+2072*H+1)
def slot51 (q H n₀ M dt:ℕ):ℤ:=
  slot q H n₀ M dt -
    (n₀:ℤ)*(35284200*((246247809:ℤ)*q+18872*H+1)-25923600*((246247809:ℤ)*q+16472*H+1))
def margin51 (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
  gate2ExactMargin q (W+10360*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
       + 2*(slot q H n₀ M dt-slot51 q H n₀ M dt)
       + 2*taper51 q H M dt β - tester51 q H e β
def Pressure51 (t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
  30234100000000+120220000*n₃+5050000000*o+415600000*d <
  100000000*t+165490000*n₀+130230000*n₁+642680000*L+212460000*M+139000000*dt+84298*B+
    (if β=0 then 165600000*e+11200000*dt+28800000*M else 149000000*e)
theorem interpolate51 (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
    (hp:0 < q) (hl:5*q≤ H) (hi:H≤42*q)
    (p0:0 < margin51 q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
    (p1:0 < margin51 q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
    0 < margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  have eq:(37*(q:ℤ))*margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β =
      ((42*(q:ℤ)) - H)*margin51 q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β +
      ((H:ℤ)-5*q)*margin51 q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
    unfold margin51 gate2ExactMargin taper51 tester51 gate2GroupedCost gate2LocalCost slot51 slot
    push_cast;ring
  by_contra! hle
  have hL:37*(q:ℤ)*margin51 q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β≤0:=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1:0≤(H:ℤ)-5*q:=by omega
  have h2:0≤42*(q:ℤ) - H:=by omega
  rcases (show 0 < (H:ℤ)-5*q∨0 < 42*(q:ℤ) - H by omega) with a | a
  · have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
  · have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem ep51_1_5
    (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
    (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β):
    0 < margin51 1 (9176*A48-1+312*(nᵣ:ℤ)+7624*L+2556*n₃+10346*M+8288*dt+B)
        ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  have nr:(nᵣ:ℤ)=2097152 - (n₀:ℤ) - n₁ - n₃ - nₑ:=by omega
  rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
    norm_num [Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot51,slot,graphBill,
      local_0_2072.1,local_0_2072.2,
      local_0_2071.1,local_0_2071.2,
      local_4588_2072.1,local_4588_2072.2,
      local_4587_2071.1,local_4587_2071.2,
      local_4586_2071.1,local_4586_2071.2,
      local_4744_2072.1,local_4744_2072.2,
      local_4742_2071.1,local_4742_2071.2,
      local_5866_2072.1,local_5866_2072.2,
      local_5863_2071.1,local_5863_2071.2,nr] at pass ⊢ <;> omega
theorem ep51_1_42
    (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
    (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β):
    0 < margin51 1 (9176*A48-1+312*(nᵣ:ℤ)+7624*L+2556*n₃+10346*M+8288*dt+B)
        ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  have nr:(nᵣ:ℤ)=2097152 - (n₀:ℤ) - n₁ - n₃ - nₑ:=by omega
  rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
    norm_num [Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot51,slot,graphBill,
      local_0_2072.1,local_0_2072.2,
      local_0_2071.1,local_0_2071.2,
      local_4588_2072.1,local_4588_2072.2,
      local_4587_2071.1,local_4587_2071.2,
      local_4586_2071.1,local_4586_2071.2,
      local_4744_2072.1,local_4744_2072.2,
      local_4742_2071.1,local_4742_2071.2,
      local_5866_2072.1,local_5866_2072.2,
      local_5863_2071.1,local_5863_2071.2,nr] at pass ⊢ <;> omega
end
section
theorem ep51_2_5
    (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
    (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β):
    0 < margin51 2 (9176*A48-1+312*(nᵣ:ℤ)+7624*L+2556*n₃+10346*M+8288*dt+B)
        ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  have nr:(nᵣ:ℤ)=2097152 - (n₀:ℤ) - n₁ - n₃ - nₑ:=by omega
  rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
    norm_num [Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot51,slot,graphBill,
      local_0_2072.1,local_0_2072.2,
      local_0_2071.1,local_0_2071.2,
      local_4588_2072.1,local_4588_2072.2,
      local_4587_2071.1,local_4587_2071.2,
      local_4586_2071.1,local_4586_2071.2,
      local_4744_2072.1,local_4744_2072.2,
      local_4742_2071.1,local_4742_2071.2,
      local_5866_2072.1,local_5866_2072.2,
      local_5863_2071.1,local_5863_2071.2,nr] at pass ⊢ <;> omega
theorem ep51_2_42
    (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
    (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
    (bl:β≤1) (pass:Pressure51 t n₀ n₁ n₃ L M dt B o d e β):
    0 < margin51 2 (9176*A48-1+312*(nᵣ:ℤ)+7624*L+2556*n₃+10346*M+8288*dt+B)
        ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  have nr:(nᵣ:ℤ)=2097152 - (n₀:ℤ) - n₁ - n₃ - nₑ:=by omega
  rcases (show β=0∨β=1 by omega) with rfl|rfl <;>
    norm_num [Pressure51,margin51,taper51,tester51,gate2ExactMargin,gate2GroupedCost,gate2LocalCost,feeRows,A48,slot51,slot,graphBill,
      local_0_2072.1,local_0_2072.2,
      local_0_2071.1,local_0_2071.2,
      local_4588_2072.1,local_4588_2072.2,
      local_4587_2071.1,local_4587_2071.2,
      local_4586_2071.1,local_4586_2071.2,
      local_4744_2072.1,local_4744_2072.2,
      local_4742_2071.1,local_4742_2071.2,
      local_5866_2072.1,local_5866_2072.2,
      local_5863_2071.1,local_5863_2071.2,nr] at pass ⊢ <;> omega
end
section
variable {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q)
def Allowance (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
    (Fintype.card (p.Charge 2072 13537 (246247809*q+2072*mixed q f.F) 7200 9761):ℤ)
      + taper51 q (mixed q f.F) U.card t.natDegree β ≤
      slot51 q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem charge51 (U:Finset I) (S:Finset K) (P:K→ K[X]) (t:K[X]) (p:Data f U S P t)
    (ed:p.E.natDegree=U.card) (dd:p.D.natDegree+p.E.natDegree≤ t.natDegree)
    {β:ℕ} (bl:β≤1) (tight:β=0→ p.tight=true):
    Allowance f U S P t p β:=by
  have h:=charge50 f U S P t p ed dd bl tight
  unfold Allowance taper51 slot51
  unfold Pole48.FixedData.Charge at h ⊢
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_prod,Pole48.Mandatory.count,
      Fintype.card_prod,Pole48.Mandatory.count,Fintype.card_prod,
      box_card,Fintype.card_subtype] at h ⊢
  rw [show (8400*(8400+1)/2:ℕ)=35284200 by decide] at h
  rw [show (7200*(7200+1)/2:ℕ)=25923600 by decide]
  unfold count
  unfold count at h
  push_cast at h ⊢
  linarith only [h]
theorem positive51 (hq:q=1∨q=2) (wfLo:5242874≤ f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β≤1)
    (height:mixed q f.F≤42*q) (lower:5*q≤ mixed q f.F)
    (nₑ:ℕ) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
    (pass:Pressure51 (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
    0< margin51 q ((gate2Weight f U L+8288*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
      (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
  have W:((gate2Weight f U L+8288*dt+B:ℕ):ℤ)=9176*A48-1+312*((regular f).card:ℤ)+7624*L+
      2556*(count f.k 3:ℤ)+10346*U.card+8288*dt+B:=by
    have hc:(three f).card=count f.k 3:=rfl
    unfold gate2Weight A48
    omega
  rw [W]
  have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
  rw [F]
  apply interpolate51 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
  · rcases hq with rfl|rfl
    · exact ep51_1_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
    · exact ep51_2_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  · rcases hq with rfl|rfl
    · exact ep51_1_42 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
    · exact ep51_2_42 _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
end
