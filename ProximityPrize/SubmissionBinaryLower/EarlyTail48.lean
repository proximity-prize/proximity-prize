import ProximityPrize.SubmissionBinaryLower.TailPayer47
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
open B6407Table4Common B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]


variable {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
variable {S : Finset K} {P : K→ K[X]} {Az : K→ Finset I} {z : K}


private theorem early_row48 (t a b v e τ : ℤ)
    (an : 0 ≤ a) (bn : 0 ≤ b) (vn : 0 ≤ v) (d : τ ≤ t)
    (pe : 0 ≤ e) (tg : 278850000000+1135000*v < 23500*(e+v)+925400*t+1208000*(a+b)) (up : 2097163+11*v ≤ 7*t+8*(a+b)) :
    278776 * 1000000 ≤ 1000000*t + 2417031*a + 1208394*b - 1109437*v - 74473*τ + 23848*e := by
  linarith

theorem early_tail48 (hq : q=1 ∨ q=2) (window : ResidualWindow f)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 471099)
    (tight42 : 1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1) ≤ 302325000+1142*count f.k 3)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)<63401)
    (cap : ∀ i, f.k i ≤ 3)
    (up : 2097163+11*count f.k 3 ≤ 7*(f.WF-5242874)+8*(count f.k 0+count f.k 1))
    (many : ¬ (23500*(exceptionalCount f + count f.k 3)+925400*(f.WF-5242874)+1208000*(count f.k 0+count f.k 1) ≤ 278850000000+1135000*count f.k 3)) :
    FamilyPayment u₀ u₁ q S P Az (5640000000000000000*q - 500000000*q) := by
  have ev := window_charge6430 window
  have h := window.height
  obtain ⟨den,_,red,_⟩ := stable_denominator_small f window.weightCap (by omega)
  have w := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  have upper := window.weightCap
  have threeCount : (three f).card = count f.k 3 := rfl
  have wl := window.lower
  have row := early_row48 ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3)
    (exceptionalCount f) den.natDegree (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega) (by omega)
  have pass := B6447Tail.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by omega) (by omega) (by omega) (by omega) (by omega) row
  obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩ :=
    B6447Tail.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
  refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
