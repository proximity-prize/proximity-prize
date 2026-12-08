import ProximityPrize.SubmissionBinaryLower.DensityCover6407
import ProximityPrize.SubmissionBinaryLower.Binary6407LargeGapCover
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryLargeGap

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp
open B6401FactorBound (G_val)
open B6402MixedDegree
open B6407HybridP64 (A BadOn6407)
open B6402OrderProfile (count)

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem large_gap_band1a_6407
    {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : B6402HardFactor.Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤5512000/1048575)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gapLo : ∀ z∈S,20972≤G_val f.WF f.k (Az z))
    (gapHi : ∀ z∈S,G_val f.WF f.k (Az z)≤26999) :
    S.card≤band1Budget q :=
  labels_of_band1a_cover cover1a_1 cover1a_2 hq f seed lo hi S P Az deg many agree onF bad gapLo gapHi

theorem large_gap_band1b_6407
    {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : B6402HardFactor.Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : (5512000:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤28/5)
    (dense : 2*N≤5*(count f.k 0+count f.k 1))
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gapLo : ∀ z∈S,20972≤G_val f.WF f.k (Az z))
    (gapHi : ∀ z∈S,G_val f.WF f.k (Az z)≤26999) :
    S.card≤band1Budget q :=
  labels_of_band1b_cover cover1b_1 cover1b_2 hq f seed lo hi dense S P Az deg many agree onF bad gapLo gapHi

theorem large_gap_band2_6407
    {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : B6402HardFactor.Model u₀ u₁ q) (seed : wYZ q f.F≤1902)
    (lo : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY) (hi : (f.WF:ℚ)/wY≤28/5)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY) (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gapLo : ∀ z∈S,27000≤G_val f.WF f.k (Az z)) :
    S.card≤band2Budget q :=
  labels_of_band2_cover cover2_1 cover2_2 hq f seed lo hi S P Az deg many agree onF bad gapLo

end ProximityPrize.SubmissionBinaryLower.BinaryLargeGap
