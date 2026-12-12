import ProximityPrize.SubmissionBinaryLower.R3HighFit6416
import ProximityPrize.SubmissionBinaryLower.R3HighThird6416
import ProximityPrize.SubmissionBinaryLower.Band1bComplement6410
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6407TotalDegree B6410BoostedTicket
open B6407GateOrdinary (count)
open B6407MixedTotal (three)
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (G_val)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem high_fit_count {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i,f.k i≤3) (Az : Finset I) (low : 5540541≤f.WF)
    (gap : G_val f.WF f.k Az ≤ 20971) (few : (three f).card ≤ 12600) :
    1481867 ≤ Az.card := by
  have ch_eq : G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ)-∑ i∈Az,B6402ResidualGap.charge (f.k i) :=
    (B6410Band1b.charge_gap f.WF f.k Az).symm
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
  have hw : (wY-1:ℕ)=1048574 := by decide
  rw [ch_eq,hch,hw] at gap
  change B6407GateOrdinary.count f.k 3 ≤ 12600 at few
  omega

theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤21142) (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤100000000000000000*q := by
  classical
  by_cases few : (three f).card ≤ 12600
  · have pay := R3HighFit6416.labels hq f kcap hlo hhi few low high S P Az deg van (fun z hz => high_fit_count f kcap _ low (gap z hz) few) agree bad forced gap
    omega
  · exact R3HighThird6416.labels hq f kcap hlo hhi ncap (by omega) low high S P Az deg van many agree bad forced gap

theorem scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (ncap : (three f).card ≤ 21142) (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
    (gap : ∀ P∈S,G_val f.WF f.k (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i)=u i)≤20971) :
    S.card ≤ 9380 := by
  classical
  by_cases few : (three f).card ≤ 12600
  · have pay := R3HighFit6416.scalar f lift kcap hlo hhi few low high S deg onF (fun P hP => high_fit_count f kcap _ low (gap P hP) few) forced
    omega
  · exact R3HighThird6416.scalar f lift kcap hlo hhi ncap (by omega) low high S deg onF many forced

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight
