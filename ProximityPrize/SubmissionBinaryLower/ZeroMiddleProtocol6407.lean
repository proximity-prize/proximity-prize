import ProximityPrize.SubmissionBinaryLower.ZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleNumbers6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407GradedShear P64LineOrder B6402PrimarySystem
open B6407HybridP64 (A BadOn6407 linePow)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem labels_of_ticket {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (ht : mixed q f.F≤106*q)
    (two : ∀ i,f.k i=2) (reg : ∀ i,evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (W s T m b J : ℕ) (hs : 1≤s) (room : mixed q f.F≤T) (hb : b≤m)
    (budget : GradedSurplus I d f.F wY W s q T (mixed q f.F) m b J)
    (load : W<2*((m-b)*A+b*2097152))
    (price : max ((T+s*(106*q):ℕ):ℚ)
      (B6407HybridP64.arklibBoundPowQ q (J+4*s) (T+s*(106*q)))≤
      ((q*6000000000000000000-2097152*(106*q):ℕ):ℚ))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  classical
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red
  let y := linePow u₀ u₁ q
  have hy := B6407HybridP64.linePow_natDegree_le u₀ u₁ q
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (y i) f.fc) 2 := by
    rw [←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ p r,p+r=2 ∧ twCoeff (localized (BinaryIRSProfile.domain i) (y i) f.fc) p r≠0 := by
    rw [←two i]
    exact f.exactOrd i
  obtain ⟨u,v,proper,sourceCap,primary,tests⟩ :=
    interpolate_graded (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q)
      (T:=T) (H:=mixed q f.F) (m:=m) (b:=b) (J:=J) (by decide) hs room BinaryIRSProfile.domain y hy
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted ord exactOrd d red.1 red.2.1 part.1 budget
  obtain ⟨Q,E,qn,cap,seed,exc,all⟩ := equation_from_sheared_solution
    (w:=wY) (W:=W) (WF:=f.WF) (s:=s) (q:=q)
    (T:=T) (H:=mixed q f.F) (m:=m) (b:=b) (J:=J) (by decide) hs room hb
    BinaryIRSProfile.domain y hy f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
    (f.degree 0) f.quartic ord exactOrd reg d u v proper part.1.le sourceCap primary tests
  have seeds j i : ((Q.coeff j).coeff i).natDegree≤T+s*(106*q) :=
    (seed j i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left s ht) T)
  have ecard : E.card≤2097152*(106*q) := by
    rw [BinaryLargeGap.index_card,show N=2097152 from rfl] at exc
    exact exc.trans (Nat.mul_le_mul_left _ ht)
  have bound : 2097152*(106*q)≤q*6000000000000000000 := by
    rcases hq with rfl|rfl <;> decide +kernel
  exact count_by_equation_budget (u₀:=u₀) (u₁:=u₁) (q:=q) hq Q E qn cap seeds ecard bound price
    S P Az pd (retained_roots_budget (u₀:=u₀) (u₁:=u₁) (q:=q) (W:=W) (m:=m) (b:=b)
      f.F Q E all load S P Az pd van pa agree) pa agree bad

private theorem low_price (q : ℕ) (hq : q=1 ∨ q=2) :
    max ((37300000*q+1278*(106*q):ℕ):ℚ)
      (B6407HybridP64.arklibBoundPowQ q (8120+4*1278) (37300000*q+1278*(106*q)))≤
      ((q*6000000000000000000-2097152*(106*q):ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem mid_price (q : ℕ) (hq : q=1 ∨ q=2) :
    max ((5100000*q+450*(106*q):ℕ):ℚ)
      (B6407HybridP64.arklibBoundPowQ q (2550+4*450) (5100000*q+450*(106*q)))≤
      ((q*6000000000000000000-2097152*(106*q):ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem factor_lower {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    5242874≤f.WF := by
  let a := (f.F.coeff 1).coeff 4
  have an : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    have h := f.quartic
    rw [z,natDegree_zero] at h
    omega
  have ec : ((f.F.coeff 1).coeff 4).coeff a.natDegree≠0 := by
    change a.coeff a.natDegree≠0
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr an
  have ww := (wdeg_le_iff _ _ _).mp f.fw.le 1 4 a.natDegree ec
  have w : wY=1048575 := rfl
  omega

/-- The complete uniform, regular zero-middle family. -/
def FullCovered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  ZeroMiddle f ∧ (∀ i,f.k i=2) ∧
    ∀ i,evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0

theorem labels_of_full_covered {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (seed : wYZ q f.F≤1755) (ht : mixed q f.F<106*q) (kind : FullCovered f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  obtain ⟨mid,two,reg⟩ := kind
  by_cases high : 5512420≤f.WF
  · exact B6407TotalDegreeMixedLabel.labels_of_covered hq f ht ⟨high,two⟩ S P Az pd van pa agree bad
  have upper : f.WF≤5512419 := by omega
  rcases few_or_reduced hq f (factor_lower f) upper seed ht.le mid two reg S P Az pd van pa
    (fun z hz i hi => (agree z hz i).mp hi) with small | ⟨lower,d,red,td⟩
  · exact small.trans (by rcases hq with rfl|rfl <;> decide +kernel)
  have floor₀ := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have floor : 5*q+seedDegree d≤mixed q f.F := by omega
  have ceil : seedDegree d≤101*q := by omega
  have w : wY=1048575 := rfl
  by_cases smallWeight : f.WF≤5507499
  · have td₀ : d.natDegree≤96127 := by omega
    have budget : GradedSurplus I d f.F wY 10028060239 1278 q (37300000*q) (mixed q f.F) 3200 440 8120 := by
      apply surplus_of_endpoint d f.F wY 10028060239 5504993 1278 q (37300000*q) 3200 440 8120 96127
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (f.fw.symm ▸ lower) td₀ (by decide) (by omega) floor
        (by omega) (by omega) (by omega) (by omega)
      rw [BinaryLargeGap.index_card,show N=2097152 from rfl,w]
      exact low_endpoint q (mixed q f.F) (seedDegree d) hq ht.le floor
    exact labels_of_ticket hq f ht.le two reg d red 10028060239 1278 (37300000*q) 3200 440 8120
      (by decide) (by omega) (by decide) budget (by decide +kernel) (low_price q hq)
      S P Az pd van pa agree bad
  · have td₀ : d.natDegree≤101047 := by omega
    have lower₀ : 5507500≤f.WF := by omega
    have budget : GradedSurplus I d f.F wY 3124546779 450 q (5100000*q) (mixed q f.F) 1000 130 2550 := by
      apply surplus_of_endpoint d f.F wY 3124546779 5507500 450 q (5100000*q) 1000 130 2550 101047
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (f.fw.symm ▸ lower₀) td₀ (by decide) (by omega) floor
        (by omega) (by omega) (by omega) (by omega)
      rw [BinaryLargeGap.index_card,show N=2097152 from rfl,w]
      exact mid_endpoint q (mixed q f.F) (seedDegree d) hq ht.le floor
    exact labels_of_ticket hq f ht.le two reg d red 3124546779 450 (5100000*q) 1000 130 2550
      (by decide) (by omega) (by decide) budget (by decide +kernel) (mid_price q hq)
      S P Az pd van pa agree bad

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<30000 → ¬B6407RectangularLabel.CappedRegular f → ¬B6407TotalDegreeMixedLabel.Covered f → ¬WideCovered f → ¬FullCovered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407GradedShear.CombinedRemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide
    S P Az deg van many agree bad gap dense
  by_cases kind : FullCovered f
  · exact labels_of_full_covered hq f seed ht kind S P Az deg van many agree bad
  · exact rest hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide kind
      S P Az deg van many agree bad gap dense

theorem protocol (labels : RemainingLabels) : ProtocolClaim 6408 78705151 268435456 :=
  B6407GradedShear.combined_protocol (labels_reduction labels)


end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
