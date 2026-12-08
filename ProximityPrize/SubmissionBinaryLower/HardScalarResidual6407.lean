import ProximityPrize.SubmissionBinaryLower.B6401Main
import ProximityPrize.SubmissionBinaryLower.Binary6407ScalarLargeGapCover
import ProximityPrize.SubmissionBinaryLower.ScalarLift
import ProximityPrize.SubmissionBinaryLower.B6401PointSurplus
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HardScalarResidual
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401PointSurplus
open B6402HardFactor B6402PrimarySystem B6402SeedCoordinates B6402MixedDegree
open B6407HybridP64 (A linePow)
open B6401FactorBound (cLiftZ cLiftZ_natDegree cLiftZ_wdeg cLiftZ_sum_kerDBasisPoly
  evalZContact_cLiftZ irreducible_liftCRat_cLiftZ G_val)

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def fits (u : I → K) (P : K[X]) : Finset I :=
  Finset.univ.filter fun i => P.eval (BinaryIRSProfile.domain i)=u i

/-- The 6408 hard scalar-list interface. -/
def HardList : Prop :=
  ∀ (u : I → K) (F : ContactPoly K) (WF : ℕ) (fc : KerDIdx wY WF 1 → K),
    F=∑ e,cC (fc e)*kerDBasisPoly e.1 → Irreducible F → contactDeriv F=0 → F.natDegree=1 →
    wdeg wY F=WF → (F.coeff 1).natDegree=4 → (F.coeff 0).natDegree≤5 →
    5*wY≤WF+1 → WF+1<6*wY → (WF:ℚ)/wY<28/5 → resultant (F.coeff 0) (F.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F P=0) → S.card≤151680

/-- Only the low-gap part of the scalar hard-factor list remains. -/
def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (fits u P)<20972) → S.card≤91680

/-- Band 1b scalar complement (WF > 5512000, 5*(n0+n1) < 2*N, 20972 <= G <= 26999). -/
def Band1bScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5512000<f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    5*(B6402OrderProfile.count f.k 0+B6402OrderProfile.count f.k 1)<2*2097152 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,20972≤G_val f.WF f.k (fits u P) ∧ G_val f.WF f.k (fits u P)≤26999) → S.card≤50000

def HardListOnAt (cap : ℕ) (accept : (I → K) → K[X] → Prop) : Prop :=
  ∀ (u : I → K) (F : ContactPoly K) (WF : ℕ) (fc : KerDIdx wY WF 1 → K),
    F=∑ e,cC (fc e)*kerDBasisPoly e.1 → Irreducible F → contactDeriv F=0 → F.natDegree=1 →
    wdeg wY F=WF → (F.coeff 1).natDegree=4 → (F.coeff 0).natDegree≤5 →
    5*wY≤WF+1 → WF+1<6*wY → (WF:ℚ)/wY<28/5 → resultant (F.coeff 0) (F.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F P=0) → (∀ P∈S,accept u P) → S.card≤cap

/-- Only the low-gap part of the scalar hard-factor list remains. -/
def RemainingScalarOnAt (cap : ℕ) (accept : (I → K) → K[X] → Prop) : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (fits u P)<20972) → (∀ P∈S,accept u P) → S.card≤cap

abbrev HardListOn (accept : (I → K) → K[X] → Prop) : Prop :=
  HardListOnAt 151680 accept

abbrev RemainingScalarOn (accept : (I → K) → K[X] → Prop) : Prop :=
  RemainingScalarOnAt 91680 accept

theorem of_remainingOn_at {accept : (I → K) → K[X] → Prop} {cap : ℕ}
    (remaining : RemainingScalarOnAt cap accept) (band1b : Band1bScalar) :
    HardListOnAt (cap+60000) accept := by
  intro u F₀ WF fc repr irr inv slope weight quart deg0 low hi range res S deg many zero admit
  classical
  let F := cLiftZ F₀
  let fcZ (e : KerDIdx wY WF 1) := Polynomial.C (fc e)
  have eq : F=∑ e,cC (fcZ e)*kerDBasisPoly e.1 := by rw [←cLiftZ_sum_kerDBasisPoly,←repr]
  have sdeg : F.natDegree=1 := (cLiftZ_natDegree _).trans slope
  have finv : contactDeriv F=0 := by
    have seed0 : wYZ 0 F=0 := B6402ScalarLift.constant_height F₀
    have d0 : wYZ 0 (contactDeriv F)≤0 := by
      rw [wYZ_le_iff]
      intro k j i _
      simpa only [zero_mul,add_zero] using
        B6401Main.degZ_contactDeriv_le (natDegree_Z_le_of_wYZ seed0.le) k j i
    have h := B6402ScalarLift.seed_constant (contactDeriv F) d0
    change cLiftZ (evalZContact (contactDeriv F) 0)=contactDeriv F at h
    rw [B6401Main.evalZContact_contactDeriv,evalZContact_cLiftZ,inv] at h
    simpa [cLiftZ] using h.symm
  have irreducible := B6402ScalarLift.irreducible F₀ irr
  have degF j : (F.coeff j).natDegree=(F₀.coeff j).natDegree := by
    dsimp only [F,cLiftZ]
    rw [coeff_map]
    exact natDegree_map_eq_of_injective (Polynomial.map_injective _ Polynomial.C_injective) _
  have fweight : wdeg wY F=WF := cLiftZ_wdeg.trans weight
  have seed0 : wYZ 0 F=0 := B6402ScalarLift.constant_height F₀
  have mix5 : mixed 1 F≤5 := by
    rw [mixed_le_iff]
    intro j a b hne
    have dz : (((F.coeff j).coeff a).coeff b).natDegree≤0 := natDegree_Z_le_of_wYZ seed0.le j a b
    have hja : F.coeff j≠0 := fun h0 => hne (by simp [h0])
    have hj : j≤1 := (le_natDegree_of_ne_zero hja).trans sdeg.le
    have ha_ne : (F.coeff j).coeff a≠0 := fun h0 => hne (by simp [h0])
    have ha : a≤(F.coeff j).natDegree := le_natDegree_of_ne_zero ha_ne
    rw [degF j] at ha
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl <;> omega
  have ordSeed : wYZ 1 F≤1755 := by
    rw [wYZ_le_iff]
    intro j a b hne
    have h := (mixed_le_iff 1 5 F).mp mix5 j a b hne
    omega
  let loc (i : I) := localized (BinaryIRSProfile.domain i) (linePow u (fun _=>0) 1 i) fcZ
  have nz i : loc i≠0 := localShift_ne_zero (C (BinaryIRSProfile.domain i)) (linePow u (fun _=>0) 1 i) fcZ
    (eq ▸ irreducible.ne_zero)
  have wmin : 5242874≤WF := by norm_num [wY] at low; omega
  let f : Model u (fun _=>0) 1 := {
    WF:=WF, fc:=fcZ, F:=F, eq:=eq, fw:=fweight, qz:=ordSeed.trans (by decide), slope:=sdeg,
    invariant:=finv, irreducible:=irreducible, lifted:=irreducible_liftCRat_cLiftZ irr,
    degree:=fun j => by
      rw [degF]
      rcases j with _ | (_ | j)
      · exact deg0
      · rw [quart]; decide
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : F₀.natDegree<j+2),natDegree_zero]; omega
    quartic:=(degF 1).trans quart, lower:=(by decide : wY-1≤5242874).trans wmin,
    k:=fun i => exactTwOrd (loc i), ord:=fun i => twOrdGE_exactTwOrd (nz i),
    exactOrd:=fun i => exists_twCoeff_exactTwOrd (nz i) }
  let L := S.filter fun P => G_val f.WF f.k (fits u P)<20972
  let U1 := S.filter fun P => 20972≤G_val f.WF f.k (fits u P) ∧ G_val f.WF f.k (fits u P)≤26999
  let U2 := S.filter fun P => 27000≤G_val f.WF f.k (fits u P)
  have passL {P : K[X]} (hP : P∈L) : P∈S := (Finset.mem_filter.mp hP).1
  have passU1 {P : K[X]} (hP : P∈U1) : P∈S := (Finset.mem_filter.mp hP).1
  have passU2 {P : K[X]} (hP : P∈U2) : P∈S := (Finset.mem_filter.mp hP).1
  have lowCount := remaining u F₀ f rfl wmin range res L
    (fun P h => deg P (passL h)) (fun P h => many P (passL h))
    (fun P h => zero P (passL h)) (fun P h => (Finset.mem_filter.mp h).2)
    (fun P h => admit P (passL h))
  have lower : (5242874:ℚ)/1048575≤(f.WF:ℚ)/wY := by
    change (5242874:ℚ)/1048575≤(WF:ℚ)/1048575
    exact div_le_div_of_nonneg_right (by exact_mod_cast wmin) (by decide)
  have upper : (f.WF:ℚ)/wY≤28/5 := range.le
  have onF_lift {T : Finset (K[X])} (hT : ∀ P∈T, P∈S) :
      ∀ z P, P∈T → evalContact (evalZContact f.F z) P=0 := fun z P h => by
    change evalContact (evalZContact (cLiftZ F₀) z) P=0
    rw [evalZContact_cLiftZ]; exact zero P (hT P h)
  have high2 := B6407ScalarLargeGap.scalar_of_cover2 B6407ScalarLargeGap.scalarCover2 f mix5 lower upper U2 (fits u)
    (fun P h => deg P (passU2 h)) (fun P h => many P (passU2 h))
    (fun P h i hi => (Finset.mem_filter.mp hi).2) (onF_lift (fun _ h => passU2 h))
    (fun P h => (Finset.mem_filter.mp h).2)
  have high1 : U1.card≤50000 := by
    by_cases hWF : f.WF≤5512000
    · have cu1a : (f.WF:ℚ)/wY≤5512000/1048575 := by
        change (WF:ℚ)/1048575≤5512000/1048575
        exact div_le_div_of_nonneg_right (by exact_mod_cast hWF) (by decide)
      have h := B6407ScalarLargeGap.scalar_of_cover1a B6407ScalarLargeGap.scalarCover1a f mix5 lower cu1a U1 (fits u)
        (fun P h => deg P (passU1 h)) (fun P h => many P (passU1 h))
        (fun P h i hi => (Finset.mem_filter.mp hi).2) (onF_lift (fun _ h => passU1 h))
        (fun P h => (Finset.mem_filter.mp h).2.1)
      omega
    · by_cases hd : 2*2097152≤5*(B6402OrderProfile.count f.k 0+B6402OrderProfile.count f.k 1)
      · have cl1b : (5512000:ℚ)/1048575≤(f.WF:ℚ)/wY := by
          change (5512000:ℚ)/1048575≤(WF:ℚ)/1048575
          exact div_le_div_of_nonneg_right (by exact_mod_cast (show 5512000≤f.WF by omega)) (by decide)
        have h := B6407ScalarLargeGap.scalar_of_cover1b B6407ScalarLargeGap.scalarCover1b f mix5 cl1b upper hd U1 (fits u)
          (fun P h => deg P (passU1 h)) (fun P h => many P (passU1 h))
          (fun P h i hi => (Finset.mem_filter.mp hi).2) (onF_lift (fun _ h => passU1 h))
          (fun P h => (Finset.mem_filter.mp h).2.1)
        omega
      · exact band1b u F₀ f rfl (by omega) range res (by omega) U1
          (fun P h => deg P (passU1 h)) (fun P h => many P (passU1 h))
          (fun P h => zero P (passU1 h)) (fun P h => (Finset.mem_filter.mp h).2)
  have sub : S⊆L∪(U1∪U2) := by
    intro P h
    by_cases h1 : G_val f.WF f.k (fits u P)<20972
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,h1⟩)
    · by_cases h2 : G_val f.WF f.k (fits u P)≤26999
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,by omega,h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,by omega⟩))
  have tot := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add lowCount ((Finset.card_union_le _ _).trans (Nat.add_le_add high1 high2))))
  omega

theorem of_remainingOn {accept : (I → K) → K[X] → Prop}
    (remaining : RemainingScalarOn accept) (band1b : Band1bScalar) : HardListOn accept :=
  of_remainingOn_at remaining band1b

theorem of_remaining (remaining : RemainingScalar) (band1b : Band1bScalar) : HardList := by
  have rem : RemainingScalarOn (fun _ _ => True) := by
    intro u F₀ f lift lo hi res S deg many roots gap _
    exact remaining u F₀ f lift lo hi res S deg many roots gap
  intro u F WF fc repr irr inv slope weight quart deg0 low hi range res S deg many roots
  exact of_remainingOn rem band1b u F WF fc repr irr inv slope weight quart deg0 low hi range res S deg many roots
    (fun _ _ => trivial)

end ProximityPrize.SubmissionBinaryLower.B6407HardScalarResidual
