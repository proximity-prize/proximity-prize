import ProximityPrize.SubmissionBinaryLower.MixedP64Numbers6407
import ProximityPrize.SubmissionBinaryLower.MixedP64Capture6407
import ProximityPrize.SubmissionBinaryLower.ShearedP64Labels6407
import ProximityPrize.SubmissionBinaryLower.B6407CapSound
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedP64

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407TotalDegree P64LineOrder B6402PrimarySystem B6402InterpolationPrice
open B6402RegularSystem B6407IntFarkas P64Caps.Weighted B6402SeedCoordinates
open B6407HybridP64 (A BadOn6407 linePow)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev priceWeight : ℕ := 29538090525
abbrev priceGap : ℕ := 36380728
abbrev priceDegree : ℕ := 28154
abbrev cap (q : ℕ) : ℕ := q*6000000000000000000-2097152*(106*q)

private def witness (q : ℕ) : CapWitness :=
  { useP64:=true,h0:=170,q_aux:=17179869184,slack:=111,P0:=664,
    M0:=433110,Cd:=2141201024,Ch:=17179981862*q,c1Bkt:=0,c0Bkt:=0 }

theorem priced_check (q : ℕ) (hq : q=1 ∨ q=2) :
    Binary6407NativeCaps.allowance 7806 priceDegree priceWeight priceGap q (finalSeed q) (cap q)
      (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem exception_fee (q H : ℕ) (hq : q=1 ∨ q=2) (ht : H≤106*q) :
    exceptionalCost 1430 206*(auxSeed q+1+(22894+16*206+2)*H)≤
    regularCost 22434 1430 8012 206*(auxSeed q+1430*H+1) := by
  rcases hq with rfl|rfl <;> norm_num [exceptionalCost,regularCost,auxSeed] at ht ⊢ <;> omega

def Covered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  5511800≤f.WF ∧ f.WF≤5512419 ∧ ∀ i,f.k i=2

theorem labels_of_covered {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (ht : mixed q f.F<106*q) (kind : Covered f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  classical
  by_cases big : 30000≤B6407LabelAlphabet.charge f
  · exact B6407LabelAlphabet.labels_of_large_charge hq f ht big S P Az pd van pa agree bad
  obtain ⟨lower,upper,two⟩ := kind
  have w : wY=1048575 := rfl
  have room : mixed q f.F≤auxSeed q := by unfold auxSeed; omega
  have fifth : 5*q≤mixed q f.F := by
    let a := (f.F.coeff 1).coeff 4
    have nz : a≠0 := by
      change (f.F.coeff 1).coeff 4≠0
      rw [←f.quartic,coeff_natDegree]
      apply leadingCoeff_ne_zero.mpr
      intro z
      have t := f.quartic
      rw [z,natDegree_zero] at t
      omega
    have h := (mixed_le_iff q (mixed q f.F) f.F).mp le_rfl 1 4 a.natDegree
      (leadingCoeff_ne_zero.mpr nz)
    omega
  have budget : TotalSurplus («I»:=I) f.F wY W0 1430 q (auxSeed q) (mixed q f.F) 8012 206 22434 := by
    have total := slope_one_quartic f.F f.slope (f.degree 0) f.quartic
    apply budget_of_arithmetic f.F _ _ factorMin _ _ _ _ _ _ _
      (by decide) (by decide) (by decide) f.slope total (f.fw.symm ▸ lower) rfl
      (by unfold auxSeed; omega) (by unfold auxSeed; omega)
      (by unfold auxSeed; omega) (by unfold auxSeed; omega)
    rw [BinaryLargeGap.index_card,w,show N=2097152 from rfl]
    exact actual_arithmetic q (mixed q f.F) hq fifth ht.le
  let y := linePow u₀ u₁ q
  have hy := B6407HybridP64.linePow_natDegree_le u₀ u₁ q
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (y i) f.fc) 2 := by
    rw [←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ p r,p+r=2 ∧ twCoeff (localized (BinaryIRSProfile.domain i) (y i) f.fc) p r≠0 := by
    rw [←two i]
    exact f.exactOrd i
  obtain ⟨Q,E,qn,qdeg,qs,qw,olow,esize,capture⟩ :=
    mixed_total_cleared (w:=wY) (W:=W0) (WF:=f.WF) (s:=1430) (q:=q)
      (T:=auxSeed q) (H:=mixed q f.F) (m:=8012) (b:=206) (J:=22434) (JB:=22894)
      (by decide) (by decide) room (by decide) (by decide) (by decide) (by decide) (by decide)
      BinaryIRSProfile.domain y hy f.fc f.F f.eq le_rfl f.fw.le (by omega) f.irreducible
      f.slope f.invariant f.lifted f.degree f.quartic ord exactOrd (exception_fee q _ hq ht.le) budget
  rw [BinaryLargeGap.index_card,show N=2097152 from rfl] at esize
  let good := B6402HardAuxiliary.regular (fun _ : I => 2) BinaryIRSProfile.domain f.F
  let exc := B6402HardAuxiliary.exceptional (fun _ : I => 2) BinaryIRSProfile.domain f.F
  have full : B6402HardAuxiliary.marked (fun _ : I => 2)=Finset.univ := by
    simp [B6402HardAuxiliary.marked]
  have rg (i : I) : i∈good ↔ evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0 := by
    unfold good B6402HardAuxiliary.regular
    rw [full]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have ex (i : I) : i∈exc ↔ evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)=0 := by
    unfold exc B6402HardAuxiliary.exceptional
    rw [full]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have dj : Disjoint good exc := Finset.disjoint_left.mpr
    (fun i hi hj => (rg i).mp hi ((ex i).mp hj))
  have un : good∪exc=Finset.univ := by
    ext i
    rw [Finset.mem_union,rg,ex]
    simp only [Finset.mem_univ,iff_true]
    exact (Classical.em _).symm
  have part := Finset.card_union_of_disjoint dj
  rw [un,Finset.card_univ,BinaryLargeGap.index_card,show N=2097152 from rfl] at part
  have exEq : exc=B6407LabelAlphabet.exceptions f := by
    unfold exc B6402HardAuxiliary.exceptional B6407LabelAlphabet.exceptions B6407LabelFibre.exceptional
    rw [full]
    ext i
    simp [two i]
  have charge : exc.card≤29999 := by
    have c := Nat.le_add_right (B6407LabelAlphabet.exceptions f).card (3*(B6407LabelAlphabet.forced f).card)
    change (B6407LabelAlphabet.exceptions f).card≤B6407LabelAlphabet.charge f at c
    rw [exEq]
    omega
  have whi : weightedSupportDegree Q wY≤priceWeight := by
    change weightedSupportDegree Q wY+2*206*good.card≤W0+1430*(f.WF-(wY-1)) at qw
    unfold W0 at qw
    unfold priceWeight
    omega
  have sd j a : ((Q.coeff j).coeff a).natDegree≤finalSeed q := (qs j a).trans (by
    unfold auxSeed finalSeed
    omega)
  let clean := S\E
  have memS {z : K} (h : z∈clean) : z∈S := (Finset.mem_sdiff.mp h).1
  have roots (z : K) (hz : z∈clean) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    apply capture z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) (pd z (memS hz))
      (fun i => by simpa only [y,B6407HybridP64.eval_linePow] using agree z (memS hz) i)
      (van z (memS hz))
    rw [BinaryLargeGap.index_card,show N=2097152 from rfl]
    exact (by decide +kernel : W0<2*((8012-206)*A+206*2097152)).trans_le
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (8012-206) (pa z (memS hz))) _))
  have gap (z : K) (hz : z∈clean) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*7806:ℤ)*((Az z).card-(A:ℤ))≤(priceGap:ℤ) := by
    have sb (i : I) : (19902:ℤ)≤lineOrd Q (BinaryIRSProfile.domain i) (y i) := by
      exact_mod_cast olow i
    have ss := Finset.sum_le_sum (fun i (_ : i∈Az z) => sb i)
    simp only [Finset.sum_const,nsmul_eq_mul] at ss
    have ww : (weightedSupportDegree Q wY:ℤ)≤(priceWeight:ℤ) := by exact_mod_cast whi
    have nn : (A:ℤ)≤(Az z).card := by exact_mod_cast pa z (memS hz)
    change (weightedSupportDegree Q wY:ℤ)-(∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (y i):ℤ))+_≤_
    norm_num [priceGap,priceWeight,A] at ww nn ⊢
    linarith only [ss,ww,nn]
  have price := B6407CapSound.priced_labels u₀ u₁ 7806 priceDegree (finalSeed q)
    priceWeight priceGap q (cap q) (witness q) hq (priced_check q hq) Q qn whi qdeg sd
    clean P Az (fun z hz => pd z (memS hz)) roots (fun z hz => pa z (memS hz))
    (fun z hz => agree z (memS hz)) (fun z hz => bad z (memS hz)) gap
  have size := (Nat.cast_le (α:=ℚ)).mp price
  have cover := (Finset.card_le_card (show S⊆clean∪E from by
    intro z hz
    by_cases h : z∈E
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩))).trans (Finset.card_union_le _ _)
  have limit : 2097152*(106*q)≤q*6000000000000000000 := by omega
  have ecap := esize.trans (Nat.mul_le_mul_left 2097152 ht.le)
  exact (cover.trans (Nat.add_le_add size ecap)).trans (Nat.sub_add_cancel limit).le

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<30000 → ¬B6407RectangularLabel.CappedRegular f → ¬B6407TotalDegreeMixedLabel.Covered f → ¬B6407GradedShear.WideCovered f → ¬B6407ZeroMiddle.FullCovered f → ¬B6407QuarticPencil.Covered f → ¬B6407ShearEdge.Covered f → ¬B6407TangentInterpolation.Covered f → ¬B6407ShearHeight.Covered f → ¬B6407ShearedP64.Covered f → ¬Covered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407ShearedP64.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
    notPencil notEdge notTangent notHeight notShear S P Az deg van many agree bad gap dense
  by_cases cut : Covered f
  · exact labels_of_covered hq f ht cut S P Az deg van many agree bad
  · exact rest hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
      notPencil notEdge notTangent notHeight notShear cut S P Az deg van many agree bad gap dense

theorem protocol (labels : RemainingLabels) : ProtocolClaim 6407 78694863 268435456 :=
  B6407ShearedP64.protocol (labels_reduction labels)

end ProximityPrize.SubmissionBinaryLower.B6407MixedP64
