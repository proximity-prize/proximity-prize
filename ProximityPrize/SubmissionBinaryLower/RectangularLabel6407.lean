import ProximityPrize.SubmissionBinaryLower.RectangularBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.RectangularLabelBudget6407
import ProximityPrize.SubmissionBinaryLower.LabelAlphabet6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularLabel

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6402MixedDegree B6407RectangularOrdinate B6407RectangularLabelBudget
open B6402PrimarySystem P64LineOrder
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1200
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


def CappedRegular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  5504993≤f.WF ∧ (∀ i,f.k i=2) ∧ ((f.F.coeff 1).coeff 4).derivative=0 ∧
    ∀ i,evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0

private theorem cap_f0 {A : Type*} [CommRing A] [CharP A 2] (F : ContactPoly A)
    (inv : contactDeriv F=0) (degree : (F.coeff 0).natDegree≤5)
    (even : ((F.coeff 1).coeff 4).derivative=0) : (F.coeff 0).natDegree≤4 := by
  have k := congrArg (fun p : ContactPoly A => p.coeff 1) inv
  rw [coeff_contactDeriv,coeff_zero] at k
  simp only [one_ne_zero,ite_false,Nat.sub_self] at k
  have l := congrArg (fun p : BiPoly A => p.coeff 4) k
  rw [coeff_add,coeff_dXBi,coeff_derivative,even,coeff_zero,zero_add] at l
  have two : (2 : Polynomial A)=0 := CharP.cast_eq_zero _ 2
  have four : (4 : Polynomial A)=0 := by linear_combination 2*two
  have h5 : (F.coeff 0).coeff 5=0 := by
    simpa only [show (4:ℕ)+1=5 by decide,Nat.cast_ofNat,four,zero_add,mul_one] using l
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases eq_or_ne j 5 with rfl|ne
  · exact h5
  exact coeff_eq_zero_of_natDegree_lt (degree.trans_lt (by omega))

private theorem ydegree {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (even : ((f.F.coeff 1).coeff 4).derivative=0) : ydeg f.F=4 := by
  have all (j : ℕ) : (f.F.coeff j).natDegree≤4 := by
    rcases j with _|(_|j)
    · exact cap_f0 f.F f.invariant (f.degree 0) even
    · exact f.quartic.le
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [f.slope]; omega),natDegree_zero]
      decide
  apply Nat.le_antisymm ((ydeg_le_iff f.F 4).mpr all)
  have h := (ydeg_le_iff f.F (ydeg f.F)).mp le_rfl 1
  rwa [f.quartic] at h

private theorem price {q : ℕ} (hq : q=1 ∨ q=2) :
    max ((seed q+48*(106*q):ℕ):ℚ)
      (B6407HybridP64.arklibBoundPowQ q 297 (seed q+48*(106*q)))≤
    ((q*6000000000000000000-2097152*(106*q):ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem native_budget {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (hq : q=1 ∨ q=2) (lo : 5504993≤f.WF) (_hh : mixed q f.F≤106*q) (yd : ydeg f.F=4) :
    B6407RectangularRegular.Surplus («I»:=I) f.F wY W 48 q (seed q) (106*q) 48 15 105 := by
  let T := seed q
  apply B6407RectangularBudgetBridge.graded f.F wY W 48 48 15 105 q (seed q) (106*q)
    (by decide) (by decide) (by decide)
  rw [BinaryLargeGap.index_card,show N=2097152 from rfl,f.fw,yd,show wY=1048575 from rfl]
  exact numeric_surplus q f.WF (106*q) hq lo le_rfl

private theorem native_raw {u₀ u₁ : I→K} {q : ℕ}
    (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q) (ht : mixed q f.F<106*q) (kind : CappedRegular f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤297 ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤seed q+48*(106*q)) ∧ E.card≤Fintype.card I*(106*q) ∧
      ∀ z∉E,∀ P : K[X],∀ Az : Finset I,P.natDegree≤wY →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        evalContact (evalZContact f.F z) P=0 →
        W<2*((48-15)*Az.card+15*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  obtain ⟨lo,two,even,reg⟩ := kind
  let T := seed q
  have hh : mixed q f.F≤106*q := ht.le
  have room : 106*q≤T := Nat.mul_le_mul_right q (by decide)
  have yd := ydegree f even
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) 2 := by
    rw [←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ a b,a+b=2 ∧
      twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) a b≠0 := by
    rw [←two i]
    exact f.exactOrd i
  have bud' := native_budget f hq lo hh yd
  exact B6407RectangularRegular.ordinary_equation («K»:=K) («I»:=I)
    (w:=wY) (W:=W) (WF:=f.WF) (s:=48) (q:=q) (T:=T) (H:=106*q) (m:=48) (b:=15) (J:=105)
    (by decide) (by decide) room (by decide) BinaryIRSProfile.domain (linePow u₀ u₁ q)
    (B6407HybridP64.linePow_natDegree_le _ _ _) f.fc f.F f.eq hh
    f.irreducible f.slope f.invariant f.lifted yd.le f.quartic ord exactOrd reg bud'

private theorem count_by_equation {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (Q : BiPoly (Polynomial K)) (E : Finset K)
    (proper : Q≠0) (cap : Q.natDegree≤297)
    (Zcap : ∀ j a,((Q.coeff j).coeff a).natDegree≤seed q+48*(106*q))
    (Ebound : E.card≤2097152*(106*q))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (root : ∀ z∈S,z∉E → BCHKSSubstitutionVanish.triEval Q z (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  classical
  let S₀ := S\E
  have back {z : K} (hz : z∈S₀) : z∈S := (Finset.mem_sdiff.mp hz).1
  have roots (z : K) (hz : z∈S₀) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 :=
    root z (back hz) (Finset.mem_sdiff.mp hz).2
  have qpos : 1≤q := by clear * - hq; omega
  have ar := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos Q 297 (seed q+48*(106*q))
    proper cap Zcap S₀ P Az (fun z hz => pd z (back hz)) roots (fun z hz => pa z (back hz))
    (fun z hz i hi => (agree z (back hz) i).mp hi) (fun z hz => bad z (back hz))
  have size := (Nat.cast_le (α:=ℚ)).mp (ar.trans (price hq))
  have cov := (Finset.card_le_card (show S⊆S₀∪E from by
    intro z hz
    by_cases h : z∈E
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩))).trans (Finset.card_union_le _ _)
  have budget : 2097152*(106*q)≤q*6000000000000000000 := by
    rcases hq with rfl|rfl <;> decide +kernel
  exact (cov.trans (Nat.add_le_add size Ebound)).trans (Nat.sub_add_cancel budget).le

private theorem retained_roots {u₀ u₁ : I→K} {q : ℕ}
    (F : ContactPoly (Polynomial K)) (Q : BiPoly (Polynomial K)) (E : Finset K)
    (all : ∀ z∉E,∀ P : K[X],∀ Az : Finset I,P.natDegree≤wY →
      (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
      evalContact (evalZContact F z) P=0 →
      W<2*((48-15)*Az.card+15*Fintype.card I) →
      BCHKSSubstitutionVanish.triEval Q z P=0)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (root : ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) :
    ∀ z∈S,z∉E → BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
  intro z hz no
  apply all z no (P z) (Az z) (pd z hz)
  · intro i; rw [eval_linePow]; exact agree z hz i
  · exact root z hz
  · rw [BinaryLargeGap.index_card,show N=2097152 from rfl]
    exact (by decide +kernel : W<2*((48-15)*A+15*2097152)).trans_le
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (48-15) (pa z hz)) _))

private theorem exception_bound {H q : ℕ} (E : Finset K)
    (ec : E.card≤Fintype.card I*H) (fh : H≤106*q) : E.card≤2097152*(106*q) := by
  rw [BinaryLargeGap.index_card,show N=2097152 from rfl] at ec
  exact ec.trans (Nat.mul_le_mul_left _ fh)

theorem labels_of_capped_regular {u₀ u₁ : I→K} {q : ℕ}
    (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q) (ht : mixed q f.F<106*q) (kind : CappedRegular f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (root : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  obtain ⟨Q,E,proper,cap,Zcap,ec,all⟩ := native_raw hq f ht kind
  exact count_by_equation (u₀:=u₀) (u₁:=u₁) (q:=q) hq Q E proper cap Zcap
    (exception_bound (H:=106*q) (q:=q) E ec le_rfl) S P Az pd
    (retained_roots (u₀:=u₀) (u₁:=u₁) (q:=q) f.F Q E all S P Az pd root pa agree) pa agree bad

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF≤5540540 → wYZ q f.F≤1902 → mixed q f.F<40*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<36774 → ¬CappedRegular f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407LabelAlphabet.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed' height outside stationary spatial charge S P Az deg van many agree bad gap dense
  by_cases kind : CappedRegular f
  · exact labels_of_capped_regular hq f (height.trans (by omega)) kind S P Az deg van many agree bad
  · exact rest hq f lo hi seed' height outside stationary spatial charge kind
      S P Az deg van many agree bad gap dense

end ProximityPrize.SubmissionBinaryLower.B6407RectangularLabel
