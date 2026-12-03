import ProximityPrize.SubmissionLower.CP_CubicContactSites
import ProximityPrize.SubmissionLower.CP_NeckCubicCompulsory

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Research6977.NeckCubicSites
noncomputable section
open Finset Polynomial K1_14
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (law JetRow)
open MixedCubicPrepare (fibre)
open MixedCubicPole (Local base atTag parameter)
open scoped Polynomial Classical BigOperators

open MixedCubicDeepSites
open K1 K1_14_1 Lower6960
private abbrev φ := algebraMap K L

/-- At 54,0 compulsory fibres the existing common-agreement count pays
the entire cubic, including the initial normalization tags. Otherwise every
compulsory fibre is shortened, and all remaining charts have order at most three. -/
theorem selected {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ)
    (lo : 2329 ≤ M.overhead) (hi : M.overhead ≤ 2333)
    (G : Jet) (gi : Irreducible G) (gs : G.natDegree = 1)
    (src : MixedCubicNative.NativeLaw G) (two : src.A.natDegree=2) :
    let v := MixedCubicNative.tagWidth G
    ∃ (removed : Finset I) (T : Finset K) (loc off : L[X]) (S : K → L[X]) (a b : Ordinate),
      removed.card ≤ 54000 ∧ T ⊆ MixedCubicNative.OnCubic M F G ∧
      (MixedCubicNative.OnCubic M F G).card ≤ T.card+(removed.card+2)*v ∧
      loc = FrobeniusLocator.locator nodeL removed ∧ loc.natDegree = removed.card ∧
      (∀ z∈T,liftPoly (F.scalar z)=off+loc*S z ∧ (S z).natDegree≤131071+M.overhead.toNat-removed.card) ∧
      a ≠ 0 ∧ a.natDegree = 2 ∧ b.natDegree ≤ 3 ∧ (zView a).natDegree ≤ v ∧ (zView b).natDegree ≤ v ∧
      Irreducible (law a b) ∧
      (∀ z∈T,ordEval (φ (M.label z)) (S z) a*(S z).derivative=ordEval (φ (M.label z)) (S z) b) ∧
      ((MixedCubicNative.OnCubic M F G).card ≤ 17397674102538474+54001*v ∨ removed.card < 54000 ∧
        let recv := fun i => (φ (M.word i)-off.eval (nodeL i))/loc.eval (nodeL i)
        let chartAt := fun i => MixedCubicChart.chart C (Polynomial.X : L[X]) (nodeL i) (C (C (recv i))) 1 (law a b)
        (∀ i ∉ removed, ¬ Polynomial.X^4 ∣ chartAt i) ∧
        Guarded ((univ \ removed).filter fun i => Polynomial.X^3 ∣ chartAt i)
          T nodeL recv (fun z => φ (M.label z)) S a b v) := by
  intro v
  let T₀ := MixedCubicNative.OnCubic M F G
  have inj : Function.Injective M.label := fun _ _ eq => sub_left_inj.mp eq
  obtain ⟨A,B,bad,data⟩ := MixedCubicNative.folded src gi gs two T₀ F.scalar M.label inj
    (fun z hz => (mem_filter.mp hz).2)
  change MixedCubicNative.GraphData F G A B bad at data
  let allSites := univ.filter fun i => MixedCubicPrepare.compulsory A B (nodeL i) (φ (M.word i)) v
  obtain ⟨removed,sub,card⟩ := exists_subset_card_eq (s:=allSites) (min_le_left allSites.card 54000)
  have cap : removed.card ≤ 54000 := card.trans_le (min_le_right ..)
  have sites (i : I) (hi : i∈removed) := (mem_filter.mp (sub hi)).2
  obtain ⟨T,off,loc,S,a,b,subT,fee,_,degree,words,na,dy,db,za,zb,ir,locator,⟨g,gy,sa,sb⟩,onLaw⟩ :=
    MixedCubicPrepare.prepare_with_factors M F G A B bad data removed (by omega) sites
  refine ⟨removed,T,loc,off,S,a,b,cap,subT,fee,locator,degree,words,na,dy,db,za,zb,ir,onLaw,?_⟩
  by_cases full : removed.card=54000
  · left
    let regular := MixedCubicNative.OnCubic M F G \ bad
    have rare (i : I) (mem : i∈removed) :
        (regular.filter fun z => (F.scalar z).eval (node i)≠M.word i).card ≤ v := by
      apply le_trans (card_le_card (t := regular.filter (fun z => (liftPoly (F.scalar z)).eval (nodeL i)≠φ (M.word i))) ?_)
        (MixedCubicPrepare.compulsory_misses M F G A B bad data i (sites i mem))
      intro z hz
      obtain ⟨kept,miss⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨kept,fun eq => miss (φ.injective ((Polynomial.eval_map_apply φ _).symm.trans eq))⟩
    have paid := NeckCompulsoryWords.count M F regular (sdiff_subset.trans (filter_subset ..)) lo hi removed full rare
    have size := card_sdiff_add_card_eq_card data.2.2.2.2.2.2.1
    change regular.card+bad.card=(MixedCubicNative.OnCubic M F G).card at size
    have fee := data.2.2.2.2.2.2.2.1
    change bad.card≤v at fee
    change regular.card≤17397674102538474+54000*v at paid
    omega
  refine Or.inr ⟨by omega,?_⟩
  have all : removed=allSites := eq_of_subset_of_card_le sub (by omega)
  let recv (i : I) := (φ (M.word i)-off.eval (nodeL i))/loc.eval (nodeL i)
  let chartAt (i : I) := MixedCubicChart.chart C (Polynomial.X : L[X]) (nodeL i) (C (C (recv i))) 1 (law a b)
  constructor
  · intro i kept fourth
    have unit : loc.eval (nodeL i) ≠ 0 := by
      rw [locator]; exact fun zero => kept ((FrobeniusLocator.Principal.locator_eval_zero_iff nodeL
        (φ.injective.comp node.injective) removed i).mp zero)
    have now := fourth_compulsory a b na ir dy.le db v zb (nodeL i) (recv i) fourth
    have old := compulsory_before_shortening loc off (nodeL i) (φ (M.word i)) unit data.1
      data.2.2.2.2.2.1 data.2.2.2.2.1 gy sa sb now
    exact kept (all ▸ (mem_filter.mpr ⟨mem_univ _,old⟩ : i∈allSites))
  · apply guarded _ T nodeL recv _ (fun _ _ _ _ h => sub_left_inj.mp (φ.injective h)) S a b na ir dy.le db v zb
    · intro i hi; exact (mem_filter.mp hi).2
    · exact onLaw

#print axioms selected

end
end Research6977.NeckCubicSites
