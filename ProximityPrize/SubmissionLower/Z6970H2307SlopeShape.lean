import ProximityPrize.SubmissionLower.Z6970ExpandedCappedArithmetic
import ProximityPrize.SubmissionLower.Z6969Pack0832

section ZMerged_Z6970ExpandedMomentCompute
set_option Elab.async false

-- merged module Z6970ExpandedPrimarySupport
section Merged_Z6970ExpandedPrimarySupport

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

namespace ExpandedPrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (SourcePolynomial SourceExponent Local topWeight toRow)
open P3 (I K node)
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open MvPolynomial (mem_support_iff monomial)
open ExpandedColumns6970
open ExpandedTaper6970 (cap)
open scoped BigOperators

open P0_9_2 (weight_eq_sum map_independent_family pointContact high_monomial_vanishes)
open ExpandedColumns6970 (sumCount sumIndex sumDifferentiated sumGrade sumOld)

def primaryBox : Shape := ⟨4024, 1679, 500⟩

def TrueWeightLE {n : ℕ} (D : ℕ) (P : Row n) (T : ℕ) : Prop :=
  ∀ m ∈ P.support, (P.coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ T

def JetsBounded (P : Row 4) : Prop := ∀ m ∈ P.support, m ∈ jetExponents

theorem row_bounds {A D : ℕ} (Q : Source A D) :
    InBox (shape (toRow Q.1)) primaryBox ∧
    TrueWeightLE D (toRow Q.1) (3000*A-1) ∧ JetsBounded (toRow Q.1) := by
  classical
  have h (m : Fin 4 →₀ ℕ) (hm : m ∈ (toRow Q.1).support) :
      m.sum (fun _ a => a) ≤ 4024 ∧
      m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
      ((toRow Q.1).coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ 3000*A-1 ∧
      m ∈ jetExponents := by
    let n := ((toRow Q.1).coeff m).natDegree
    have hc : (Q.1).coeff (m.optionElim n) ≠ 0 := by
      rw [← MvPolynomial.optionEquivRight_coeff_coeff]
      change ((toRow Q.1).coeff m).coeff n ≠ 0
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact mem_support_iff.mp hm
    have supportBound : ∀ e ∈ Q.1.support, Eligible A D e := Q.2
    obtain ⟨⟨hb, hj, ht, hcap⟩, hw⟩ := supportBound _ (mem_support_iff.mpr hc)
    have hmem : m ∈ jetExponents := by
      change m.weight K1_13_2_2.gradeWeight ≤ 4024 ∧ m.weight K1_13_2_2.oldWeight ≤ 1679 ∧
        m 3 ≤ 500 ∧ m 1+m 2+m 3 ≤ cap (m.weight K1_13_2_2.gradeWeight)
      rw [sumGrade, sumOld]
      rw [sumCount] at hb
      rw [sumIndex] at hj
      rw [sumDifferentiated, sumCount] at hcap
      have htop : m 3 ≤ 500 := by
        simpa only [sumTop, Finsupp.optionElim_apply_some] using ht
      simpa only [Finsupp.optionElim_apply_some] using And.intro hb (And.intro hj (And.intro htop hcap))
    have jb : jetDegreeWeight (d := 3) = (fun v => v.elim 0 (fun _ => 1)) := by
      funext v; cases v <;> rfl
    have ji : jetDerivativeWeight (d := 3) = (fun v => v.elim 0 (fun i => i.val)) := by
      funext v; cases v <;> rfl
    have jw : differentialWeight (d := 3) D =
        (fun v => v.elim 1 (fun i => D - i.val)) := by
      funext v; cases v <;> rfl
    rw [jb] at hb
    rw [ji] at hj
    rw [jw] at hw
    change (m.optionElim n).weight (fun v => v.elim 0 (Pi.single (3 : Fin 4) (1 : ℕ))) ≤ 500 at ht
    simp only [Finsupp.weight_optionElim, zero_mul, zero_add, one_mul] at hb hj ht hw
    rw [Finsupp.weight_single_one_apply] at ht
    rw [weight_eq_sum m (fun _ => 1)] at hb
    rw [weight_eq_sum m (fun i => i.val)] at hj
    rw [weight_eq_sum m (fun i => D - i.val)] at hw
    exact ⟨by simpa only [one_mul] using hb, hj, ht, hw, hmem⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sup_le fun m hm => (h m hm).1
  · exact Finset.sup_le fun m hm => (h m hm).2.1
  · exact MvPolynomial.degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.1
  · exact fun m hm => (h m hm).2.2.2.1
  · exact fun m hm => (h m hm).2.2.2.2

def nodeMap {A D : ℕ} (x y : Geom) : Source A D →ₗ[Geom] Local :=
  (localConstraintAt 3000 x y).domRestrict (Source A D)

def wordMap (A D : ℕ) (w : I → K) : Source A D →ₗ[Geom] (I → Local) :=
  LinearMap.pi fun i => nodeMap (embed (node i)) (embed (w i))

theorem contact_of_word_kernel {A D : ℕ} (w : I → K) (Q : Source A D) (hQ : wordMap A D w Q = 0) :
    Contact w (toRow Q.1) := by
  intro i S hS
  rw [K1_13_2.atJet_toRow]
  have hi : SatisfiesLocalConstraints (d := 3) 3000 (embed (node i)) (embed (w i)) Q.1 := congrFun hQ i
  have hd := pointContact (embed (node i)) (embed (w i)) Q.1 S hS hi
  with_reducible exact hd

theorem local_range_finite (x y : Geom) :
    Module.Finite Geom (LinearMap.range ((localConstraintAt 3000 x y).domRestrict
      (ExpandedTaper6970.space cap))) := by
  have hsub :
      LinearMap.range ((localConstraintAt 3000 x y).domRestrict (ExpandedTaper6970.space cap)) ≤
        LinearMap.range ((localConstraintAt 3000 0 0).domRestrict ExpandedTaper6970.SourceSpace) := by
    rintro _ ⟨Q, rfl⟩
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ ExpandedTaper6970.space cap := ExpandedTaper6970.translate ExpandedTaper6970.cap_antitone x y Q
    change localConstraintAt 3000 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    change localConstraintAt 3000 0 0 R ∈ _
    rw [congrArg (localConstraintAt 3000 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 3000
    · obtain ⟨hg, hj, ht, _⟩ := hR he
      have hw := weight_le_add_mul_totalJetDegree 133671 e
      change e.weight (differentialWeight 133671) ≤ e none + 133671 * e.weight jetDegreeWeight at hw
      have hOld : ExpandedTaper6970.SourceEligible e := ⟨hg,hj,ht,by omega⟩
      have hMono : monomial e (R.coeff e) ∈ ExpandedTaper6970.SourceSpace :=
        (MvPolynomial.monomial_mem_restrictSupport Geom).mpr (Or.inl hOld)
      exact ⟨⟨_, hMono⟩, rfl⟩
    · rw [high_monomial_vanishes _ _ (Nat.le_of_not_gt hx)]
      exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)









end
end ExpandedPrimary6970


end Merged_Z6970ExpandedPrimarySupport

-- merged module Z6970ExpandedRankCharge
section Merged_Z6970ExpandedRankCharge

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

namespace ExpandedWidePrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (Local toRow)
open P3 (I K node)
open ExpandedPrimary6970 (nodeMap wordMap row_bounds primaryBox TrueWeightLE JetsBounded contact_of_word_kernel)
open ExpandedColumns6970
open ExpandedTaper6970 (BlockIndex debit)
open scoped BigOperators
open ExpandedPrimary6970 (local_range_finite)
open P0_9_2 (map_independent_family)

open PolynomialDifferential ReedSolomon.HiddenDerivative

@[irreducible] noncomputable def rankCharge : ℕ := ∑ i : BlockIndex, debit i

theorem rankCharge_eq : rankCharge = ∑ i : BlockIndex, debit i := by
  unfold rankCharge
  rfl

end
end ExpandedWidePrimary6970

end Merged_Z6970ExpandedRankCharge

-- merged module Z6970ExpandedNodeRank
section Merged_Z6970ExpandedNodeRank

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

namespace ExpandedWidePrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (Local toRow)
open P3 (I K node)
open ExpandedPrimary6970 (nodeMap wordMap row_bounds primaryBox TrueWeightLE JetsBounded contact_of_word_kernel)
open ExpandedColumns6970
open ExpandedTaper6970 (BlockIndex debit)
open scoped BigOperators
open ExpandedPrimary6970 (local_range_finite)
open P0_9_2 (map_independent_family)

open PolynomialDifferential ReedSolomon.HiddenDerivative

theorem rank_at_position {A D : ℕ} (x y : Geom) :
    Module.finrank Geom (LinearMap.range (nodeMap (A:=A) (D:=D) x y)) ≤ rankCharge := by
  letI := local_range_finite x y
  have hr := ExpandedTaper6970.local_rank x y
  rw [← rankCharge_eq] at hr
  apply (Submodule.finrank_mono ?_).trans hr
  rintro _ ⟨Q, rfl⟩
  exact ⟨⟨Q.1, fun e he => (Q.2 he).1⟩, rfl⟩

end
end ExpandedWidePrimary6970

end Merged_Z6970ExpandedNodeRank

-- merged module Z6970ExpandedWordRank
section Merged_Z6970ExpandedWordRank

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

namespace ExpandedWidePrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (Local toRow)
open P3 (I K node)
open ExpandedPrimary6970 (nodeMap wordMap row_bounds primaryBox TrueWeightLE JetsBounded contact_of_word_kernel)
open ExpandedColumns6970
open ExpandedTaper6970 (BlockIndex debit)
open scoped BigOperators
open ExpandedPrimary6970 (local_range_finite)
open P0_9_2 (map_independent_family)

open PolynomialDifferential ReedSolomon.HiddenDerivative

private theorem sumConstant {ι : Type*} [Fintype ι] (n : ℕ) :
    (∑ _ : ι, n) = Fintype.card ι * n := by
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

theorem word_rank (A D : ℕ) (hD : 3<D) (w : I → K) :
    Module.finrank Geom (LinearMap.range (wordMap A D w)) ≤ 262144 * rankCharge := by
  letI : Fact (3<D) := ⟨hD⟩
  let nmap (i : I) := nodeMap (A:=A) (D:=D) (embed (node i)) (embed (w i))
  let B (i : I) := LinearMap.range (nmap i)
  let f : Source A D →ₗ[Geom] (∀ i, B i) := LinearMap.pi fun i => (nmap i).rangeRestrict
  let g : (∀ i, B i) →ₗ[Geom] (I → Local) :=
    LinearMap.pi fun i => (B i).subtype.comp (LinearMap.proj i)
  have hw : wordMap A D w = g.comp f := rfl
  rw [hw]
  calc
    _ ≤ Module.finrank Geom (LinearMap.range g) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
    _ ≤ Module.finrank Geom (∀ i, B i) := g.finrank_range_le
    _ = ∑ i, Module.finrank Geom (B i) := Module.finrank_pi_fintype Geom
    _ ≤ ∑ _ : I, rankCharge := Finset.sum_le_sum fun i _ => rank_at_position _ _
    _ = _ := by
      have hc : Fintype.card I = 262144 := Fintype.card_fin _
      exact (sumConstant (ι := I) rankCharge).trans
        (congrArg (fun n : ℕ => n*rankCharge) hc)

end
end ExpandedWidePrimary6970

end Merged_Z6970ExpandedWordRank

-- merged module Z6970ExpandedMoments
section Merged_Z6970ExpandedMoments

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace ExpandedColumns6970
open Finset
open K1_13_2 (cappedCount cumulative)
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open scoped BigOperators

private theorem mem_band {d u t : ℤ} {e : JetExp} :
    e ∈ cappedColumns d u t ↔
      (e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u ∧ (e 3 : ℤ) ≤ t := by
  rw [mem_cappedColumns, K1_13_2_2.mem_cumulativeColumns]
  change (((e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u) ∧
    (e 3 : ℤ) ≤ t) ↔ _
  exact and_assoc

def indexMoment (d : ℕ) : ℤ :=
  24 * (1679 * cappedCount (d : ℤ) 1679 500 -
    ∑ u ∈ Finset.range 1679, cappedCount (d : ℤ) (u : ℤ) 500)

def sourceCount : ℤ := ∑ q ∈ range 4025, cappedCount (gradeCap q) 1679 500

def sourceDegree : ℤ := ∑ q ∈ range 4025, (q : ℤ) * cappedCount (gradeCap q) 1679 500

def sourceIndex24 : ℤ := ∑ q ∈ range 4025, indexMoment (gradeCap q)

private theorem count_range_ge (v j : ℕ) :
    (∑ u ∈ range j, if v ≤ u then (1 : ℕ) else 0) = j-v := by
  have hset : (range j).filter (fun u => v ≤ u) = Ico v j := by
    ext x
    simp [and_comm]
  rw [← sum_filter, ← card_eq_sum_ones, hset, Nat.card_Ico]

theorem indexMoment_eq (d : ℕ) :
    indexMoment d = 24 * ∑ e ∈ cappedColumns d 1679 500, (e.weight oldWeight : ℤ) := by
  let F := cappedColumns d 1679 500
  have hfilter (u : ℕ) (hu : u < 1679) :
      cappedColumns d u 500 = F.filter (fun m => m.weight oldWeight ≤ u) := by
    ext m
    simp only [F, mem_filter, mem_band]
    change ((m.weight K1_13_2_2.gradeWeight : ℤ) = d ∧ (m.weight oldWeight : ℤ) ≤ u ∧ (m 3 : ℤ) ≤ 500) ↔
      (((m.weight K1_13_2_2.gradeWeight : ℤ) = d ∧ (m.weight oldWeight : ℤ) ≤ 1679 ∧ (m 3 : ℤ) ≤ 500) ∧
        m.weight oldWeight ≤ u)
    constructor
    · rintro ⟨ha,hb,hc⟩; exact ⟨⟨ha, by omega, hc⟩, by omega⟩
    · rintro ⟨⟨ha,hb,hc⟩,hd⟩; exact ⟨ha, by omega, hc⟩
  have hswap : (∑ u ∈ range 1679, (cappedColumns d u 500).card) =
      ∑ e ∈ F, (1679 - e.weight oldWeight) := by
    calc
      _ = ∑ u ∈ range 1679, ∑ e ∈ F, if e.weight oldWeight ≤ u then 1 else 0 := by
        apply sum_congr rfl
        intro u hu
        rw [hfilter u (mem_range.mp hu), card_eq_sum_ones, sum_filter]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun e _ => count_range_ge _ _
  have hcast : (∑ u ∈ range 1679, cappedCount d (u : ℤ) 500) =
      ∑ e ∈ F, (1679 - (e.weight oldWeight : ℤ)) := by
    have hu (u : ℕ) := capped_card K1_13_2_2_2.proof (d : ℤ) (u : ℤ) 500
    simp_rw [← hu]
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
    apply sum_congr rfl
    intro e he
    have h := (mem_band.mp he).2.1
    rw [Nat.cast_sub (by exact_mod_cast h), Nat.cast_ofNat]
  unfold indexMoment
  rw [hcast, ← capped_card K1_13_2_2_2.proof d 1679 500]
  have hF : (cappedColumns d 1679 500).card = F.card := rfl
  rw [hF, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  ring

private theorem scaled_grade_columns (A D q : ℕ)
    (hb : D*q ≤ 3000*A) :
    24 * (∑ e ∈ cappedColumns (gradeCap q) 1679 500, (width A D q e : ℤ)) =
      (24 * (3000*(A : ℤ) - (D : ℤ)*q)) * cappedCount (gradeCap q) 1679 500 +
        indexMoment (gradeCap q) := by
  let d := gradeCap q
  have hwidth (e : JetExp) :
      (width A D q e : ℤ) = ((3000 : ℤ)*A - D*q) + e.weight oldWeight := by
    have hsub : D*q ≤ 3000*A + e.weight oldWeight := by omega
    simp only [width, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp_rw [hwidth]
  rw [Finset.sum_add_distrib, mul_add]
  rw [indexMoment_eq, ← capped_card K1_13_2_2_2.proof (gradeCap q : ℤ) 1679 500]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem scaled_columns (A D : ℕ) (hA : 0<A) (hD : 3<D) (hb : D*4024 ≤ 3000*A) :
    24 * ((columns A D hD).card : ℤ) =
      24*(3000*(A : ℤ))*sourceCount - (24*(D : ℤ))*sourceDegree + sourceIndex24 := by
  rw [card_columns A D hA hD]
  simp only [tuples, card_sigma, card_range, Nat.cast_sum]
  rw [mul_sum]
  have hsum : (∑ q ∈ range 4025,
      24 * (∑ e ∈ cappedColumns (gradeCap q) 1679 500, (width A D q e : ℤ))) =
      ∑ q ∈ range 4025,
        (24*(3000*(A : ℤ))*cappedCount (gradeCap q) 1679 500 -
          (24*(D : ℤ))*((q : ℤ)*cappedCount (gradeCap q) 1679 500) + indexMoment (gradeCap q)) := by
    apply sum_congr rfl
    intro q hq
    have hq' : q ≤ 4024 := by have := mem_range.mp hq; omega
    rw [scaled_grade_columns A D q
      ((Nat.mul_le_mul_left D hq').trans hb)]
    ring
  rw [hsum, sum_add_distrib, sum_sub_distrib]
  simp only [sourceCount, sourceDegree, sourceIndex24, mul_sum]

end ExpandedColumns6970

end Merged_Z6970ExpandedMoments

-- merged module Z6970ExpandedMomentCompute
section Merged_Z6970ExpandedMomentCompute

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

namespace ExpandedColumns6970
open Finset
open K1_13_2 (cappedCount cumulative)
open TaperMoments (cumPrefix cumulative_prefix)
open scoped BigOperators

def signedPrefix (d : ℤ) (n : ℕ) : ℤ := if d < 0 then 0 else cumPrefix d.toNat n

private theorem signedPrefix_eq (d : ℤ) (n : ℕ) :
    signedPrefix d n = 24 * ∑ u ∈ range n, cumulative d (u : ℤ) := by
  by_cases hd : d < 0
  · simp [signedPrefix, cumulative, hd]
  · have hc : (d.toNat : ℤ) = d := by omega
    simpa only [signedPrefix, if_neg hd, hc] using (cumulative_prefix d.toNat n).symm

private theorem shift_prefix (d : ℤ) :
    (∑ u ∈ range 1679, cumulative d ((u : ℤ)-1503)) =
      ∑ u ∈ range 176, cumulative d (u : ℤ) := by
  calc
    _ = ∑ u ∈ range (1503+176), cumulative d ((u : ℤ)-1503) := rfl
    _ = _ := by
      rw [sum_range_add]
      have hzero : (∑ u ∈ range 1503, cumulative d ((u : ℤ)-1503)) = 0 := by
        apply sum_eq_zero
        intro u hu
        have hu' := mem_range.mp hu
        have h : (u : ℤ)-1503 < 0 := by omega
        simp [cumulative,h]
      rw [hzero, zero_add]
      apply sum_congr rfl
      intro u _
      have hu : (((1503+u : ℕ) : ℤ)-1503) = u := by push_cast; ring
      exact congrArg (cumulative d) hu

theorem indexMomentFast (d : ℕ) :
    indexMoment d = 24*1679*cappedCount (d : ℤ) 1679 500 -
      signedPrefix d 1679 + signedPrefix ((d : ℤ)-501) 176 := by
  unfold indexMoment
  have hsum : (∑ u ∈ range 1679, cappedCount (d : ℤ) (u : ℤ) 500) =
      (∑ u ∈ range 1679, cumulative (d : ℤ) (u : ℤ)) -
      ∑ u ∈ range 176, cumulative ((d : ℤ)-501) (u : ℤ) := by
    simp only [cappedCount, show ¬ (500 : ℤ) < 0 by decide, if_false]
    rw [sum_sub_distrib]
    have hx : (d : ℤ)-500-1 = (d : ℤ)-501 := by ring
    simp only [hx, show (3 : ℤ)*(500+1)=1503 by decide]
    exact congrArg (fun z : ℤ => (∑ u ∈ range 1679, cumulative (d : ℤ) (u : ℤ))-z)
      (shift_prefix ((d : ℤ)-501))
  rw [hsum, signedPrefix_eq, signedPrefix_eq]
  ring

abbrev TripleMoment := ℤ × ℤ × ℤ

def addMoment (a b : TripleMoment) : TripleMoment :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def computeRow (q : ℕ) : TripleMoment :=
  let d := gradeCap q
  let c := cappedCount (d : ℤ) 1679 500
  (c, q*c, 24*1679*c - signedPrefix d 1679 + signedPrefix ((d : ℤ)-501) 176)

def compute (lo : ℕ) : ℕ → TripleMoment
  | 0 => (0,0,0)
  | n+1 => addMoment (compute lo n) (computeRow (lo+n))

theorem compute_eq (lo n : ℕ) :
    compute lo n =
      (∑ i ∈ range n, cappedCount (gradeCap (lo+i)) 1679 500,
       ∑ i ∈ range n, ((lo+i : ℕ) : ℤ)*cappedCount (gradeCap (lo+i)) 1679 500,
       ∑ i ∈ range n, indexMoment (gradeCap (lo+i))) := by
  induction n with
  | zero => simp [compute]
  | succ n ih => simp only [compute, ih, addMoment, computeRow, sum_range_succ, indexMomentFast]

theorem compute_add (lo a b : ℕ) : compute lo (a+b) =
    addMoment (compute lo a) (compute (lo+a) b) := by
  induction b with
  | zero => simp [compute, addMoment]
  | succ b ih =>
      rw [show a+(b+1) = a+b+1 by omega, compute, compute, ih,
        Nat.add_assoc lo a b]
      rcases compute lo a with ⟨a0,a1,a2⟩
      rcases compute (lo+a) b with ⟨b0,b1,b2⟩
      rcases computeRow (lo+a+b) with ⟨c0,c1,c2⟩
      simp [addMoment,Int.add_assoc,Nat.add_assoc]

end ExpandedColumns6970

end Merged_Z6970ExpandedMomentCompute

end ZMerged_Z6970ExpandedMomentCompute

section ZMerged_Z6970ExpandedMomentData
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace ExpandedColumns6970

private def denN (u : ℕ) : ℕ :=
  let q := Nat.div u 6
  let r := Nat.mod u 6
  let q1 := Nat.sub q 1
  Nat.add (Nat.add (Nat.add (Nat.add 1 (Nat.div (Nat.mul r (Nat.add r 1)) 2))
    (Nat.mul q (Nat.add (Nat.add 22 (Nat.mul 7 r)) (Nat.div (Nat.mul r (Nat.sub r 1)) 2))))
    (Nat.mul (Nat.add 57 (Nat.mul 6 r)) (Nat.div (Nat.mul q q1) 2)))
    (Nat.mul (Nat.mul (Nat.mul 6 q) q1) (Nat.sub q 2))

private theorem cast_mul_sub1_div2 (n : ℕ) :
    ((Nat.div (Nat.mul n (Nat.sub n 1)) 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [Nat.sub_eq, Nat.mul_eq, Nat.div_eq, Nat.add_sub_cancel]
    have h1 : (((k + 1) * k : ℕ) : ℤ) / 2 = ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) - 1) / 2 := by
      push_cast; ring_nf
    rw [← h1]
    exact (Int.natCast_ediv _ 2).symm

private theorem denN_eq (u : ℕ) : (denN u : ℤ) = K1_13_2.denominator (u : ℤ) := by
  unfold denN K1_13_2.denominator
  rw [if_neg (by omega : ¬ (u : ℤ) < 0)]
  have hq : ((Nat.div u 6 : ℕ) : ℤ) = (u : ℤ) / 6 := (Int.natCast_ediv u 6).symm
  have hr : ((Nat.mod u 6 : ℕ) : ℤ) = (u : ℤ) % 6 := (Int.natCast_emod u 6).symm
  have hr1 : ((Nat.div (Nat.mul (Nat.mod u 6) (Nat.add (Nat.mod u 6) 1)) 2 : ℕ) : ℤ) =
      ((Nat.mod u 6 : ℕ) : ℤ) * (((Nat.mod u 6 : ℕ) : ℤ) + 1) / 2 := by
    change (((u % 6 * (u % 6 + 1)) / 2 : ℕ) : ℤ) = _
    rw [Int.natCast_ediv]; push_cast; rfl
  have hr2 : ((Nat.div (Nat.mul (Nat.mod u 6) (Nat.sub (Nat.mod u 6) 1)) 2 : ℕ) : ℤ) =
      ((Nat.mod u 6 : ℕ) : ℤ) * (((Nat.mod u 6 : ℕ) : ℤ) - 1) / 2 := cast_mul_sub1_div2 (u % 6)
  have hq2 : ((Nat.div (Nat.mul (Nat.div u 6) (Nat.sub (Nat.div u 6) 1)) 2 : ℕ) : ℤ) =
      ((Nat.div u 6 : ℕ) : ℤ) * (((Nat.div u 6 : ℕ) : ℤ) - 1) / 2 := cast_mul_sub1_div2 (u / 6)
  have hq3 : ((Nat.mul (Nat.mul (Nat.mul 6 (Nat.div u 6)) (Nat.sub (Nat.div u 6) 1)) (Nat.sub (Nat.div u 6) 2) : ℕ) : ℤ) =
      6 * ((Nat.div u 6 : ℕ) : ℤ) * (((Nat.div u 6 : ℕ) : ℤ) - 1) * (((Nat.div u 6 : ℕ) : ℤ) - 2) := by
    generalize Nat.div u 6 = q
    rcases q with _ | _ | q
    · norm_num
    · norm_num
    · have h1 : Nat.sub (q + 2) 1 = q + 1 := by simp only [Nat.sub_eq]; omega
      have h2 : Nat.sub (q + 2) 2 = q := by simp only [Nat.sub_eq]; omega
      rw [h1, h2]; simp only [Nat.mul_eq]; push_cast; ring
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hq3
  rw [show ((Nat.mod u 6 * (Nat.mod u 6 + 1)).div 2 : ℤ) = _ from hr1,
    show ((Nat.mod u 6 * (Nat.mod u 6).sub 1).div 2 : ℤ) = _ from hr2,
    show ((Nat.div u 6 * (Nat.div u 6).sub 1).div 2 : ℤ) = _ from hq2,
    hq3, hq, hr]

private def denShift (v k : ℕ) : ℕ :=
  cond (Nat.blt v k) 0 (denN (Nat.sub v k))

private theorem denShift_eq (v k : ℕ) :
    (denShift v k : ℤ) = K1_13_2.denominator ((v : ℤ) - (k : ℤ)) := by
  unfold denShift
  by_cases h : v < k
  · rw [Nat.blt_eq.mpr h, Bool.cond_true]
    unfold K1_13_2.denominator; rw [if_pos (by omega)]; rfl
  · have hb : Nat.blt v k = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.blt_eq.mp hl))
    rw [hb, Bool.cond_false, denN_eq]
    congr 1; simp only [Nat.sub_eq]; omega

private def cumSP (d u : ℕ) : ℕ × ℕ :=
  let v := cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d)
  let d2 := Nat.mul 2 d
  (Nat.add (Nat.add (Nat.add (denN v) (denShift v (Nat.add d2 3)))
     (denShift v (Nat.add d2 4))) (denShift v (Nat.add d2 5)),
   Nat.add (Nat.add (denShift v (Nat.add d 1)) (denShift v (Nat.add d 2)))
     (denShift v (Nat.add d 3)))

private theorem cumSP_eq (d u : ℕ) :
    ((cumSP d u).1 : ℤ) - ((cumSP d u).2 : ℤ) = K1_13_2.cumulative (d : ℤ) (u : ℤ) := by
  unfold cumSP K1_13_2.cumulative
  have hneg : ((d : ℤ) < 0 || (u : ℤ) < 0) = false := by
    simp [show ¬ (d : ℤ) < 0 by omega, show ¬ (u : ℤ) < 0 by omega]
  simp only [hneg, Bool.false_eq_true, ↓reduceIte]
  have hv : ((cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d) : ℕ) : ℤ) = min (u : ℤ) (3 * (d : ℤ)) := by
    by_cases h : u ≤ 3 * d
    · rw [Nat.ble_eq_true_of_le (show u ≤ Nat.mul 3 d from h), Bool.cond_true, min_eq_left (by omega)]
    · have hb : Nat.ble u (Nat.mul 3 d) = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
      rw [hb, Bool.cond_false, min_eq_right (by omega)]; simp only [Nat.mul_eq]; push_cast; rfl
  have hvle : cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d) ≤ 3 * d := by
    by_cases h : u ≤ 3 * d
    · rw [Nat.ble_eq_true_of_le (show u ≤ Nat.mul 3 d from h)]; exact h
    · have hb : Nat.ble u (Nat.mul 3 d) = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
      rw [hb]; exact le_rfl
  generalize cond (Nat.ble u (Nat.mul 3 d)) u (Nat.mul 3 d) = v at hv hvle ⊢
  rw [← hv]
  have hz : K1_13_2.denominator ((v : ℤ) - 3 * (d : ℤ) - 6) = 0 := by
    unfold K1_13_2.denominator; rw [if_pos (by omega)]
  simp only [Nat.add_eq, Nat.cast_add, denN_eq, denShift_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hz]
  have e1 : (v : ℤ) - ((d : ℤ) + 1) = (v : ℤ) - d - 1 := by ring
  have e2 : (v : ℤ) - ((d : ℤ) + 2) = (v : ℤ) - d - 2 := by ring
  have e3 : (v : ℤ) - ((d : ℤ) + 3) = (v : ℤ) - d - 3 := by ring
  have e4 : (v : ℤ) - (2 * (d : ℤ) + 3) = (v : ℤ) - 2 * d - 3 := by ring
  have e5 : (v : ℤ) - (2 * (d : ℤ) + 4) = (v : ℤ) - 2 * d - 4 := by ring
  have e6 : (v : ℤ) - (2 * (d : ℤ) + 5) = (v : ℤ) - 2 * d - 5 := by ring
  rw [e1, e2, e3, e4, e5, e6]
  ring

private def denPrefN (n : ℕ) : ℕ :=
  let q := Nat.div n 6
  let r := Nat.mod n 6
  let q1 := Nat.sub q 1
  let q2 := Nat.sub q 2
  let r1 := Nat.sub r 1
  let qq1 := Nat.mul q q1
  let qq2 := Nat.mul qq1 q2
  let rr1 := Nat.mul r r1
  Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul 984 q) (Nat.mul 3084 qq1)) (Nat.mul 1728 qq2))
    (Nat.mul 216 (Nat.mul qq2 (Nat.sub q 3))))
    (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul 24 r) (Nat.mul (Nat.mul 4 rr1) (Nat.add r 1)))
      (Nat.mul (Nat.mul 12 q) (Nat.add (Nat.mul 44 r) (Nat.mul 7 rr1))))
      (Nat.mul (Nat.mul 4 q) (Nat.mul rr1 (Nat.sub r 2))))
      (Nat.add
        (Nat.mul (Nat.mul 12 qq1) (Nat.add (Nat.mul 57 r) (Nat.mul 3 rr1)))
        (Nat.mul (Nat.mul 144 r) qq2)))

private theorem denPrefN_eq (n : ℕ) : (denPrefN n : ℤ) = TaperMoments.denPrefix (n : ℤ) := by
  unfold denPrefN TaperMoments.denPrefix
  rw [if_neg (by omega : ¬ (n : ℤ) < 0)]
  have hq : ((Nat.div n 6 : ℕ) : ℤ) = (n : ℤ) / 6 := (Int.natCast_ediv n 6).symm
  have hr : ((Nat.mod n 6 : ℕ) : ℤ) = (n : ℤ) % 6 := (Int.natCast_emod n 6).symm
  rw [← hq, ← hr]
  generalize Nat.div n 6 = q
  generalize Nat.mod n 6 = r
  have hqq1 : ((q * (q - 1) : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
    cases q with
    | zero => norm_num
    | succ q => rw [Nat.add_sub_cancel]; push_cast; ring
  have hqq2 : ((q * (q - 1) * (q - 2) : ℕ) : ℤ) =
      (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) := by
    rcases q with _ | _ | q
    · norm_num
    · norm_num
    · rw [show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega]; push_cast; ring
  have hqq3 : ((q * (q - 1) * (q - 2) * (q - 3) : ℕ) : ℤ) =
      (q : ℤ) * ((q : ℤ) - 1) * ((q : ℤ) - 2) * ((q : ℤ) - 3) := by
    rcases q with _ | _ | _ | q
    · norm_num
    · norm_num
    · norm_num
    · rw [show q + 3 - 1 = q + 2 by omega, show q + 3 - 2 = q + 1 by omega, show q + 3 - 3 = q by omega]
      push_cast; ring
  have hrr1 : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
    cases r with
    | zero => norm_num
    | succ r => rw [Nat.add_sub_cancel]; push_cast; ring
  have hrr2 : ((r * (r - 1) * (r - 2) : ℕ) : ℤ) =
      (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
    rcases r with _ | _ | r
    · norm_num
    · norm_num
    · rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]; push_cast; ring
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hqq3
  rw [Nat.cast_mul, Nat.cast_mul] at hqq2 hrr2
  rw [Nat.cast_mul] at hqq1 hrr1
  rw [hqq3, hqq2, hqq1, hrr2, hrr1]
  ring

private def denPrefShift (u k : ℕ) : ℕ :=
  cond (Nat.blt u k) 0 (denPrefN (Nat.sub u k))

private theorem denPrefShift_eq (u k : ℕ) :
    (denPrefShift u k : ℤ) = TaperMoments.denPrefix ((u : ℤ) - (k : ℤ)) := by
  unfold denPrefShift
  by_cases h : u < k
  · rw [Nat.blt_eq.mpr h, Bool.cond_true]
    unfold TaperMoments.denPrefix; rw [if_pos (by omega)]; rfl
  · have hb : Nat.blt u k = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.blt_eq.mp hl))
    rw [hb, Bool.cond_false, denPrefN_eq]
    congr 1; simp only [Nat.sub_eq]; omega

private def cumPrefSP (d n : ℕ) : ℕ × ℕ :=
  let lim := Nat.add (Nat.mul 3 d) 1
  let u := cond (Nat.ble n lim) n lim
  let d2 := Nat.mul 2 d
  let bp := Nat.add (Nat.add (Nat.add (denPrefN u) (denPrefShift u (Nat.add d2 3)))
      (denPrefShift u (Nat.add d2 4))) (denPrefShift u (Nat.add d2 5))
  let bn := Nat.add (Nat.add (denPrefShift u (Nat.add d 1)) (denPrefShift u (Nat.add d 2)))
      (denPrefShift u (Nat.add d 3))
  let rem := Nat.sub n u
  cond (Nat.beq rem 0) (bp, bn)
    (let c := cumSP d (Nat.mul 3 d)
     let k := Nat.mul 24 rem
     (Nat.add bp (Nat.mul k c.1), Nat.add bn (Nat.mul k c.2)))

private theorem cumPrefSP_eq (d n : ℕ) :
    ((cumPrefSP d n).1 : ℤ) - ((cumPrefSP d n).2 : ℤ) = TaperMoments.cumPrefix d n := by
  unfold cumPrefSP TaperMoments.cumPrefix TaperMoments.basePrefix
  have hu : cond (Nat.ble n (Nat.add (Nat.mul 3 d) 1)) n (Nat.add (Nat.mul 3 d) 1) = min n (3 * d + 1) := by
    by_cases h : n ≤ 3 * d + 1
    · rw [Nat.ble_eq_true_of_le (show n ≤ Nat.add (Nat.mul 3 d) 1 from h), Bool.cond_true, Nat.min_eq_left h]
    · have hb : Nat.ble n (Nat.add (Nat.mul 3 d) 1) = false :=
        Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
      rw [hb, Bool.cond_false, Nat.min_eq_right (by omega)]; rfl
  have hule : min n (3 * d + 1) ≤ 3 * d + 1 := Nat.min_le_right _ _
  dsimp only
  rw [hu]
  generalize min n (3 * d + 1) = u at hule
  have hz : TaperMoments.denPrefix ((u : ℤ) - (3 * (d : ℤ) + 6)) = 0 := by
    unfold TaperMoments.denPrefix; rw [if_pos (by omega)]
  have hc := cumSP_eq d (Nat.mul 3 d)
  simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at hc
  cases er : Nat.beq (Nat.sub n u) 0 with
  | true =>
    have hr0 : n - u = 0 := Nat.eq_of_beq_eq_true er
    simp only [Bool.cond_true, hr0, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      Nat.add_eq, Nat.mul_eq, Nat.cast_add, denPrefN_eq, denPrefShift_eq, Nat.cast_mul, Nat.cast_ofNat, hz]
    push_cast; ring
  | false =>
    simp only [Bool.cond_false, Nat.add_eq, Nat.mul_eq, Nat.sub_eq,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, denPrefN_eq, denPrefShift_eq, hz]
    rw [← hc]; push_cast; ring

private def gradeCapN (q : ℕ) : ℕ :=
  let c := cond (Nat.blt q 3514) 1679 (Nat.div (Nat.sub 131312 (Nat.mul 26 q)) 25)
  cond (Nat.ble q c) q c

private theorem gradeCapN_eq (q : ℕ) : gradeCapN q = gradeCap q := by
  unfold gradeCapN gradeCap ExpandedTaper6970.cap
  have hc : cond (Nat.blt q 3514) 1679 (Nat.div (Nat.sub 131312 (Nat.mul 26 q)) 25) =
      if q < 3514 then 1679 else (131312 - 26 * q) / 25 := by
    by_cases h : q < 3514
    · rw [Nat.blt_eq.mpr h, Bool.cond_true, if_pos h]
    · have hb : Nat.blt q 3514 = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.blt_eq.mp hl))
      rw [hb, Bool.cond_false, if_neg h]; rfl
  dsimp only; rw [hc]
  generalize (if q < 3514 then 1679 else (131312 - 26 * q) / 25) = c
  by_cases h : q ≤ c
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, Nat.min_eq_left h]
  · have hb : Nat.ble q c = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
    rw [hb, Bool.cond_false, Nat.min_eq_right (by omega)]

private abbrev SP6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def addRowSP (q : ℕ) (acc : SP6) : SP6 :=
  let d := gradeCapN q
  let c1 := cumSP d 1679
  let p1 := cumPrefSP d 1679
  cond (Nat.ble 501 d)
    (let d' := Nat.sub d 501
     let c2 := cumSP d' 176
     let p2 := cumPrefSP d' 176
     let cp := Nat.add c1.1 c2.2
     let cn := Nat.add c1.2 c2.1
     (Nat.add acc.1 cp, Nat.add acc.2.1 cn,
      Nat.add acc.2.2.1 (Nat.mul q cp), Nat.add acc.2.2.2.1 (Nat.mul q cn),
      Nat.add acc.2.2.2.2.1 (Nat.add (Nat.add (Nat.mul 40296 cp) p1.2) p2.1),
      Nat.add acc.2.2.2.2.2 (Nat.add (Nat.add (Nat.mul 40296 cn) p1.1) p2.2)))
    (let cp := c1.1
     let cn := c1.2
     (Nat.add acc.1 cp, Nat.add acc.2.1 cn,
      Nat.add acc.2.2.1 (Nat.mul q cp), Nat.add acc.2.2.2.1 (Nat.mul q cn),
      Nat.add acc.2.2.2.2.1 (Nat.add (Nat.mul 40296 cp) p1.2),
      Nat.add acc.2.2.2.2.2 (Nat.add (Nat.mul 40296 cn) p1.1)))

private def spEval (t : SP6) : TripleMoment :=
  ((t.1 : ℤ) - (t.2.1 : ℤ), (t.2.2.1 : ℤ) - (t.2.2.2.1 : ℤ), (t.2.2.2.2.1 : ℤ) - (t.2.2.2.2.2 : ℤ))

private theorem addRowSP_eq (q : ℕ) (acc : SP6) :
    spEval (addRowSP q acc) = addMoment (spEval acc) (computeRow q) := by
  unfold addRowSP spEval addMoment computeRow K1_13_2.cappedCount signedPrefix
  rw [gradeCapN_eq q]
  generalize gradeCap q = d
  have h500 : ¬ (500 : ℤ) < 0 := by decide
  have hd0 : ¬ (d : ℤ) < 0 := by omega
  simp only [h500, hd0, ↓reduceIte, Int.toNat_natCast]
  have hc1 := cumSP_eq d 1679
  have hp1 := cumPrefSP_eq d 1679
  simp only [Nat.cast_ofNat] at hc1 hp1
  by_cases h : 501 ≤ d
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true]
    have hd' : ¬ ((d : ℤ) - 501 < 0) := by omega
    have hto : ((d : ℤ) - 501).toNat = d - 501 := by omega
    rw [if_neg hd', hto]
    have hc2 := cumSP_eq (d - 501) 176
    have hp2 := cumPrefSP_eq (d - 501) 176
    have hsub1 : ((d - 501 : ℕ) : ℤ) = (d : ℤ) - 500 - 1 := by omega
    have h176 : ((176 : ℕ) : ℤ) = (1679 : ℤ) - 3 * (500 + 1) := by decide
    rw [hsub1, h176] at hc2
    simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← hc1, ← hc2]; ring
    · rw [← hc1, ← hc2]; ring
    · rw [← hc1, ← hc2, ← hp1, ← hp2]; ring
  · have hb : Nat.ble 501 d = false := Bool.eq_false_iff.mpr (fun hl => h (Nat.le_of_ble_eq_true hl))
    rw [hb, Bool.cond_false]
    have hd' : (d : ℤ) - 501 < 0 := by omega
    rw [if_pos hd']
    have hcu : K1_13_2.cumulative ((d : ℤ) - 500 - 1) (1679 - 3 * (500 + 1)) = 0 := by
      unfold K1_13_2.cumulative
      have : (((d : ℤ) - 500 - 1) < 0 || ((1679 : ℤ) - 3 * (500 + 1)) < 0) = true := by
        simp [show (d : ℤ) - 500 - 1 < 0 by omega]
      rw [this]; rfl
    rw [hcu]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← hc1]; ring
    · rw [← hc1]; ring
    · rw [← hc1, ← hp1]; ring

private def computeSP (lo : ℕ) : ℕ → SP6 → SP6
  | 0, acc => acc
  | n + 1, acc => computeSP (Nat.add lo 1) n (addRowSP lo acc)

private theorem computeSP_eq : ∀ (n lo : ℕ) (acc : SP6),
    spEval (computeSP lo n acc) = addMoment (spEval acc) (compute lo n) := by
  intro n
  induction n with
  | zero =>
    intro lo acc
    simp [computeSP, compute, addMoment]
  | succ n ih =>
    intro lo acc
    unfold computeSP
    rw [ih, addRowSP_eq]
    have h1 : compute lo (1 + n) = addMoment (compute lo 1) (compute (lo + 1) n) := compute_add lo 1 n
    rw [show n + 1 = 1 + n by omega, h1]
    simp only [compute, addMoment, Nat.add_zero, zero_add]
    rcases spEval acc with ⟨a0, a1, a2⟩
    rcases computeRow lo with ⟨b0, b1, b2⟩
    rcases compute (lo + 1) n with ⟨c0, c1, c2⟩
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private def checkMoments : Bool :=
  let t1 := computeSP 0 1006 (0, 0, 0, 0, 0, 0)
  let t2 := computeSP 1006 1006 t1
  let t3 := computeSP 2012 1006 t2
  let t4 := computeSP 3018 1007 t3
  Nat.beq t4.1 (Nat.add t4.2.1 427286700047) &&
  Nat.beq t4.2.2.1 (Nat.add t4.2.2.2.1 1015009542543574) &&
  Nat.beq t4.2.2.2.2.1 (Nat.add t4.2.2.2.2.2 12678308899820400)

private theorem checkMoments_true : checkMoments = true := by decide +kernel

theorem exact_moments :
    (sourceCount,sourceDegree,sourceIndex24) = (427286700047,1015009542543574,12678308899820400) := by
  have hchk := checkMoments_true
  unfold checkMoments at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.add_eq] at hchk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hchk
  have hev : spEval (computeSP 3018 1007 (computeSP 2012 1006 (computeSP 1006 1006 (computeSP 0 1006 (0, 0, 0, 0, 0, 0))))) =
      compute 0 4025 := by
    rw [computeSP_eq, computeSP_eq, computeSP_eq, computeSP_eq]
    have hsp0 : spEval (0, 0, 0, 0, 0, 0) = (0, 0, 0) := rfl
    rw [hsp0]
    have hadd0 : ∀ x : TripleMoment, addMoment (0, 0, 0) x = x := fun ⟨_, _, _⟩ => by
      simp [addMoment]
    rw [hadd0]
    have c1 : addMoment (compute 0 1006) (compute 1006 1006) = compute 0 2012 := (compute_add 0 1006 1006).symm
    have c2 : addMoment (compute 0 2012) (compute 2012 1006) = compute 0 3018 := (compute_add 0 2012 1006).symm
    have c3 : addMoment (compute 0 3018) (compute 3018 1007) = compute 0 4025 := (compute_add 0 3018 1007).symm
    rw [c1, c2, c3]
  have hm : compute 0 4025 = (427286700047, 1015009542543574, 12678308899820400) := by
    rw [← hev]
    unfold spEval
    generalize computeSP 3018 1007 (computeSP 2012 1006 (computeSP 1006 1006 (computeSP 0 1006 (0, 0, 0, 0, 0, 0)))) = t4 at h1 h2 h3 ⊢
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have h := (compute_eq 0 4025).symm.trans hm
  simpa [sourceCount, sourceDegree, sourceIndex24] using h

end ExpandedColumns6970

end ZMerged_Z6970ExpandedMomentData

section ZMerged_Z6970ExpandedColumnsExact
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace ExpandedColumns6970
open K1_13 (Geom)

private theorem evaluateExact (A D C : ℕ) (x y z : ℤ)
    (hm : (x,y,z) = (427286700047,1015009542543574,12678308899820400))
    (h : 24*(C : ℤ) = 24*(3000*(A : ℤ))*x - (24*(D : ℤ))*y + z) :
    C = 3000*A*427286700047 + 528262870825850 - D*1015009542543574 := by
  obtain ⟨hx,hyz⟩ := Prod.mk.inj hm
  obtain ⟨hy,hz⟩ := Prod.mk.inj hyz
  rw [hx,hy,hz] at h
  omega

theorem exact_finrank (A D : ℕ) (hA : 0<A) (hD : 3<D) (hBudget : D*4024 ≤ 3000*A) :
    Module.finrank Geom (Source A D) =
      3000*A*427286700047 + 528262870825850 - D*1015009542543574 := by
  rw [finrank_source A D hD]
  exact evaluateExact A D (columns A D hD).card sourceCount sourceDegree sourceIndex24
    exact_moments (scaled_columns A D hA hD hBudget)

end ExpandedColumns6970

end ZMerged_Z6970ExpandedColumnsExact

section ZMerged_Z6970ExpandedFamily
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

namespace ExpandedWidePrimary6970

noncomputable section

open K1_13 (Geom Row Shape shape InBox Contact embed)
open K1_13_2 (Local toRow)
open P3 (I K node)
open ExpandedPrimary6970 (nodeMap wordMap row_bounds primaryBox TrueWeightLE JetsBounded contact_of_word_kernel)
open ExpandedColumns6970
open ExpandedTaper6970 (BlockIndex debit)
open scoped BigOperators
open ExpandedPrimary6970 (local_range_finite)
open P0_9_2 (map_independent_family)

open PolynomialDifferential ReedSolomon.HiddenDerivative

noncomputable def sourceRank (A D : ℕ) : ℕ := (3000*A*427286700047 + 528262870825850 - D*1015009542543574) - 262144 * rankCharge

noncomputable def layerNeed (A D : ℕ) : ℕ := sourceRank A D / (A-D+3) + 1

private theorem primary_kernel_from_rank (n base cut ker upper : ℕ)
    (hs : cut+ker=base) (hc : cut ≤ upper) (hn : n ≤ base-upper) : n ≤ ker := by omega

theorem primary_family (A D : ℕ) (hA : 0<A) (hD : 3<D) (hBudget : D*4024 ≤ 3000*A)
    (w : I → K) {n : ℕ} (hn : n ≤ sourceRank A D) :
    ∃ e : Fin n → Row 4, LinearIndependent Geom e ∧
      ∀ i, InBox (shape (e i)) primaryBox ∧ TrueWeightLE D (e i) (3000*A-1) ∧
        JetsBounded (e i) ∧ Contact w (e i) := by
  letI : Fact (3<D) := ⟨hD⟩
  let lift : LinearMap.ker (wordMap A D w) →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp ((Source A D).subtype.comp (LinearMap.ker (wordMap A D w)).subtype)
  have hinj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact toRow.injective hab
  have hdim := (wordMap A D w).finrank_range_add_finrank_ker
  have hcols := ExpandedColumns6970.exact_finrank A D hA hD hBudget
  have hr := word_rank A D hD w
  have hker : n ≤ Module.finrank Geom (LinearMap.ker (wordMap A D w)) := by
    apply primary_kernel_from_rank n (Module.finrank Geom (Source A D))
      (Module.finrank Geom (LinearMap.range (wordMap A D w))) _ (262144 * rankCharge) hdim hr
    rw [hcols]
    exact hn
  let admissible (P : Row 4) :=
    InBox (shape P) primaryBox ∧ TrueWeightLE D P (3000*A-1) ∧ JetsBounded P ∧ Contact w P
  refine map_independent_family (V := LinearMap.ker (wordMap A D w)) (W := Row 4)
    (n := n) lift hinj admissible ?_ hker
  intro Q
  obtain ⟨hbox,hweight,hJets⟩ := row_bounds Q.1
  exact ⟨hbox,hweight,hJets,contact_of_word_kernel w Q.1 (LinearMap.mem_ker.mp Q.2)⟩




end
end ExpandedWidePrimary6970

end ZMerged_Z6970ExpandedFamily

section ZMerged_Z6970H2307SlopeShape
set_option Elab.async false

-- merged module Z6970ExpandedOrderH2307
section Merged_Z6970ExpandedOrderH2307

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

namespace ExpandedOrderH2307
noncomputable section
open K1_13 (Geom Row shape InBox Contact)
open P3 (I K)
abbrev physicalDegree : ℕ := 133378
abbrev agreement : ℕ := 179730
abbrev TrueWeightLE {n : ℕ} (P : Row n) (T : ℕ) :=
  ExpandedPrimary6970.TrueWeightLE physicalDegree P T
abbrev primaryBox := ExpandedPrimary6970.primaryBox
abbrev primaryCutoff : ℕ := 3000 * agreement - 1
abbrev sourceRank : ℕ := ExpandedWidePrimary6970.sourceRank agreement physicalDegree
abbrev layerWidth : ℕ := agreement - physicalDegree + 3
abbrev layerNeed := sourceRank / layerWidth + 1
structure Messages (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : Prop where
  distinct : Set.InjOn s (Γ : Set K)
  degree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, agreement ≤ T.card ∧
    ∀ i ∈ T, (s γ).eval (P3.node i) = w i
def PrimaryRank (w : I → K) : Prop :=
  ∃ e : Fin sourceRank → Row 4, LinearIndependent Geom e ∧
    ∀ i, InBox (shape (e i)) primaryBox ∧ TrueWeightLE (e i) primaryCutoff ∧
      ExpandedPrimary6970.JetsBounded (e i) ∧ Contact w (e i)
theorem primary_rank (w : I → K) : PrimaryRank w :=
  ExpandedWidePrimary6970.primary_family agreement physicalDegree (by decide) (by decide) (by decide) w le_rfl
end
end ExpandedOrderH2307
section
namespace ExpandedOrderH2307Proof
noncomputable section
open P3 (I K)
open ExpandedOrderH2307 (TrueWeightLE primaryBox primaryCutoff layerWidth)
open K1_13 (Row InBox shape Contact)
def requiredOrder (T : ℕ) : ℕ :=
  (primaryCutoff - T) / layerWidth + 1
def BankRow (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox ∧ TrueWeightLE P T ∧
    ExpandedPrimary6970.JetsBounded P ∧ Contact w P
end
end ExpandedOrderH2307Proof
end
section
namespace ExpandedOrderH2307Proof
noncomputable section
open Polynomial
open P3 (I K node)
open ExpandedOrderH2307 (agreement)
open ExpandedOrderH2307 (Messages TrueWeightLE physicalDegree primaryBox PrimaryRank primaryCutoff layerWidth layerNeed sourceRank)

open K1_13 (Geom embed extend Row shape InBox OrderAt indexDegree)
open K1_13_3 (symbolAt symbolIndex cofactor_rank)
open scoped BigOperators
open P0_9_3 (exists_fresh specialization_bounds sum_by_layer)














def c3 : Prop :=
  ∀ (w : I → K) (x : Geom), PrimaryRank w →
    (∀ i : I, x ≠ embed (node i)) →
    ∃ r : ℕ → ℕ, sourceRank ≤ ∑ T ∈ Finset.range (primaryCutoff + 1), r T ∧
      ∀ T ≤ primaryCutoff, ∃ e : Fin (r T) → Row 4,
        (∀ i, BankRow w T (e i)) ∧
        LinearIndependent Geom (fun i => symbolAt x (e i))




































































































end
end ExpandedOrderH2307Proof
end
section
set_option maxRecDepth 12000
namespace ExpandedOrderH2307Proof_1
noncomputable section
open Polynomial FrobeniusLocator ProximityPrize.Benchmark
open P3 (I K node)
open ExpandedOrderH2307 (agreement)
open ExpandedOrderH2307 (TrueWeightLE physicalDegree primaryCutoff layerWidth)
open ExpandedOrderH2307Proof (BankRow requiredOrder)
open K1_13 (Geom embed Row jet Contact)
open K1_13_3_1 (line)
open scoped BigOperators
open K1_13_3_1 (eval_line line_contacts_zero)
open K1_13_3_1 (order_of_locator_lines)
private def Bounded (Q : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (Q.coeff j).natDegree ≤ b + layerWidth * j
private theorem bounded_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded F a) (hG : Bounded G b) : Bounded (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega
private theorem bounded_C (f : (Polynomial Geom)) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]
private theorem bounded_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded (f i) (b i)) :
    Bounded (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded_C (1 : (Polynomial Geom)) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
private theorem bounded_pow {f : Polynomial (Polynomial Geom)} {b : ℕ} (hf : Bounded f b) (n : ℕ) :
    Bounded (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded_C (1 : (Polynomial Geom)) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded_mul ih hf
private theorem line_degree (P : Row 4) (S U : (Polynomial Geom)) (T : ℕ)
    (hP : TrueWeightLE P T) (hS : S.natDegree ≤ physicalDegree)
    (hU : U.natDegree ≤ agreement + 3) (j : ℕ) :
    ((line P S U).coeff j).natDegree ≤ T + layerWidth * j := by
  let b (i : Fin 4) : ℕ := physicalDegree - i.val
  let F (i : Fin 4) : Polynomial (Polynomial Geom) :=
    Polynomial.C (jet S i) + Polynomial.C (jet U i) * Polynomial.X
  have hF (i : Fin 4) : Bounded (F i) (b i) := by
    intro k
    have hs : (jet S i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le S i.val).trans (Nat.sub_le_sub_right hS _)
    have hu : (jet U i).natDegree ≤ b i + layerWidth := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi : i.val ≤ physicalDegree := (Nat.le_of_lt_succ i.isLt).trans (by decide)
      have hwidth : agreement + 3 = layerWidth + physicalDegree := by decide
      change agreement + 3 - i.val ≤ (physicalDegree - i.val) + layerWidth
      rw [hwidth, Nat.add_sub_assoc hi, Nat.add_comm layerWidth]
    change ((Polynomial.C (jet S i) + Polynomial.C (jet U i) *
      Polynomial.X).coeff k).natDegree ≤ b i + layerWidth * k
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using hs
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hterm := bounded_mul (bounded_C (P.coeff m) le_rfl)
    (bounded_prod m.support (fun i => F i ^ m i) (fun i => b i * m i)
      (fun i _ => bounded_pow (hF i) (m i))) j
  exact hterm.trans (Nat.add_le_add_right (hP m hm) _)
private theorem line_coeff_zero (w : I → K) (T : ℕ) (P : Row 4) (S : (Polynomial Geom))
    (hw : TrueWeightLE P T) (hc : Contact w P) (hS : S.natDegree ≤ physicalDegree)
    (A : Finset I) (hA : A.card = agreement)
    (hhit : ∀ i ∈ A, S.eval (embed (node i)) = embed (w i))
    (V : (Polynomial Geom)) (hV : V.natDegree ≤ 3) (j : ℕ)
    (hj : T + layerWidth * j ≤ primaryCutoff) :
    (line P S (locator (fun i => embed (node i)) A * V)).coeff j = 0 := by
  classical
  let x (i : I) : Geom := embed (node i)
  let L := locator x A
  let U := L * V
  have hU : U.natDegree ≤ agreement + 3 := by
    exact natDegree_mul_le.trans (by rw [locator_natDegree, hA]; exact Nat.add_le_add_left hV _)
  let Q := line P S U
  have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
      (Polynomial.X - C (x i)) ^ 3000 ∣ Q.eval (C c) := by
    rw [show Q = line P S U from rfl, eval_line]
    apply hc
    have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
    have hU0 : U.eval (x i) = 0 := by simp [U, hL]
    simpa [x, eval_smul, hU0] using hhit i hi
  have hx : Function.Injective x :=
    (RingHom.injective embed).comp IRSProfile.domain.injective
  have hb := (line_degree P S U T hw hS hU j).trans hj
  have hdegree : (Q.coeff j).natDegree < 3000 * A.card := by
    rw [hA]
    exact hb.trans_lt (Nat.sub_lt (Nat.mul_pos (by decide) (by decide)) (by decide))
  exact line_contacts_zero Q A x hx 3000 hcontact j hdegree
theorem order_of_contact (w : I → K) (P : Row 4) {T : ℕ} (hT : T ≤ primaryCutoff)
    (hw : TrueWeightLE P T) (hc : Contact w P) {S : (Polynomial Geom)} (hS : S.natDegree ≤ physicalDegree)
    {H : Finset I} (hH : agreement ≤ H.card)
    (hits : ∀ i ∈ H, S.eval (embed (node i)) = embed (w i)) :
    K1_13.OrderAt P S (requiredOrder T) := by
  obtain ⟨A, hAH, hA⟩ := Finset.exists_subset_card_eq hH
  let x (i : I) := embed (node i)
  apply order_of_locator_lines P S (locator x A) (locator_monic x A).ne_zero
  intro V hV j hj
  apply line_coeff_zero w T P S hw hc hS A hA (fun i hi => hits i (hAH hi)) V hV j
  have hj' : j ≤ (primaryCutoff - T) / layerWidth := Nat.lt_succ_iff.mp hj
  have hq := Nat.div_mul_le_self (primaryCutoff - T) layerWidth
  rw [Nat.mul_comm _ layerWidth] at hq
  calc
    T + layerWidth * j ≤ T + layerWidth * ((primaryCutoff - T) / layerWidth) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left layerWidth hj') T
    _ ≤ T + (primaryCutoff - T) := Nat.add_le_add_left hq T
    _ = primaryCutoff := Nat.add_sub_of_le hT




end
end ExpandedOrderH2307Proof_1
end
section
namespace ExpandedOrderH2307Proof_2
noncomputable section
open Polynomial
open ExpandedOrderH2307 (TrueWeightLE physicalDegree primaryBox primaryCutoff)
open K1_13 (Geom embed extend Row Shape shape InBox indexDegree)
open P0_9_3_2 (translateTop topHasse topHasse_coeff source_support sum_add_top total_add_top apply_add_top erase_top_add topHasse_order topHasse_zero exact_hasse_not_dvd)























































































end
end ExpandedOrderH2307Proof_2
end
section
namespace ExpandedOrderH2307Proof_3
noncomputable section
open Polynomial
open P3 (I K node)
open ExpandedOrderH2307 (TrueWeightLE physicalDegree primaryCutoff)
open ExpandedOrderH2307Proof (BankRow)
open K1_13 (Geom embed Row InBox shape indexDegree Contact atJet)
open K1_13_3 (Symbol symbolAt)
open P0_9_3 (jetEval jetEval_apply dvd_smul_poly coefficientArray symbolLinear linearFactor linearFactor_ne linearFactor_degree divide_specialization support_linear_mul)
open scoped BigOperators
set_option maxRecDepth 1024
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
private abbrev Exponent := Fin 4 →₀ ℕ
private def jetWeight (m : Exponent) : ℕ :=
  m.sum (fun i a => (physicalDegree - i.val) * a)
private theorem bankRow_iff {w : I → K} {T : ℕ} {P : Row 4} :
    BankRow w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4024 ∧
        m.sum (fun i a => i.val * a) ≤ 1679 ∧ m 3 ≤ 500 ∧
        (P.coeff m).natDegree + jetWeight m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents) ∧ Contact w P := by
  simp only [BankRow, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, TrueWeightLE, ExpandedPrimary6970.JetsBounded]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hs, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm, hs m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2.1, fun m hm => (h m hm).2.2.2.2, hc⟩
private def bank (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | BankRow w T P}
  zero_mem' := by
    apply bankRow_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow_iff.mp hQ
    apply bankRow_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4024 ∧ m.sum (fun i a => i.val * a) ≤ 1679 ∧
            m 3 ≤ 500 ∧ jetWeight m ≤ T ∧ m ∈ ExpandedColumns6970.jetExponents := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
        · obtain ⟨hb, hj, ht, hw, hjets⟩ := hQ m h
          exact ⟨hb, hj, ht, by omega, hjets⟩
      obtain ⟨hb, hj, ht, hw, hjets⟩ := bounds
      refine ⟨hb, hj, ht, ?_, hjets⟩
      have hsum : ((P + Q).coeff m).natDegree ≤
          max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _
        exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight m := by
        by_cases h : m ∈ R.support
        · have := hR h
          omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz
            exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]
          exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2.1)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2.1)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval_apply, map_add, jetEval_apply, jetEval_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow_iff.mp hP
    apply bankRow_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw, hjets⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_, hjets⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval S (c • P) = c • jetEval S P := (jetEval S).map_smul c P
      rw [jetEval_apply, jetEval_apply] at h
      rw [h]
      exact dvd_smul_poly _ _ c (hp i S hS)
private def wideCoefficientArray (T : ℕ) :
    Row 4 →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
  LinearMap.pi fun u =>
    (Polynomial.lcoeff Geom u.2.val).comp
      ((MvPolynomial.lcoeff (Polynomial Geom) (Finsupp.equivFunOnFinite.symm (fun i => (u.1 i).val))
        : Row 4 →ₗ[(Polynomial Geom)] (Polynomial Geom)).restrictScalars Geom)
private instance finiteBank (w : I → K) (T : ℕ) : Module.Finite Geom (bank w T) := by
  classical
  let f : bank w T →ₗ[Geom] (((Fin 4 → Fin 4025) × Fin (T + 1)) → Geom) :=
    (wideCoefficientArray T).comp (bank w T).subtype
  have hzero (Q : bank w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change BankRow w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4025 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz
private def bankEval (w : I → K) (x : Geom) (T : ℕ) : bank w T →ₗ[Geom] Symbol :=
  (symbolLinear x).comp (bank w T).subtype
private theorem mul_cutoff_iff (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) (P : Row 4) :
    BankRow w (T + 1) (MvPolynomial.C (linearFactor x) * P) ↔ BankRow w T P := by
  rw [bankRow_iff, bankRow_iff, support_linear_mul]
  apply and_congr
  · refine forall_congr' fun m => forall_congr' fun hm => ?_
    rw [MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x)
      (MvPolynomial.mem_support_iff.mp hm), linearFactor_degree]
    constructor <;> rintro ⟨hb, hj, ht, hw, hJets⟩ <;>
      exact ⟨hb, hj, ht, by omega, hJets⟩
  · simp only [Contact, atJet, map_mul, MvPolynomial.eval_C]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro S
    apply forall_congr'
    intro hS
    generalize (3000 : ℕ) = m
    have hc : IsCoprime (linearFactor (embed (node i))) (linearFactor x) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx i).symm).isUnit
    have hd : IsCoprime (linearFactor (embed (node i)) ^ m) (linearFactor x) := hc.pow_left
    exact hd.dvd_mul_left_iff
private theorem zero_cutoff_kernel (w : I → K) (x : Geom) :
    LinearMap.ker (bankEval w x 0) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  change symbolAt x P.val = 0 at hP
  obtain ⟨Q, hQ⟩ := divide_specialization P.val x hP
  have hp : TrueWeightLE P.val 0 := P.property.2.1
  apply Subtype.ext
  change P.val = 0
  rw [← hQ]
  suffices Q = 0 by simp [this]
  apply MvPolynomial.ext
  intro m
  change _ = 0
  by_contra hnz
  have hm : m ∈ P.val.support := by
    rw [← hQ, support_linear_mul]
    exact MvPolynomial.mem_support_iff.mpr hnz
  have h := hp m hm
  rw [← hQ, MvPolynomial.coeff_C_mul, natDegree_mul (linearFactor_ne x) hnz,
    linearFactor_degree] at h
  omega
private theorem kernel_finrank (w : I → K) (x : Geom) (hx : ∀ i : I, x ≠ embed (node i))
    (T : ℕ) : Module.finrank Geom (LinearMap.ker (bankEval w x (T + 1))) =
      Module.finrank Geom (bank w T) := by
  let L : bank w T →ₗ[Geom] (LinearMap.ker (bankEval w x (T + 1))) :=
    LinearMap.codRestrict _ (LinearMap.codRestrict (bank w (T + 1))
      ((LinearMap.mulLeft Geom (MvPolynomial.C (linearFactor x))).comp (bank w T).subtype)
      (fun P => (mul_cutoff_iff w x hx T P.val).mpr P.property)) (fun P => by
        rw [LinearMap.mem_ker]
        simp only [bankEval, LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.codRestrict_apply, LinearMap.mulLeft_apply]
        change symbolAt x (MvPolynomial.C (linearFactor x) * P.val) = 0
        have h0 : symbolAt x (MvPolynomial.C (linearFactor x)) = 0 := by
          simp only [symbolAt, linearFactor, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, map_zero]
        rw [RingHom.map_mul, h0, zero_mul])
  have hL : Function.Bijective L := by
    have hnz : (MvPolynomial.C (linearFactor x) : Row 4) ≠ 0 := by
      simpa only [ne_eq, MvPolynomial.C_eq_zero] using linearFactor_ne x
    constructor
    · intro P Q h
      apply Subtype.ext
      have heq := congrArg (fun V : LinearMap.ker (bankEval w x (T + 1)) => V.val.val) h
      change MvPolynomial.C (linearFactor x) * P.val = MvPolynomial.C (linearFactor x) * Q.val at heq
      exact mul_left_cancel₀ hnz heq
    · intro P
      have h : symbolAt x P.val.val = 0 := LinearMap.mem_ker.mp P.property
      obtain ⟨Q, hQ⟩ := divide_specialization P.val.val x h
      have hmem : BankRow w (T + 1) (MvPolynomial.C (linearFactor x) * Q) := by
        rw [hQ]
        exact P.val.property
      refine ⟨⟨Q, (mul_cutoff_iff w x hx T Q).mp hmem⟩, Subtype.ext (Subtype.ext hQ)⟩
  exact (LinearEquiv.ofBijective L hL).finrank_eq.symm
theorem proof : ExpandedOrderH2307Proof.c3 := by
  classical
  intro w x hr hx
  let r (T : ℕ) := Module.finrank Geom (LinearMap.range (bankEval w x T))
  refine ⟨r, ?_, fun T _ => ?_⟩
  · have heq (T : ℕ) : Module.finrank Geom (bank w T) =
        ∑ V ∈ Finset.range (T + 1), r V := by
      induction T with
      | zero =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank w 0) (V₂ := Symbol) (bankEval w x 0)
        rw [zero_cutoff_kernel, finrank_bot, Nat.add_zero] at h
        simpa only [Nat.zero_add, Finset.sum_range_one] using h.symm
      | succ T ih =>
        have h := LinearMap.finrank_range_add_finrank_ker
          (K := Geom) (V := bank w (T + 1)) (V₂ := Symbol) (bankEval w x (T + 1))
        rw [kernel_finrank w x hx, ih, Nat.add_comm] at h
        rw [Finset.sum_range_succ]
        exact h.symm
    obtain ⟨e, he, hmem⟩ := hr
    have hi : LinearIndependent Geom (fun i => (⟨e i, hmem i⟩ : bank w primaryCutoff)) :=
      LinearIndependent.of_comp (bank w primaryCutoff).subtype he
    rw [← heq]
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  · let b := Module.finBasis Geom (LinearMap.range (bankEval w x T))
    choose e he using fun i : Fin (r T) => LinearMap.mem_range.mp (b i).property
    refine ⟨fun i => (e i).val, fun i => (e i).property, ?_⟩
    have h : LinearIndependent Geom (fun i => (b i).val) :=
      b.linearIndependent.map' (LinearMap.range (bankEval w x T)).subtype
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : (fun i => symbolAt x (e i).val) = fun i => (b i).val := funext he
    rwa [heq]
end
end ExpandedOrderH2307Proof_3
end

namespace ExpandedOrderH2307
export ExpandedOrderH2307Proof (BankRow requiredOrder)
export ExpandedOrderH2307Proof_1 (order_of_contact)
theorem symbol_families : ExpandedOrderH2307Proof.c3 := ExpandedOrderH2307Proof_3.proof
theorem certified_hceil
    (hr : (∑ i : ExpandedTaper6970.BlockIndex, ExpandedTaper6970.debit i) ≤ 358677469259814) :
    layerWidth * (21230822871131 - 1) < sourceRank := by
  let R := ExpandedWidePrimary6970.rankCharge
  have hR : R ≤ 358677469259814 := by simpa only [R,ExpandedWidePrimary6970.rankCharge_eq] using hr
  change 46355 * (21230822871131-1) < 95009301295835942878 - 262144*R
  omega

end ExpandedOrderH2307

end Merged_Z6970ExpandedOrderH2307

-- merged module Z6970H2307SlopeShape
section Merged_Z6970H2307SlopeShape

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 0

namespace ExpandedShape6970

theorem cap_antitone {a b : ℕ} (h : a ≤ b) :
    ExpandedTaper6970.cap b ≤ ExpandedTaper6970.cap a := by
  unfold ExpandedTaper6970.cap
  split <;> split <;> omega

theorem jet_count : ExpandedColumns6970.jetColumns.card = 427286700047 := by
  have h := congrArg (fun z : ℤ × ℤ × ℤ => z.1) ExpandedColumns6970.exact_moments
  change ExpandedColumns6970.sourceCount = 427286700047 at h
  have hc := ExpandedColumns6970.jet_card_eq
  change (ExpandedColumns6970.jetColumns.card : ℤ) = ExpandedColumns6970.sourceCount at hc
  exact Int.ofNat.inj (hc.trans h)

end ExpandedShape6970

end Merged_Z6970H2307SlopeShape

end ZMerged_Z6970H2307SlopeShape
