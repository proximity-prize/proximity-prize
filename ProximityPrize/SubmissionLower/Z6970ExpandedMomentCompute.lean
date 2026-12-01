import ProximityPrize.SubmissionLower.Z6970ExpandedCappedArithmetic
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
