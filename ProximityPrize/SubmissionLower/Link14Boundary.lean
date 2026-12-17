import ProximityPrize.SubmissionLower.Link14Flow
import ProximityPrize.SubmissionLower.Link14Singular

/-! A direct ordinary-degree bound on the missed labels. Each singular
surface has one proper equation containing all its missed labels, and
each curve of that equation can choose its own physical row. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset MvPolynomial
open K1_13 (Row Geom extend InBox)
open K1_13_6 (GenericField separant)
open P1 (K)
open Part19 (Messages6979 commonHits)
open Part25 (nativeRow)
open Join03 (Word Messages Jets Surface mark mark_prime)
open Crit01 (boundary ordinary topBoundary lam lam_pos)
open Koala6978.Jet4.Subcase2bCore (shape4)
open scoped Classical BigOperators

variable {w:Word} {s:Messages} {A B:Finset K} {P:Surface} {x f:Jets}
  {b j:ℕ} {F:Row 4}

def mass (P:Surface):ℝ:= (affineDegree P:ℝ)

theorem mass_nonneg (P:Surface):0 ≤ mass P:=by
  unfold mass
  exact_mod_cast affineDegree_nonneg P

/-- Degree summation with arbitrary subsets of labels, so the section
can be changed on each irreducible component. -/
theorem sum_pay (hp:P.IsPrime) (hx:x ∉ P) (hd:x.totalDegree ≤ b)
    (inc: ∀ a ∈ A,P ≤ mark s a) (hit: ∀ a ∈ A,x ∈ mark s a)
    {k:ℝ} (hk:0 ≤ k)
    (next: ∀ Q,(P ⊔ Ideal.span {x}).IsMinimalPrime Q →
      (affineHilbertPolynomial Q).natDegree + 1 = (affineHilbertPolynomial P).natDegree →
      ∀ B ⊆ A,(∀ a ∈ B,Q ≤ mark s a) → (B.card:ℝ) ≤ mass Q * k) :
    (A.card:ℝ) ≤ b * mass P * k:=by
  letI:=hp
  let J:=P ⊔ Ideal.span {x}
  let L (Q:Surface):=A.filter fun a => Q ≤ mark s a
  have cover:A ⊆ J.minimalPrimesFinset.biUnion L:=by
    intro a ha
    letI:=mark_prime s a
    have le:J ≤ mark s a:=sup_le (inc _ ha)
      ((Ideal.span_singleton_le_iff_mem _).mpr (hit _ ha))
    obtain ⟨Q,hQ,hqa⟩:=Ideal.exists_minimalPrimes_le le
    exact mem_biUnion.mpr ⟨Q,Ideal.mem_minimalPrimesFinset.mpr hQ,mem_filter.mpr ⟨ha,hqa⟩⟩
  have e: ∑ Q ∈ J.minimalPrimesFinset,mass Q ≤ b * mass P:=by
    unfold mass
    exact_mod_cast principalCut_sum_affineDegree_minimalPrimes_le hx hd
  calc
    _ ≤ ∑ Q ∈ J.minimalPrimesFinset,((L Q).card:ℝ):=by
      exact_mod_cast (show A.card ≤ ∑ Q ∈ J.minimalPrimesFinset,(L Q).card from
        (card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ Q ∈ J.minimalPrimesFinset,mass Q * k:=by
      refine sum_le_sum fun Q hQ => ?_
      have h:=Ideal.mem_minimalPrimesFinset.mp hQ
      exact next Q h (principalCut_natDegree_affineHilbertPolynomial_add_one hx h)
        _ (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2)
    _ ≤ _:=by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right e hk

theorem point_bound (hm:Messages6979 w A s) (inc: ∀ a ∈ A,P ≤ mark s a)
    (dim: (affineHilbertPolynomial P).natDegree = 0) :
    (A.card:ℝ) ≤ mass P:=by
  let z:=fun a => Part26.nativePoint (extend (s a))
  have inj:Set.InjOn z (A:Set K):=by
    intro a ha b hb e
    apply Crit01.mark_inj hm ha hb
    rw [Crit01.mark_eq,Crit01.mark_eq]
    exact congrArg (fun t => RingHom.ker (MvPolynomial.eval t)) e
  obtain ⟨hfin,hcard⟩:=finite_zeroLocus_and_ncard_le_affineDegree (K:=GenericField) P dim
  have sub: (A.image z:Set _) ⊆ zeroLocus GenericField P:=by
    intro u hu
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hu
    intro v hv
    rw [MvPolynomial.aeval_eq_eval]
    exact Crit01.mem_at.mp (inc a ha hv)
  have h:=Set.ncard_le_ncard sub hfin
  rw [Set.ncard_coe_finset,card_image_of_injOn inj] at h
  have hq: (A.card:ℚ) ≤ affineDegree P:= (Nat.cast_le.mpr h).trans hcard
  unfold mass
  exact_mod_cast hq

theorem section_bound (hm:Messages6979 w A s) (hp:P.IsPrime)
    (dim: (affineHilbertPolynomial P).natDegree = 1) (inc: ∀ a ∈ A,P ≤ mark s a)
    (hx:x ∉ P) (hd:x.totalDegree ≤ b) (hit: ∀ a ∈ A,x ∈ mark s a) :
    (A.card:ℝ) ≤ b * mass P:=by
  rw [← mul_one ((b:ℝ)*mass P)]
  refine sum_pay hp hx hd inc hit zero_le_one ?_
  intro Q _ drop B sub onQ
  rw [mul_one]
  exact point_bound (hm.mono sub) onQ (by omega)

private theorem chart_count (hm:Messages6979 w A s) (hp:P.IsPrime)
    (dim: (affineHilbertPolynomial P).natDegree = 1) (inc: ∀ a ∈ A,P ≤ mark s a)
    (hb:0 < b) (hd:F.totalDegree ≤ b) (reg:Regular s A F) :
    (A.card:ℝ) ≤ 2*b*lam*mass P:=by
  have pos:=mass_nonneg P
  have hl:=lam_pos
  by_cases many:1 < A.card
  · let j:=weightedTotalDegree Fin.val F + 3
    have rc:=Crit01.direct_recurrence (F:=F) hb (show 3 ≤ j by unfold j; omega)
      (by rw [weightedTotalDegree_one]; exact hd) (Nat.le_add_right _ _)
    have read:=rc.read (by decide:0 < 2) hb reg
    obtain ⟨i,miss,_,hi⟩:=Part19.weighted_site hm many (fun _ => 1)
    obtain ⟨y,out,box,hit⟩:=Crit01.value_section hm many read inc i miss
    let m:=133483 - (commonHits w A s).card
    have hdeg:weightedTotalDegree 1 y ≤ (2*m)*b:=Part23.four.mem_box.mp box 0
    rw [weightedTotalDegree_one] at hdeg
    have sub:Crit01.hitSet w s A i ⊆ A:=filter_subset _ _
    have cut:=section_bound (hm.mono sub) hp dim (fun _ h => inc _ (sub h)) out hdeg hit
    have hraw:179516 * (m:ℝ) * A.card ≤
        133500 * (262144:ℝ) * (Crit01.hitSet w s A i).card:=by
      have raw:179516 * m * (∑ _a ∈ A,(1:ℕ)) ≤
          133500 * 262144 * (∑ _a ∈ Crit01.hitSet w s A i,(1:ℕ)):=hi
      simp only [sum_const,smul_eq_mul,mul_one] at raw
      exact_mod_cast raw
    have hmpos:0 < m:=Nat.sub_pos_of_lt (Nat.lt_succ_of_le ((hm.common_le many).trans (by decide : 133474 ≤ 133482)))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 179516*m by positivity)
    refine (hraw.trans (mul_le_mul_of_nonneg_left cut (by norm_num))).trans_eq ?_
    rw [lam_eq]
    unfold Crit02.lambda
    push_cast
    ring
  rcases A.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  have strict:P < mark s a:=by
    apply lt_of_le_of_ne (inc a ha)
    intro e
    have hs:Function.Surjective (algebraMap GenericField (Jets ⧸ P)):=by
      intro z
      obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective z
      refine ⟨Crit01.atLabel s a v,?_⟩
      change Ideal.Quotient.mk P (MvPolynomial.C (Crit01.atLabel s a v)) = _
      apply sub_eq_zero.mp
      rw [← map_sub,Ideal.Quotient.eq_zero_iff_mem,e,Crit01.mem_at,map_sub,MvPolynomial.eval_C,
        sub_self]
    letI:Module.Finite GenericField (Jets ⧸ P):=
      Module.Finite.of_surjective (Algebra.linearMap GenericField (Jets ⧸ P)) hs
    rw [affineHilbertPolynomial_eq_C_finrank,Polynomial.natDegree_C] at dim
    exact Nat.zero_ne_one dim
  obtain ⟨y,out,box,hit⟩:=Crit01.coordinate (Crit01.positive hb (Nat.succ_pos 0)) strict
  have hdeg:weightedTotalDegree 1 y ≤ 3*b:=Part23.four.mem_box.mp box 0
  rw [weightedTotalDegree_one] at hdeg
  have cut:=section_bound hm hp dim inc out hdeg (fun t ht => by
    rw [card_le_one.mp (le_of_not_gt many) t ht a ha]
    exact hit)
  have l: (3:ℝ) ≤ 2*lam:=by norm_num [Crit01.lam,Part25.lowLambda]
  push_cast at cut
  exact cut.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right l (Nat.cast_nonneg b)).trans_eq (by ring)) pos)

theorem curve_count (hm:Messages6979 w A s) (hp:P.IsPrime)
    (dim: (affineHilbertPolynomial P).natDegree = 1) (inc: ∀ a ∈ A,P ≤ mark s a)
    (hf:f ∈ P) (hi:Irreducible f) (hb:0 < f.totalDegree) (small:f.totalDegree ≤ 386) :
    (A.card:ℝ) ≤ mass P * (f.totalDegree * (2*lam+1)):=by
  have hnn:=mass_nonneg P
  have hl:=lam_pos
  obtain ⟨F,rep⟩:=Proof05.representative hi
  have hd:F.totalDegree ≤ f.totalDegree:= (congrArg K1_13.Shape.b rep.shape_eq).le
  rcases cut_or_chart hp (rep.mem hf) rep.irr.ne_zero hd small with ⟨x,hx,deg,hit⟩ |
      ⟨L,hL,dL,out⟩
  · have cut:=section_bound hm hp dim inc hx deg (fun a ha => hit _ (inc _ ha))
    rw [← mul_assoc,mul_comm (mass P) (f.totalDegree:ℝ)]
    exact cut.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  let T:=A.filter fun a => nativeRow (separant L) ∈ mark s a
  have ts:T ⊆ A:=filter_subset _ _
  have rs:A \ T ⊆ A:=sdiff_subset
  have deg: (nativeRow (separant L)).totalDegree ≤ f.totalDegree:=by
    rw [native_degree]
    have h:=weightedTotalDegree_pderiv_le (1:Fin 4 → ℕ) 3 L
    rw [weightedTotalDegree_one,weightedTotalDegree_one] at h
    exact h.trans dL
  have cut:=section_bound (hm.mono ts) hp dim (fun _ ha => inc _ (ts ha))
    out deg (fun _ ha => (mem_filter.mp ha).2)
  have reg:Regular s (A \ T) L:=by
    intro a ha
    exact ⟨Proof05.row_mem.mp (inc _ (rs ha) hL),fun hz =>
      (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨rs ha,Proof05.row_mem.mpr hz⟩)⟩
  have pay:=chart_count (hm.mono rs) hp dim (fun _ ha => inc _ (rs ha)) hb dL reg
  rw [Crit02.splitCard ts]
  exact (add_le_add cut pay).trans_eq (by ring)

theorem boundary_cut (hi:Irreducible f) (box:InBox (shape4 f) ⟨386,167,51⟩)
    (ht:0 < (shape4 f).t) (hP: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P)
    (sub:B ⊆ boundary A s f) (inc: ∀ a ∈ B,P ≤ mark s a) :
    ∃ y ∉ P,y.totalDegree ≤ f.totalDegree ∧ ∀ a ∈ B,y ∈ mark s a:=by
  have sl:=Crit01.slope hi box ht
  rcases Proof06.singular_charts sl hi ht hP with all | ⟨r,g,v,_,prev,_,_,_,out,_⟩
  · obtain ⟨pair,_,_⟩:=sl.pair_derivative hi ht
    obtain ⟨y,hy,hd,hit⟩:=vertical_cut pair hP box.1 all
    exact ⟨y,hy,hd,fun a ha => hit _ (inc a ha)⟩
  refine ⟨_,out,?_,?_⟩
  · have low (n:ℕ): ((pderiv 3)^[n] f).totalDegree ≤ f.totalDegree:=by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h:=weightedTotalDegree_pderiv_le (1:Fin 4 → ℕ) 3 ((pderiv 3)^[n] f)
        rw [weightedTotalDegree_one,weightedTotalDegree_one] at h
        exact h.trans ih
    exact low _
  · intro a ha
    by_contra outside
    have bh:=sub ha
    simp only [boundary,mem_filter] at bh
    exact bh.2.2.2
      ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,inc _ ha,r,prev,outside⟩

/-- Works for every top factor in the full point box. At degree one
the derivative is a unit and the bound specializes to zero. -/
theorem missed (hm:Messages6979 w A s) (hi:Irreducible f)
    (box:InBox (shape4 f) ⟨386,167,51⟩) (ht:0 < (shape4 f).t) :
    ((boundary A s f).card:ℝ) ≤ topBoundary (shape4 f).b:=by
  let b:=f.totalDegree
  let I:=Ideal.span {f}
  have hp:I.IsPrime:= (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  have sl:=Crit01.slope hi box ht
  have hb:0 < b:=sl.pos
  have hb' : (1:ℝ) ≤ b:=by exact_mod_cast (show 1 ≤ b from hb)
  have hl:=lam_pos
  obtain ⟨pair,hder,_⟩:=sl.pair_derivative hi ht
  have ho:pderiv 3 f ∉ I:=fun h => hi.not_isUnit
    (pair.proper (dvd_refl _) (Ideal.mem_span_singleton.mp h))
  have hmass:mass I = (b:ℝ):=by
    unfold I mass
    rw [affineDegree_span_singleton hi.ne_zero,Rat.cast_natCast]
  have step: ((boundary A s f).card:ℝ) ≤
      ((b-1:ℕ):ℝ) * mass I * ((b:ℝ) * (b * (2*lam+1))):=by
    refine sum_pay hp ho hder (fun a ha => by
      simp only [boundary,mem_filter] at ha
      exact (Ideal.span_singleton_le_iff_mem _).mpr ha.2.1)
      (fun _ ha => by simp only [boundary,mem_filter] at ha; exact ha.2.2.1) (by positivity) ?_
    intro P hP _ B sub inc
    have minP: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P:=by
      rw [Ideal.span_insert]
      exact hP
    have hf:f ∈ P:=minP.le (Ideal.subset_span (by simp))
    obtain ⟨y,out,deg,hit⟩:=boundary_cut hi box ht minP sub inc
    rw [← mul_assoc,mul_comm (mass P)]
    refine sum_pay minP.isPrime out deg inc hit (by positivity) ?_
    intro Q hQ drop L le through
    have hdim:=pair.dim minP
    have hsub:L ⊆ A:=by
      intro a ha
      have he:=sub (le ha)
      simp only [boundary,mem_filter] at he
      exact he.1
    exact curve_count (hm.mono hsub) hQ.isPrime (by omega) through
      (hQ.le (Ideal.mem_sup_left hf)) hi hb box.1
  rw [hmass,Nat.cast_sub hb,Nat.cast_one] at step
  refine step.trans ?_
  change _ ≤ ((b:ℝ)^2-1)*((b:ℝ)^2 * (2*lam+1))
  calc
    _ = ((b:ℝ)^2-b)*((b:ℝ)^2 * (2*lam+1)):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (sub_le_sub_left hb' _) (by positivity)


end
end Koala6979.Link14
