import ProximityPrize.SubmissionLower.Critical01
import ProximityPrize.SubmissionLower.Link14Singular

section Pack
/-! Ordinary degree on the missed boundary. Minimize degree over all
physical rows on the prime. If no chart is regular, preservation by
the physical flow would force all four partial derivatives to vanish
on every minimizing row. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset MvPolynomial
open K1_13 (Geom Row atJet extend)
open K1_13_6 (GenericField partialFlow coefficientDerivative separant)
open Part25 (nativeRow nativeMark)
open Join03 (Jets Surface)
open Koala6978.Jet4.Subcase2bCore (shape4)
open scoped Classical BigOperators

local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom Polynomial.C_injective K1.p

variable {P:Surface} {b:ℕ} {F:Row 4} {f:Jets}

private theorem absent {i:Fin 4} (hd:F.totalDegree ≤ 358)
    (hz:pderiv i F = 0):F.degreeOf i = 0:=by
  by_contra hn
  have small:= (F.degreeOf_le_totalDegree i).trans_lt (hd.trans_lt (by decide:358 < K1.p))
  have nz: ((F.degreeOf i:ℕ):Polynomial Geom) ≠ 0:=fun h =>
    small.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((CharP.cast_eq_zero_iff _ K1.p _).mp h))
  exact pderiv_ne_zero_of_natCast_ne_zero i F nz hz

private theorem coeff_free {i:Fin 4} (h:F.degreeOf i = 0) :
    (coefficientDerivative F).degreeOf i = 0:=by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  unfold coefficientDerivative at hm
  obtain ⟨u,hu,hmu⟩:=mem_biUnion.mp (MvPolynomial.support_sum hm)
  have e:m = u:=mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
  exact degreeOf_le_iff.mp h.le m (e.symm ▸ hu)

/-- Commuting a coordinate derivative past the physical flow. -/
private theorem previous (i:Fin 3) (h:F.degreeOf i.succ = 0)
    (hd:pderiv i.succ (partialFlow F) = 0):pderiv i.castSucc F = 0:=by
  let c:Row 4:=C (Polynomial.C ((i.val+1:ℕ):Geom))
  have hu:IsUnit c:=by
    have hn: ((i.val+1:ℕ):Geom) ≠ 0:=fun eq =>
      (show i.val+1 < K1.p from (Nat.succ_le_of_lt i.isLt).trans_lt (by decide)).not_ge
        (Nat.le_of_dvd (Nat.succ_pos i.val) ((CharP.cast_eq_zero_iff _ K1.p _).mp eq))
    exact ((isUnit_iff_ne_zero.mpr hn).map Polynomial.C).map C
  have hzero (k:Fin 3):pderiv i.succ (pderiv k.castSucc F) = 0:=
    pderiv_eq_zero_of_degreeOf_eq_zero
      (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le _ _ _).trans h.le))
  apply hu.mul_left_cancel
  rw [mul_zero,← hd,partialFlow,map_add,pderiv_eq_zero_of_degreeOf_eq_zero (coeff_free h),
    zero_add,map_sum,Finset.sum_eq_single i]
  · simp only [c,pderiv_mul,hzero,mul_zero,add_zero,pderiv_C,zero_mul,zero_add,
      pderiv_X_self,mul_one]
  · intro k _ hk
    have hne:k.succ ≠ i.succ:=fun e => hk (Fin.succ_inj.mp e)
    rw [pderiv_mul,hzero,mul_zero,add_zero,pderiv_mul,pderiv_C,zero_mul,zero_add,
      pderiv_X_of_ne hne,mul_zero,zero_mul]
  · simp

theorem native_degree (F:Row 4): (nativeRow F).totalDegree = F.totalDegree:=
  congrArg K1_13.Shape.b (Proof05.row_shape F)

private theorem flow_degree (F:Row 4): (partialFlow F).totalDegree ≤ F.totalDegree:=by
  have hw: ∀ m ∈ F.support,(F.coeff m).natDegree ≤
      F.support.sup (fun t => (F.coeff t).natDegree):=
    fun _ hm => Finset.le_sup (f:=fun t => (F.coeff t).natDegree) hm
  exact (Koala6978.Jet4.Subcase2bAncAux.partialFlow_xdeg_props
    (P:=F) le_rfl (le_refl (K1_13.indexDegree F)) hw).1

private theorem nonconstant (hp:P.IsPrime) (hf:nativeRow F ∈ P) (hn:F ≠ 0) :
    0 < F.totalDegree:=by
  by_contra! h
  have hzero: (nativeRow F).totalDegree = 0:=by rw [native_degree]; omega
  have he:=totalDegree_eq_zero_iff_eq_C.mp hzero
  have hc: (nativeRow F).coeff 0 ≠ 0:=fun e => Proof05.row_nonzero hn
    (he.trans (by rw [e,map_zero]))
  have hu:IsUnit (nativeRow F):=by
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  exact hp.ne_top (P.eq_top_of_isUnit_mem hf hu)

def UniversalCut (P:Surface) (b:ℕ):Prop:=
  ∃ x:Jets,x ∉ P ∧ x.totalDegree ≤ b ∧
    ∀ T:Polynomial Geom,P ≤ nativeMark T → x ∈ nativeMark T

def SimpleRow (P:Surface) (b:ℕ):Prop:=
  ∃ L:Row 4,nativeRow L ∈ P ∧ L.totalDegree ≤ b ∧ nativeRow (separant L) ∉ P

/-- Works for curves as well as surfaces, with no assumptions on
projection to the lower jets. The minimum degree is taken only once. -/
theorem cut_or_chart (hp:P.IsPrime) (hf:nativeRow F ∈ P) (hn:F ≠ 0)
    (hd:F.totalDegree ≤ b) (hb:b ≤ 358) :
    UniversalCut P b ∨ SimpleRow P b:=by
  by_contra bad
  let pred (n:ℕ):= ∃ L:Row 4,nativeRow L ∈ P ∧ L ≠ 0 ∧ L.totalDegree = n
  have ex: ∃ n,pred n:= ⟨_,F,hf,hn,rfl⟩
  let d:=Nat.find ex
  have db:d ≤ b:= (Nat.find_min' ex (show pred F.totalDegree from ⟨F,hf,hn,rfl⟩)).trans hd
  obtain ⟨L,hl,hnl,he⟩:=Nat.find_spec ex
  have dpos:0 < d:= (nonconstant hp hl hnl).trans_eq he
  let all (i:Fin 4):= ∀ U:Row 4,nativeRow U ∈ P → U.totalDegree ≤ d → pderiv i U = 0
  have top:all 3:=by
    intro U hu hud
    have h:nativeRow (pderiv 3 U) ∈ P:=by
      by_contra hx
      exact bad (Or.inr ⟨U,hu,hud.trans db,hx⟩)
    by_contra nz
    have hd' :d ≤ (pderiv 3 U).totalDegree:=
      Nat.find_min' ex (show pred (pderiv 3 U).totalDegree from ⟨_,h,nz,rfl⟩)
    have drop:=weightedTotalDegree_pderiv_le_sub (1:Fin 4 → ℕ) 3 U
    rw [weightedTotalDegree_one,weightedTotalDegree_one,Pi.one_apply] at drop
    omega
  have step (i:Fin 3) (a:all i.succ):all i.castSucc:=by
    intro U hu hud
    have small:= (hud.trans db).trans hb
    have h3:=absent small (top U hu hud)
    have hU:= (flow_degree U).trans hud
    have on:nativeRow (partialFlow U) ∈ P:=by
      by_contra hx
      apply bad
      refine Or.inl ⟨nativeRow (partialFlow U),hx,?_,?_⟩
      · rw [native_degree]
        exact hU.trans db
      · intro T hit
        exact Proof05.row_mem.mpr (Proof05.lower_flow_at (R:=U) h3 (Proof05.row_mem.mp (hit hu)))
    exact previous i (absent small (a U hu hud)) (a _ on hU)
  have a2:all 2:=step 2 top
  have a1:all 1:=step 1 a2
  have a0:all 0:=step 0 a1
  have every (i:Fin 4):L.degreeOf i = 0:=by
    apply absent ((he.le.trans db).trans hb)
    fin_cases i
    · exact a0 L hl he.le
    · exact a1 L hl he.le
    · exact a2 L hl he.le
    · exact top L hl he.le
  apply (nonconstant hp hl hnl).not_ge
  apply Finset.sup_le
  intro m hm
  have eq:m = 0:=by
    ext i
    exact Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (every i).le m hm)
  simp [eq]

/-- Even if every iterate vanishes generically, the proper equation
on all solution marks costs at most b in ordinary degree. -/
theorem vertical_cut (p:Proof06.Pair f (pderiv 3 f))
    (hm: (Ideal.span {f,pderiv 3 f}).IsMinimalPrime P)
    (hb:f.totalDegree ≤ 358) (hv: ∀ k:ℕ,(pderiv 3)^[k] f ∈ P) :
    UniversalCut P f.totalDegree:=by
  obtain ⟨F,rep⟩:=Proof05.representative p.irred
  have hd:F.totalDegree ≤ f.totalDegree:= (congrArg K1_13.Shape.b rep.shape_eq).le
  rcases cut_or_chart hm.isPrime (rep.mem (hv 0)) rep.irr.ne_zero hd hb with h | ⟨G,hg,_,hs⟩
  · exact h
  have st:Proof06.Stable (Part25.coord 3) P:=by
    by_contra hn
    have prod:Proof06.ProductRule (Part25.coord 3):=by
      intro x y
      change pderiv 3 (x*y) = pderiv 3 x * y + x * pderiv 3 y
      rw [pderiv_mul]
    obtain ⟨k,_,out⟩:=Proof06.nonstable_pair hm.isPrime (p.length_eq hm)
      (Part26.length_guard ((p.bounded hm).trans p.small)) prod hn
    rcases out with h | h
    · exact h (hv k)
    · have h' :=hv (k+1)
      rw [Function.iterate_succ_apply] at h'
      exact h h'
  rw [Proof05.row_sep] at hs
  exact (hs (st _ hg)).elim


end
end Koala6979.Link14
end Pack

section Pack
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
    let m:=133478 - (commonHits w A s).card
    have hdeg:weightedTotalDegree 1 y ≤ (2*m)*b:=Part23.four.mem_box.mp box 0
    rw [weightedTotalDegree_one] at hdeg
    have sub:Crit01.hitSet w s A i ⊆ A:=filter_subset _ _
    have cut:=section_bound (hm.mono sub) hp dim (fun _ h => inc _ (sub h)) out hdeg hit
    have hraw:179536 * (m:ℝ) * A.card ≤
        133500 * (262144:ℝ) * (Crit01.hitSet w s A i).card:=by
      have raw:179536 * m * (∑ _a ∈ A,(1:ℕ)) ≤
          133500 * 262144 * (∑ _a ∈ Crit01.hitSet w s A i,(1:ℕ)):=hi
      simp only [sum_const,smul_eq_mul,mul_one] at raw
      exact_mod_cast raw
    have hmpos:0 < m:=Nat.sub_pos_of_lt (Nat.lt_succ_of_le (hm.common_le many))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 179536*m by positivity)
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
    (hf:f ∈ P) (hi:Irreducible f) (hb:0 < f.totalDegree) (small:f.totalDegree ≤ 358) :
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

theorem boundary_cut (hi:Irreducible f) (box:InBox (shape4 f) ⟨358,155,48⟩)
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
    (box:InBox (shape4 f) ⟨358,155,48⟩) (ht:0 < (shape4 f).t) :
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
end Pack
