import ProximityPrize.SubmissionLower.Proof05Surface

/-!
Assignment on the lower graph and on the positive-top point factors.
The regular labels have a chart with the required derivative. A singular
label still has a specified pair component, even on the bad boundary.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Proof05
noncomputable section

open Finset
open K1_13 (Row Geom jet atJet shape InBox extend)
open K1_13_6 (separant partialFlow)
open MvPolynomial (C pderiv)
open Part25 (NativeJets Assigned nativeRow)
open Koala6978.Jet4.Subcase2bCore
open scoped Classical

def FitsPoint (R:Row 4):=InBox (shape R) ⟨358,155,48⟩

/-- A chart witness, before taking the common combination in Part28. -/
def Regular (P:Surface) (S:Polynomial Geom):Prop:=
  Assigned P S ∧ ∃ L:Row 4,nativeRow L ∈ P ∧ InBox (shape L) ⟨358,156,48⟩ ∧
    atJet (separant L) S ≠ 0

theorem Regular.native {P:Surface} {S:Polynomial Geom} (h:Regular P S) :
    ∃ f ∈ (P.restrictScalars K1_13_6.GenericField ⊓
        Box4Submodule K1_13_6.GenericField 358 156 48),
      pderiv 3 f ∉ Part25.nativeMark S:=by
  obtain ⟨_,L,hl,hb,hs⟩:=h
  refine ⟨nativeRow L,⟨hl,mem_box4Submodule_iff.mpr ?_⟩,?_⟩
  · rw [row_shape]
    exact hb
  · rw [← row_sep,row_mem]
    exact hs

section Lower

variable {R:Row 4}

theorem lower_flow_at (ht: (shape R).t = 0) {S:Polynomial Geom}
    (hr:atJet R S = 0):atJet (partialFlow R) S = 0:=by
  let g:Row 4:=MvPolynomial.X 3 - C (jet S (3:Fin 4))
  have hg:atJet g S = 0:=by simp [g,atJet]
  have hsg:separant g = 1:=by
    rw [separant,show g = MvPolynomial.X 3 - C (jet S (3:Fin 4)) from rfl,map_sub,
      MvPolynomial.pderiv_X_self,MvPolynomial.pderiv_C,sub_zero]
  have hsr:separant R = 0:=
    MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero (show R.degreeOf 3 = 0 from ht)
  have h:=K1_13_6.eval_flowNumerator g R S hg
  rw [K1_13_6.flowNumerator,hsg,hsr,one_mul,mul_zero,sub_zero,hr,map_zero,mul_zero] at h
  exact h

theorem lower_flow_box (ht: (shape R).t = 0) (hb:FitsPoint R) :
    InBox (shape (partialFlow R)) ⟨(shape R).b,156,1⟩:=by
  have hw: ∀ m ∈ R.support,(R.coeff m).natDegree ≤
      R.support.sup (fun x => (R.coeff x).natDegree):=
    fun _ hm => Finset.le_sup (f:=fun x => (R.coeff x).natDegree) hm
  have h:=Koala6978.Jet4.Subcase2bAncAux.partialFlow_xdeg_props
    (P:=R) (B:= (shape R).b) (J:=155) le_rfl hb.2.1 hw
  refine ⟨h.1,h.2.1,?_⟩
  let w:Fin 4 → ℕ:=Pi.single 3 1
  have ha:R.weightedTotalDegree w ≤ 0:=by
    rw [show w = Pi.single (3:Fin 4) 1 from rfl,MvPolynomial.weightedTotalDegree_piSingle]
    exact ht.le
  have hx:=K1_13_7_2_1.partialFlow_weight w 0 1
    (fun i => by fin_cases i <;> unfold w <;> decide)
    (fun i => by fin_cases i <;> unfold w <;> decide) R ha
  dsimp only [w] at hx
  rw [MvPolynomial.weightedTotalDegree_piSingle] at hx
  exact hx

/-- The graph is cut by the irreducible positive-top factor of partialFlow.
Its possibly nonconstant content is a unit at every regular label. -/
theorem lower_candidates (ht: (shape R).t = 0) (hb:FitsPoint R) (hn:R ≠ 0) :
    ∃ T:Finset Surface,T.card ≤ (shape R).b * (shape R).b ∧
      (∀ P ∈ T,SmoothBranch P) ∧
      ∀ S:Polynomial Geom,atJet R S = 0 → atJet (separant (partialFlow R)) S ≠ 0 →
        ∃ P ∈ T,Regular P S:=by
  have hbox:=lower_flow_box ht hb
  by_cases hzero: (shape (partialFlow R)).t = 0
  · refine ⟨∅,by simp,by simp,?_⟩
    intro S _ hs
    have he:separant (partialFlow R) = 0:=
      MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero
        (show (partialFlow R).degreeOf 3 = 0 from hzero)
    exact (hs (by rw [he,atJet,map_zero])).elim
  have ht1: (shape4 (nativeRow (partialFlow R))).t = 1:=by
    rw [row_shape]
    have h1: (shape (partialFlow R)).t ≤ 1:=hbox.2.2
    omega
  obtain ⟨g,q,he,hg,hgt,hq⟩:=linear_divisor ht1
  obtain ⟨G,hG⟩:=representative hg
  have hd:nativeRow G ∣ nativeRow (partialFlow R):=hG.dvd.trans ⟨q,he⟩
  have hgn:nativeRow (partialFlow R) ≠ 0:=by
    intro h
    simp [h,shape4] at ht1
  have hgb:= (box_dvd hgn hd).1
  rw [row_shape,row_shape] at hgb
  have hgt1: (shape G).t = 1:=by rw [hG.shape_eq,hgt]
  have hbound: (shape G).b ≤ (shape R).b:=hgb.trans hbox.1
  have hp:Pair G R:=by
    refine ⟨hG.irr,by omega,?_,hbound.trans hb.1,hb.1.trans (by decide)⟩
    intro h
    have h' := (box_dvd (row_nonzero hn) (map_dvd nativeRow h)).2.2
    rw [row_shape,row_shape] at h'
    omega
  refine ⟨candidates G R,hp.count.trans (Nat.mul_le_mul_right _ hbound),fun _ => hp.branch,?_⟩
  intro S hr hs
  have hflow:nativeRow (partialFlow R) ∈ Part25.nativeMark S:=
    row_mem.mpr (lower_flow_at ht hr)
  have hprime: (Part25.nativeMark S).IsPrime:=by
    letI: (K1_13_6.markIdeal S).IsPrime:=RingHom.ker_isPrime _
    exact Ideal.comap_isPrime Part25.base _
  rw [he] at hflow
  have hm:g ∈ Part25.nativeMark S:=by
    refine (hprime.mem_or_mem hflow).resolve_right ?_
    intro hq'
    apply hs
    rw [← row_mem,row_sep]
    exact (Part25.nativeMark S).mem_of_dvd hq hq'
  obtain ⟨P,hP,hmark⟩:=candidate_at (row_mem.mp (hG.mem hm)) hr
  have hmem:=P.mem_of_dvd hd (mem_candidates.mp hP).left
  exact ⟨P,hP,hmark,partialFlow R,hmem,⟨hbox.1.trans hb.1,hbox.2.1,hbox.2.2.trans (by decide:1 ≤ 48)⟩,hs⟩

end Lower

section Upper

variable {R Q:Row 4} {Γ:Labels} {s:Scalar} {e:ℕ}

/-- A predecessor that still has nonzero separant at a particular mark.
The index k is the last vanishing derivative at the native prime. -/
def Predecessor (R:Row 4) (P:Surface) (S:Polynomial Geom):Prop:=
  ∃ k ≤ (shape R).t,nativeRow (separant^[k] R) ∈ P ∧
    atJet (separant (separant^[k] R)) S ≠ 0

theorem predecessor_regular {P:Surface} {S:Polynomial Geom} (hb:FitsPoint R)
    (ha:Assigned P S) (h:Predecessor R P S):Regular P S:=by
  obtain ⟨k,_,hm,hs⟩:=h
  have hc:=Koala6978.Jet4.Subcase2bSing.shape_iter_separant_le (b:=358) (j:=155)
    (t:=48) hb k
  exact ⟨ha,_,hm,⟨hc.1.trans (Nat.sub_le _ _),
    (hc.2.1.trans (Nat.sub_le _ _)).trans (by decide),hc.2.2.trans (Nat.sub_le _ _)⟩,hs⟩

theorem routed_regular {γ:K1.K} {P:Surface} (hb:FitsPoint R) (h:Routed s R Q γ P)
    (hboundary:atJet (separant R) (extend (s γ)) = 0 → Predecessor R P (extend (s γ))) :
    Regular P (extend (s γ)):=by
  rcases h with ⟨ha,⟨hs,_⟩ | ⟨hs,ho⟩⟩
  · exact predecessor_regular hb ha (hboundary hs)
  · exact ⟨ha,R,ho.left,⟨hb.1,hb.2.1.trans (by decide),hb.2.2⟩,hs⟩

theorem regular_part {P:Surface} {A:Surface → Labels}
    (h:Fibres Γ (both R Q) (Routed s R Q) A) (hP:P ∈ both R Q)
    (hne: (A P).Nonempty) (hs:nativeRow (separant R) ∉ P) :
    Over R Q P ∧ ∀ γ ∈ A P,Assigned P (extend (s γ)):=by
  obtain ⟨γ,hγ⟩:=hne
  refine ⟨?_,fun a ha => (h.on P hP a ha).1⟩
  rcases (h.on P hP γ hγ).2 with ⟨hzero,ho⟩ | ⟨_,ho⟩
  · exact (hs ho.right).elim
  · exact ho

/-- Canonical exceptional set before any stable-component tests. -/
def missed (Γ:Labels) (s:Scalar) (T:Finset Surface):Labels:=
  Γ.filter fun γ => ¬ ∃ P ∈ T,Regular P (extend (s γ))

theorem missed_subset (Γ:Labels) (s:Scalar) (T:Finset Surface) :
    missed Γ s T ⊆ Γ:=filter_subset _ _

theorem missed_top (h:Companion Γ s e R Q) (he:0 < e) (hb:FitsPoint R)
    (hr: ∀ γ ∈ Γ,atJet R (extend (s γ)) = 0)
    {γ:K1.K} (hγ:γ ∈ missed Γ s (both R Q)) :
    atJet (separant R) (extend (s γ)) = 0 ∧
      ∀ P ∈ candidates R (separant R),Assigned P (extend (s γ)) →
        ¬ Predecessor R P (extend (s γ)):=by
  obtain ⟨hg,hn⟩:=mem_filter.mp hγ
  constructor
  · by_contra hreg
    obtain ⟨P,hp,ha⟩:=candidate_at (hr γ hg) (h.vanishes he hg)
    exact hn ⟨P,mem_union_left _ hp,ha,R,(mem_candidates.mp hp).left,
      ⟨hb.1,hb.2.1.trans (by decide),hb.2.2⟩,hreg⟩
  · intro P hp ha hpred
    exact hn ⟨P,mem_union_right _ hp,predecessor_regular hb ha hpred⟩

end Upper


end
end Koala6979.Proof05
