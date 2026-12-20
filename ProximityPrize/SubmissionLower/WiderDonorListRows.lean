import ProximityPrize.SubmissionLower.WiderDonorKernel

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

namespace Koala7000.WiderDonor
noncomputable section
open i4 P5_8 P5_8_3 PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial Finset
open scoped BigOperators
open qmRQvQa (finiteWeighted)

def wideCaps : Jn := ⟨7100, 2287, 1143⟩
def wideGq (a : Jn) : ℕ :=
  ∑ i ∈ range (wideCaps.B / a.B),
    let l := i+1
    if l*a.J ≤ wideCaps.J ∧ l*a.C ≤ wideCaps.C then
      aMt (wideCaps.wD ⟨l*a.B,l*a.J,l*a.C⟩)
    else 0

def wideRows (w : Node → K) (T : ℕ) : Submodule K Equation :=
  (nativeBand wideCaps ⊓ restrictWeightedDegree (differentialWeight N) T) ⊓
    ⨅ i : Node, (localConstraintAt (d:=2) wider.m (node i) (w i)).ker

def wideLayerBound (a : Jn) (l : ℕ) : ℕ :=
  if dM (powerCaps a l) wideCaps then Module.finrank K (symbolBand (wideCaps.wD (powerCaps a l)))
  else 0

def wideLayerCost (a : Jn) (l : ℕ) : ℕ :=
  if dM (powerCaps a l) wideCaps then aMt (wideCaps.wD (powerCaps a l)) else 0
theorem mem_wideRows {w:Node→K} {T:ℕ} {R:Equation} :
  R∈wideRows w T↔R∈nativeBand wideCaps∧differentialWeightedDegree N R≤T ∧
    ∀ i,SatisfiesLocalConstraints wider.m (node i) (w i) R:= by
 simp only [wideRows,Submodule.mem_inf,mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
  Submodule.mem_iInf,LinearMap.mem_ker,differentialWeightedDegree,SatisfiesLocalConstraints,
  and_assoc]

instance finiteWideRows (w:Node→K) (T:ℕ) :Module.Finite K (wideRows w T) := by
 let:=finiteWeighted (differentialWeight (d:=2) N) (by
   intro i
   cases i with
   | none=>decide
   | some j=>exact (differentialWeight_some_pos_of_order_lt_degree (by decide :2<N) j).ne') T
 exact Submodule.finiteDimensional_of_le
   (show wideRows w T≤ restrictWeightedDegree (differentialWeight N) T from
     fun _ h=>h.1.2)

private abbrev weight:=differentialWeight (d:=2) N
private abbrev Exponent:=Fin 3 →₀ ℕ
private def boundaryExponent (T:ℕ) (u:Exponent) :JetVariable 2 →₀ ℕ :=
 u.optionElim (T - u.weight (fun j=>N - j.val))
private theorem boundary_inj (T:ℕ) :Function.Injective (boundaryExponent T) :=
 fun _ _ h=> by
  simpa only [boundaryExponent,Finsupp.some_optionElim] using congrArg Finsupp.some h
private def pullback {F α β:Type} [Semiring F] {f :α→β} (hf :Function.Injective f) :
   AddMonoidAlgebra F β →ₗ[F] AddMonoidAlgebra F α :=
 (AddMonoidAlgebra.coeffLinearEquiv F (S:=F) (M:= α)).symm.toLinearMap ∘ₗ
   Finsupp.lcomapDomain (R:=F) (M:=F) f hf ∘ₗ
   (AddMonoidAlgebra.coeffLinearEquiv F (S:=F) (M:=β)).toLinearMap
private def boundary (T:ℕ) :Equation →ₗ[K] MvPolynomial (Fin 3) K :=
 pullback (boundary_inj T)
private theorem boundary_coeff (T:ℕ) (R:Equation) (u:Exponent) :
  (boundary T R).coeff u=R.coeff (boundaryExponent T u) := by
 change (Finsupp.comapDomain (boundaryExponent T) (AddMonoidAlgebra.coeff R) (boundary_inj T).injOn) u= _
 exact Finsupp.comapDomain_apply _ _ _ _
private theorem bVx {T:ℕ} {R:Equation}
    (hR:R.weightedTotalDegree weight≤T) (hz :boundary T R=0) :
    ∀ u∈R.support,u.weight weight<T:= by
  intro u hu
  apply lt_of_le_of_ne ((le_weightedTotalDegree weight hu).trans hR)
  intro he
  have hw:u.weight weight=u none+u.some.weight (fun j=>N - j.val) := by
    calc
      _=(u.some.optionElim (u none)).weight weight:= by rw [Finsupp.optionElim_some]
      _ = _:= by
        have h:weight=fun j=>j.elim 1 (fun i=>N - i.val) := by
          funext j
          cases j <;> rfl
        rw [h,Finsupp.weight_optionElim,one_mul]
  have hx :boundaryExponent T u.some=u:= by
    rw [boundaryExponent,← he,hw,Nat.add_sub_cancel,Finsupp.optionElim_some]
  have hc:=congrArg (fun P:MvPolynomial (Fin 3) K=>P.coeff u.some) hz
  rw [boundary_coeff,hx,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hc
  exact (mem_support_iff.mp hu) hc
private theorem boundary_band {s :Jn} {R:Equation} (hR:R∈nativeBand s) (T:ℕ) :
   boundary T R∈symbolBand s := by
 apply (mem_restrictSupport_iff K).mpr
 intro u hu
 have hm:boundaryExponent T u∈R.support :=
   mem_support_iff.mpr (by simpa only [boundary_coeff] using mem_support_iff.mp hu)
 have ⟨hB,hJ,hC⟩:=mem_nativeBand.mp hR
 refine ⟨?_,?_,?_⟩
 · have h:=(le_weightedTotalDegree jetDegreeWeight hm).trans hB
   have hw: (jetDegreeWeight:JetVariable 2→ℕ)=fun j=>j.elim 0 (fun _=>1) := by
    funext j
    cases j <;> rfl
   simpa only [hw,Finsupp.weight_elim_zero_one,boundaryExponent,Finsupp.some_optionElim] using h
 · have h:=(le_weightedTotalDegree i4.indexWeight hm).trans hJ
   change (boundaryExponent T u).weight (fun j=>j.elim 0 Fin.val)≤ s.J at h
   simpa only [boundaryExponent,Finsupp.weight_optionElim,zero_mul,zero_add] using h
 · have h:=(monomial_le_degreeOf (some (Fin.last 2)) hm).trans hC
   simpa only [boundaryExponent,Finsupp.optionElim_apply_some] using h
private instance finiteSymbols (s :Jn) :Module.Finite K (symbolBand s) := by
 let v := fun _:Fin 3=>(1 :ℕ)
 let W:Submodule K (MvPolynomial (Fin 3) K) :=restrictWeightedDegree v s.B
 let:Module.Finite K W :=
  Module.Finite.iff_fg.mpr (restrictWeightedDegree_fg v (fun _=>one_ne_zero) s.B)
 apply Submodule.finiteDimensional_of_le (S₂:=W)
 apply restrictSupport_mono
 intro u hu
 change u.weight (fun _=>1)≤ s.B
 rw [← Finsupp.degree_eq_weight_one]
 exact hu.1
private def previous (w:Node→K) (T:ℕ) :Submodule K Equation :=
 if T=0 then ⊥ else wideRows w (T - 1)
private instance finitePrevious (w:Node→K) (T:ℕ) :
   Module.Finite K (previous w T) := by
 by_cases h:T=0
 · rw [previous,ite_eq_left h]
   infer_instance
 · rw [previous,ite_eq_right h]
   infer_instance
theorem wideLayer (w:Node→K) (T:ℕ) (H :Equation) (hH :H≠0)
    (hd : ∀ R∈wideRows w T,H∣R) :
    Module.finrank K (wideRows w T)≤Module.finrank K (previous w T) +
      if dM (caps H) wideCaps then
        Module.finrank K (symbolBand (wideCaps.wD (caps H))) else 0:= by
  classical
  by_cases hs :dM (caps H) wideCaps∧H.weightedTotalDegree weight≤T
  swap
  · have he :wideRows w T = ⊥ := by
      apply bot_unique
      intro R hR
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨hc,hw,_⟩:=mem_wideRows.mp hR
      have ⟨hb,hj,ht⟩:=caps_dvd (hd R hR) hn
      have ⟨cb,cj,ct⟩:=mem_nativeBand.mp hc
      exact hs ⟨⟨hb.trans cb,hj.trans cj,ht.trans ct⟩,
        (weightedTotalDegree_le_of_dvd weight (hd R hR) hn).trans hw⟩
    rw [he,finrank_bot]
    exact Nat.zero_le _
  rw [ite_eq_left hs.1]
  let mulH :=LinearMap.mulLeft K H
  let Q:=(wideRows w T).comap mulH
  let m:Q →ₗ[K] wideRows w T :=
    (mulH.comp Q.subtype).codRestrict _ (fun L=>L.property)
  have hm:Function.Injective m:= by
    intro L R he
    exact Subtype.ext (mul_left_cancel₀ hH (congrArg Subtype.val he))
  have hsurj:Function.Surjective m:= by
    intro R
    obtain ⟨L,hL⟩:=hd R.val R.property
    refine ⟨⟨L,?_⟩,Subtype.ext hL.symm⟩
    change H*L∈wideRows w T
    rw [← hL]
    exact R.property
  let e :=LinearEquiv.ofBijective m ⟨hm,hsurj⟩
  let:Module.Finite K Q:=Module.Finite.of_injective m hm
  let s :=wideCaps.wD (caps H)
  let U:=T - H.weightedTotalDegree weight
  have hcap (L:Q) :L.val∈nativeBand s := by
    by_cases hz :L.val=0
    · rw [hz]
      exact Submodule.zero_mem _
    · have hn: (m L).val≠0:=mul_ne_zero hH hz
      exact mem_nativeBand.mpr
        (c54 hn dvd_rfl rfl (mem_nativeBand.mp (mem_wideRows.mp (m L).property).1))
  let b:Q →ₗ[K] symbolBand s :=
    ((boundary U).comp Q.subtype).codRestrict _ (fun L=>boundary_band (hcap L) U)
  have hb:Module.finrank K b.range≤Module.finrank K (symbolBand s) :=
    LinearMap.finrank_le_finrank_of_injective b.range.subtype_injective
  have hk (L:b.ker) :H*L.val.val∈previous w T:= by
    obtain ⟨hc,hw,hl⟩:=mem_wideRows.mp (m L.val).property
    change (H*L.val.val).weightedTotalDegree weight≤T at hw
    have hstrict (hn:L.val.val≠0) : (H*L.val.val).weightedTotalDegree weight<T:= by
      have hz :boundary U L.val.val=0:=congrArg Subtype.val (LinearMap.mem_ker.mp L.property)
      rw [weightedTotalDegree_mul _ _ _ hH hn] at hw ⊢
      have hle :L.val.val.weightedTotalDegree weight≤U:=Nat.le_sub_of_add_le (by omega)
      obtain ⟨u,hu⟩:=support_nonempty.mpr hn
      have hu' := bVx hle hz u hu
      have hlt:L.val.val.weightedTotalDegree weight<U :=
        (Finset.sup_lt_iff (by omega :0<U)).mpr (bVx hle hz)
      exact (Nat.add_lt_add_left hlt _).trans_le (Nat.add_sub_of_le hs.2).le
    unfold previous
    split
    · rename_i hT
      rw [Submodule.mem_bot]
      by_contra hn
      have :=hstrict (right_ne_zero_of_mul hn)
      omega
    · rename_i hT
      refine mem_wideRows.mpr ⟨hc,?_,hl⟩
      by_cases hn:L.val.val=0
      · rw [hn,mul_zero]
        exact Nat.zero_le _
      · exact Nat.le_sub_one_of_lt (hstrict hn)
  let g:b.ker →ₗ[K] previous w T :=
    ((mulH.comp Q.subtype).comp b.ker.subtype).codRestrict _ hk
  have hker :Module.finrank K b.ker≤Module.finrank K (previous w T) := by
    apply LinearMap.finrank_le_finrank_of_injective (f :=g)
    intro L R he
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hH (congrArg Subtype.val he)))
  rw [← e.finrank_eq,← b.finrank_range_add_finrank_ker,Nat.add_comm]
  exact Nat.add_le_add hker hb
theorem wideTelescope (w:Node→K) (W:ℕ) (c:ℕ→ℕ)
   (h : ∀ T≤W,Module.finrank K (wideRows w T)≤Module.finrank K (previous w T)+c T) :
   Module.finrank K (wideRows w W) ≤ ∑ T∈range (W+1),c T:= by
 induction W with
 | zero =>
   have h0:previous w 0 = ⊥ := by simp [previous]
   have hh:=h 0 le_rfl
   rw [h0,finrank_bot,zero_add] at hh
   simpa only [Nat.zero_add,sum_range_one] using hh
 | succ W ih =>
   have hW:=h (W+1) le_rfl
   have hprev :previous w (W+1)=wideRows w W:= by simp [previous]
   rw [hprev] at hW
   rw [sum_range_succ]
   exact hW.trans (Nat.add_le_add_right (ih (fun T hT=>h T (hT.trans (Nat.le_succ W)))) _)
theorem wideMonotone {a b:Jn} (hp:0<a.B)
   (hB:a.B≤b.B) (hJ:a.J≤b.J) (hC:a.C≤b.C) :
   wideGq b≤wideGq a := by
 unfold wideGq
 apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (range_mono (Nat.div_le_div_left hB hp)))
 intro i _
 dsimp only
 have hj:=Nat.mul_le_mul_left (i+1) hJ
 have hc:=Nat.mul_le_mul_left (i+1) hC
 by_cases hb: (i+1)*b.J≤wideCaps.J∧(i+1)*b.C≤wideCaps.C
 · rw [ite_eq_left hb,ite_eq_left ⟨hj.trans hb.1,hc.trans hb.2⟩]
   exact P5_8_6.bmt (Nat.sub_le_sub_left (Nat.mul_le_mul_left (i+1) hB) _)
     (Nat.sub_le_sub_left hj _) (Nat.sub_le_sub_left hc _)
 · rw [ite_eq_right hb]
   exact Nat.zero_le _
def wideCapRow (b j i:ℕ) :ℕ :=
 aMt ⟨7100-(i+1)*b,2287-(i+1)*j,1143⟩
theorem wideCofactorZero (b:ℕ) :
  wideGq ⟨b,0,0⟩ = ∑ i∈range (7100/b),wideCapRow b 0 i:= by
 unfold wideGq
 simp only [wideCaps,Jn.wD,wideCapRow,Nat.mul_zero,Nat.sub_zero,Nat.zero_le,and_self,ite_true]
theorem wideCofactorIndex (b j:ℕ) (hj:0<j) :
    wideGq ⟨b,j,0⟩ = ∑ i∈range (min (7100/b) (2287/j)),wideCapRow b j i:= by
  unfold wideGq
  change (∑ i∈range (7100/b),if (i+1)*j≤2287∧(i+1)*0≤1143
    then wideCapRow b j i else 0)= _
  symm
  calc
    _ = ∑ i∈range (min (7100/b) (2287/j)),(if (i+1)*j≤2287∧(i+1)*0≤1143
        then wideCapRow b j i else 0) := by
      apply sum_congr rfl
      intro i hi
      have hdiv :i+1≤2287/j:=((mem_range.mp hi).trans_le (min_le_right ..))
      rw [ite_eq_left ⟨(Nat.le_div_iff_mul_le hj).mp hdiv,by simp⟩]
    _ = _:= by
      refine sum_subset (range_mono (min_le_left ..)) ?_
      intro i hi hnot
      have hm : ¬ (i+1)*j≤2287:= by
        intro h
        have hdiv :=(Nat.le_div_iff_mul_le hj).mpr h
        exact hnot (mem_range.mpr (lt_min (mem_range.mp hi) hdiv))
      simp [hm]

theorem wideCofactor (a :Jn) (ha :0<a.B) :
  wideGq a = ∑ i∈range (wideCaps.B/a.B),wideLayerCost a (i+1) := by
 unfold wideGq
 apply sum_congr rfl
 intro i hi
 have hb:=(Nat.le_div_iff_mul_le ha).mp (Nat.succ_le_of_lt (mem_range.mp hi))
 simp only [wideLayerCost,dM,powerCaps,hb,true_and]

end
end Koala7000.WiderDonor
