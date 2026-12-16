import ProximityPrize.SubmissionLower.Link14Dimension
import ProximityPrize.SubmissionLower.Solve13Paid

/-! Compare ordinary geometric degree with the precise native filtration.
A factor three per dimension is sufficient for continuations. It accounts
for the smallest index slope, attained at index degree three. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Link14
noncomputable section
open Finset
open P1 (K)
open Join03 (Word Messages)
open Part19 (Messages6979)
open Part23 (Upper delta four five imageSlice sliceRank)
open Proof04 (up chartSlices)
open K1_13 (Geom Row extend atJet TrueWeightLE)
open K1_13_6 (GenericField GeoJets separant)
open K1_13_6_3 (CoeffIdeal dimension freshImage markPoint)
open MvPolynomial (affineDegree affineHilbertFunction)
open Solve14 (graph openCoord point)
open scoped Classical BigOperators

variable {b j d:ℕ} {hb:2 ≤ b} {hj:3 ≤ j} {P:Ideal Five}
  {«Z» :Ideal GeoJets} {A:CoeffIdeal} {F:Row 4} {B:ℝ}
  {w:Word} {s:Messages} {L:Finset K}

theorem old_rank (P:Ideal Five) (hb:2 ≤ b) (hj:3 ≤ j) (n:ℕ) :
    sliceRank (P.comap up) (four.box GenericField (n • (![1,3]:Part23.Caps 2))) ≤
      Part23.H (chartSlices GenericField hb hj) P (3*n):=by
  let J:=P.comap up
  let U:=four.box GenericField (n • (![1,3]:Part23.Caps 2))
  let V:= (chartSlices GenericField hb hj).space (3*n)
  let r:= (Ideal.Quotient.mkₐ GenericField P).comp
    (MvPolynomial.rename (Fin.castSucc:Fin 4 → Fin 5))
  let g:=Ideal.Quotient.liftₐ J r (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have h (x:Join03.Jets) (hx:x ∈ U):up x ∈ V:=by
    have ht:MvPolynomial.weightedTotalDegree 1 x ≤ n * 1:=four.mem_box.mp hx 0
    have hi:MvPolynomial.weightedTotalDegree Fin.val x ≤ n * 3:=four.mem_box.mp hx 1
    apply five.mem_box.mpr
    intro i
    simp only [Part23.Weights.degrees,Pi.smul_apply,nsmul_eq_mul]
    fin_cases i
    · rw [Proof04.wt_up]
      exact ht.trans ((Nat.mul_one n).le.trans ((show n ≤ 3*n by omega).trans
        (Nat.le_mul_of_pos_right _ (show 0 < b-1 by omega))))
    · rw [Proof04.wt_up]
      exact hi.trans ((Nat.mul_comm n 3).le.trans
        (Nat.le_mul_of_pos_right _ (show 0 < j-2 by omega)))
    · change MvPolynomial.weightedTotalDegree (Pi.single (Fin.last 4) 1) (up x) ≤ _
      rw [MvPolynomial.weightedTotalDegree_piSingle,Proof04.deg_up]
      exact Nat.zero_le _
  have on: ∀ x ∈ imageSlice J U,g x ∈ imageSlice P V:=by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨up x,h x hx,rfl⟩
  let t:imageSlice J U →ₗ[GenericField] imageSlice P V:=
    (g.toLinearMap.comp (imageSlice J U).subtype).codRestrict _ (fun x => on _ x.property)
  have inj:Function.Injective t:=by
    apply (injective_iff_map_eq_zero t).mpr
    rintro ⟨v,hv⟩ hv0
    obtain ⟨z,hz,rfl⟩:=hv
    have e:Ideal.Quotient.mk P (up z) = 0:=congrArg Subtype.val hv0
    have ez:up z ∈ P:=Ideal.Quotient.eq_zero_iff_mem.mp e
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
      (show z ∈ J from ez))
  letI:Module.Finite GenericField V:= (chartSlices GenericField hb hj).finite _
  exact LinearMap.finrank_le_finrank_of_injective (f:=t) inj

theorem degree_bound (hu:Upper (chartSlices GenericField hb hj) P d B)
    («over» :P.comap up ≤ «Z».comap Part26.extendJets)
    (hd:dimension «Z» = d) (small:d = 1 ∨ d = 2) :
    (affineDegree «Z» :ℝ) ≤ 3^d * delta (chartSlices GenericField hb hj) P d:=by
  let V:=chartSlices GenericField hb hj
  have hz: (0:ℝ) ≤ affineDegree «Z» :=by exact_mod_cast MvPolynomial.affineDegree_nonneg «Z»
  obtain ⟨c,hc⟩:=Solve13.shifted_degree hd small
  rw [mul_comm,← div_le_iff₀ (by positivity: (0:ℝ) < 3^d)]
  apply hu.at_delta
  refine ⟨by positivity,3*c+2,?_⟩
  intro n
  let m:= (n+2)/3
  have hmn:n ≤ 3*m:=by unfold m; omega
  have up' :affineHilbertFunction «Z» (m+c) ≤ Part23.H V P (n+(3*c+2)):=
    ((Solve13.rank_comparison (Nat.succ_pos 0) (le_refl 3) «over» (m+c)).trans
      (old_rank P hb hj (m+c))).trans (Part23.H_mono V P (by unfold m; omega))
  have raw: (affineDegree «Z» :ℝ) * (m:ℝ)^d ≤
      (d.factorial:ℝ) * Part23.H V P (n+(3*c+2)):=by
    exact_mod_cast (hc m).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr up') (Nat.cast_nonneg _))
  refine le_trans ?_ raw
  calc
    _ ≤ (affineDegree «Z» :ℝ) / 3^d * (3*(m:ℝ))^d:=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmn) d)
        (by positivity)
    _ = _:=by rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

def rate (d:ℕ):ℝ:= (if d = 1 then 2 else 267342) * 3^d

theorem Model.count (h:Model F A) (hm:Messages6979 w L s)
    (hu:Upper (chartSlices GenericField hb hj) P d B)
    («over» :P.comap up ≤ shadow A) (hd:dimension A = d) (small:d = 1 ∨ d = 2)
    (marks: ∀ a ∈ L,markPoint s a ∈ MvPolynomial.zeroLocus Geom A) :
    (L.card:ℝ) ≤ rate d * delta (chartSlices GenericField hb hj) P d:=by
  have img:Solve13.Image F A d:= ⟨h.prime,h.ext,h.bir,hd,h.dim.trans hd,h.row,h.reg⟩
  have cost:=Solve13.image_cost hm img small marks
  unfold rate
  rw [mul_assoc]
  exact cost.trans (mul_le_mul_of_nonneg_left
    (degree_bound («Z» :=freshImage A) hu «over» img.geo small) (by split <;> norm_num))

theorem point_contract (s:Messages) (a:K) :
    (point s a).comap up = Part26.nativeMark (extend (s a)):=by
  let T:=extend (s a)
  have eq: (Koala6978.Jet4.evalGeneric5 T).comp up =
      MvPolynomial.eval (Part26.nativePoint T):=by
    apply MvPolynomial.ringHom_ext <;> intro i <;>
      simp [Koala6978.Jet4.evalGeneric5,up,Koala6978.Jet4.jetPoint5,Part26.nativePoint,K1_13.jet]
  unfold Solve14.point Proof04.mark5 Part26.nativeMark
  rw [RingHom.comap_ker,eq]

theorem regular_sep {a:K} (ho:openCoord F ∉ point s a) :
    atJet (separant F) (extend (s a)) ≠ 0:=by
  intro h
  apply ho
  rw [slope_lift]
  exact Ideal.mul_mem_left _ _ ((Solve14.lifted_mem _ _ _).mpr h)

theorem stable_count (hm:Messages6979 w L s)
    (hu:Upper (chartSlices GenericField hb hj) P d B)
    (hp:P.IsPrime) (hg:graph F ≤ P) (ho:openCoord F ∉ P)
    (st:Solve14.Stable (Solve14.vector F) P) (hx:Solve14.testRow F 0 ∈ P)
    (light:TrueWeightLE F 30839604) (minP:MinimalTail F P)
    (hd:dimension P = d) (small:d = 1 ∨ d = 2)
    (inc: ∀ a ∈ L,P ≤ point s a) (reg: ∀ a ∈ L,openCoord F ∉ point s a) :
    (L.card:ℝ) ≤ rate d * delta (chartSlices GenericField hb hj) P d:=by
  obtain ⟨A,m,_,ctr,dim,all⟩:=stable_model hp hg ho st hx light minP
  refine m.count hm hu ctr.le (dim.symm.trans hd) small ?_
  intro a ha
  exact all (extend (s a)) (by rw [extend,Polynomial.natDegree_map]; exact Solve13.short hm a ha)
    ((Ideal.comap_mono (inc _ ha)).trans_eq (point_contract _ _)) (regular_sep (reg a ha))


end
end Koala6979.Link14
