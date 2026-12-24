-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary031

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- DobbyTightHelper71 -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRectPole
open Polynomial
open K1_14 (L Shape)
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open P1 (K I)
open P1_7_1 (groupedPoleMoment poleRows)
open scoped BigOperators Polynomial
open K1_14_1_7 (poleTest_of_local)
private abbrev Slots_dt71 (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :=
  ∀ z : Fin 2, Fin (U z + (if z = side then d else 0) + 1)
private def slotExponent_dt71 {U : Fin 2 → ℕ} {d : ℕ} {side : Fin 2} (k : Slots_dt71 U d side) : Exponent :=
  Finsupp.equivFunOnFinite.symm (fun z => (k z).val)
private theorem read_rect_window_dt71 (F : Type) [Field F] (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :
    ∃ read : Seed F →ₗ[F] (Slots_dt71 U d side → F),
      ∀ g, rectWindow U d side g → read g = 0 → g = 0 := by
  let read : Seed F →ₗ[F] (Slots_dt71 U d side → F) :=
    LinearMap.pi fun k => MvPolynomial.lcoeff F (slotExponent_dt71 k)
  refine ⟨read, ?_⟩
  intro g hg hzero
  apply MvPolynomial.ext
  intro e
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hn
  have he (z : Fin 2) : e z ≤ U z + if z = side then d else 0 :=
    (MvPolynomial.le_degreeOf_of_mem_support z (MvPolynomial.mem_support_iff.mpr hn)).trans (hg z)
  let k : Slots_dt71 U d side := fun z => ⟨e z, Nat.lt_succ_of_le (he z)⟩
  have hz := congrFun hzero k
  change g.coeff (Finsupp.equivFunOnFinite.symm (fun z => e z)) = 0 at hz
  exact hn ((Finsupp.equivFunOnFinite.symm_apply_apply e) ▸ hz)
private theorem slots_card_dt71 (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :
    Fintype.card (Slots_dt71 U d side) =
      (U 0 + 1) * (U 1 + 1) + (U (otherBlock side) + 1) * d := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Fin.prod_univ_two]
  fin_cases side <;> simp [otherBlock] <;> ring
private abbrev ScalarRows_dt71 {h : ℕ} (s : Shape) (U : Fin 2 → ℕ)
    (side : Fin (2*h) → Fin 2) (d : Fin (2*h) → Fin (poleRows s) → ℕ) :=
  Σ t : Fin (2*h), Σ r : Fin (poleRows s), Slots_dt71 U (d t r) (side t)
private theorem scalar_rows_card_le_dt71 {h : ℕ} {F : Type} [Field F] {H : (Polynomial F)}
    {lift : (Polynomial (SeedFrac F))} (G : SimplePoles h H lift) (hG : Balanced G) (s : Shape)
    (U : Fin 2 → ℕ) (d : Fin (2*h) → Fin (poleRows s) → ℕ)
    (hd : ∀ t, (∑ r, d t r) ≤ groupedPoleMoment s.B s.J) :
    Fintype.card (ScalarRows_dt71 s U G.side d) ≤ poleDebit h s U := by
  classical
  simp only [ScalarRows_dt71, Fintype.card_sigma, slots_card_dt71]
  let base := (U 0 + 1) * (U 1 + 1)
  let moment := groupedPoleMoment s.B s.J
  calc
    (∑ t : Fin (2*h), ∑ r : Fin (poleRows s), (base + (U (otherBlock (G.side t)) + 1) * d t r)) ≤
        ∑ t : Fin (2*h), (poleRows s * base + (U (otherBlock (G.side t)) + 1) * moment) := by
      apply Finset.sum_le_sum
      intro t _
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd t)) _
    _ = poleDebit h s U := by
      obtain ⟨e, he⟩ := hG
      simp_rw [he]
      rw [e.sum_comp (fun p => poleRows s * base + (U (otherBlock p.1) + 1) * moment),
        Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [show otherBlock (0 : Fin 2) = 1 by decide,
        show otherBlock (1 : Fin 2) = 0 by decide]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change h * (poleRows s * base + (U 1 + 1) * moment) +
        h * (poleRows s * base + (U 0 + 1) * moment) = poleDebit h s U
      dsimp [base, moment, poleDebit]
      ring
private theorem simple_rank_le_dt71 {F ι : Type} [Field F] [CharP F K1.p] [Fintype ι] {h : ℕ}
    {H : (Polynomial F)} {lift : (Polynomial (SeedFrac F))} (G : SimplePoles h H lift) (hG : Balanced G)
    (s : Shape) (hs : s.B < K1.p) (U : Fin 2 → ℕ) (P : ι → TrueSource F)
    (hP : ∀ k, Shaped s (P k)) (hrect : ∀ k, RectSupport U (P k))
    {n : ℕ} (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest s H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ poleDebit h s U := by
  classical
  have ht (t : Fin (2*h)) := local_tests F s hs U H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
    (G.vanishes t) (G.simple t) (G.b_ne t) (G.centre t)
  choose d hd tests hwindow htest using ht
  have hread (t : Fin (2*h)) (r : Fin (poleRows s)) := read_rect_window_dt71 F U (d t r) (G.side t)
  choose read hread using hread
  let f : (ι → F) →ₗ[F] (ScalarRows_dt71 s U G.side d → F) :=
    LinearMap.pi fun r =>
      ((LinearMap.proj r.2.2).comp (read r.1 r.2.1)).comp
        ((tests r.1 r.2.1).comp (Fintype.linearCombination F P))
  have hker : LinearMap.ker f ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply (hM v).mpr
    apply poleTest_of_local s G
    intro t
    apply htest t _ (shaped_combination hP v)
    intro r
    apply hread t r _ (hwindow t r _ (rect_combination hrect v))
    funext k
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨t, r, k⟩
  have hn := Submodule.finrank_mono hker
  have hr : Module.finrank F (LinearMap.range f) ≤ poleDebit h s U := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi]
    exact scalar_rows_card_le_dt71 G hG s U d hd
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega
theorem pole_bound_dt71 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (hs : s.B < K1.p) (W : ℕ)
    (U : Fin 2 → ℕ) (R : Submodule L Source) (hR : ∀ P ∈ R, RectSupport U P) :
    Module.finrank L (contacted_dt71 h word s W ⊓ R : Submodule L Source) ≤ poleDebit h s U +
      Module.finrank L (complete_dt71 Crt word s W ⊓ R : Submodule L Source) := by
  classical
  obtain ⟨E, hE⟩ := balanced_deformation hpos hchar D Crt
  let A : Submodule L Source := contacted_dt71 h word s W ⊓ R
  let B : Submodule L Source := complete_dt71 Crt word s W ⊓ R
  let _ : Module.Finite L (contacted_dt71 h word s W) := contacted_finite_dt71 h word s W
  let hA : A ≤ contacted_dt71 h word s W := inf_le_left
  let _ : Module.Finite L A := Module.Finite.of_injective
    (Submodule.inclusion hA) (Submodule.inclusion_injective hA)
  let hBA : B ≤ A := inf_le_inf inf_le_left le_rfl
  let _ : Module.Finite L B := Module.Finite.of_injective
    (Submodule.inclusion hBA) (Submodule.inclusion_injective hBA)
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source := fun k => basis k
  have hP (k : Fin d) : Shaped s (P k) := contacted_shaped_dt71 (basis k).property.1
  have hrect (k : Fin d) : RectSupport U (P k) := hR _ (basis k).property.2
  obtain ⟨n, M, hspecial, hg⟩ := K1_14_1_7_4.proof E s (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  let _ : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  let _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (f := embed) (generic_injective.comp Polynomial.C_injective) K1.p
  have hgen := simple_rank_le_dt71 E.genericPoles hE s hs U _
    (fun k => shaped_map embed (hP k)) (fun k => rect_map embed (hrect k)) _ hg
  have hrank := (specialization_rank_le M).trans hgen
  let f := (M.map specialPoint).mulVecLin
  have hf : ∀ v : Fin d → L,
      Fintype.linearCombination L P v = ((basis.equivFun.symm v : A) : Source) := by
    intro v
    rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    symm
    simpa only [map_smul, Submodule.subtype_apply, P] using
      map_sum A.subtype (fun k => v k • basis k) Finset.univ
  have hk (v : LinearMap.ker f) :
      ((basis.equivFun.symm (v : Fin d → L) : A) : Source) ∈ B := by
    have hv := (hspecial v.val).mp (LinearMap.mem_ker.mp v.property)
    rw [hf] at hv
    exact ⟨⟨(basis.equivFun.symm v.val).property.1, hv⟩, (basis.equivFun.symm v.val).property.2⟩
  let g : LinearMap.ker f →ₗ[L] B :=
    LinearMap.codRestrict _ ((A.subtype.comp basis.equivFun.symm.toLinearMap).comp
      (LinearMap.ker f).subtype) hk
  have hginj : Function.Injective g := by
    intro v w hvw
    apply Subtype.ext
    apply basis.equivFun.symm.injective
    apply Subtype.ext
    exact congrArg (fun x : B => (x : Source)) hvw
  have hkd := LinearMap.finrank_le_finrank_of_injective hginj
  have hdf := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdf
  change Module.finrank L (LinearMap.range f) ≤ _ at hrank
  change d ≤ poleDebit h s U + Module.finrank L B
  omega
end KoalaRectPole
end
end
section
noncomputable section
set_option autoImplicit false
namespace KoalaRect
open K1 (I)
open K1_14 (L Shape)
open K1_14_1 (CRTLift PoleData)
open P1_7_1 (groupedPoleMoment poleRows)
theorem rectPole_bound_dt71 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (hs : s.B < K1.p) (W : ℕ)
    (U : Fin 2 → ℕ) :
    Module.finrank L (rectContacted_dt71 h word s W U) ≤
      2*h * poleRows s * area U + h * (U 0 + U 1 + 2) * groupedPoleMoment s.B s.J +
        Module.finrank L (rectComplete_dt71 Crt word s W U) :=
  KoalaRectPole.pole_bound_dt71 hpos hchar Crt word s hs W U (seedSupport U) (fun _ hp => hp)
end KoalaRect
end
end
section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KoalaRect
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Equation Shape shapeSum seedHasse)
open K1_14_1
open K1_14_3 (Surface Parent ProjectedProduct OrderAt)
open P1_7_1 (poleRows nodeRows groupedPoleMoment)
open scoped BigOperators
theorem rectRankFloor_dt71 {h : ℕ} (hpos : 0 < h) (hraw : h ≤ 131082) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ)
    (U : Fin 2 → ℕ) (hbox : U 0 + U 1 ≤ s.U) (hs : s.B < K1.p) (hw : rawWidthCond_dt71 h s W)
    {nodes moment : ℕ} (hnodes : nodeRows s ≤ nodes) (hmoment : groupedPoleMoment s.B s.J ≤ moment) :
    area U * shapeSum s (fun q j => W+1+j-q*(125861)) ≤
      rectDebit h nodes moment U + ∑ t ∈ range (W+1), Module.finrank FX (rectEvaluated_dt71 Crt word s t U) := by
  have hvol := rectAmbient_volume_dt71 h s W U (hraw.trans (by decide)) hbox hw
  have hphys := rectPhysical_bound_dt71 h word s W U
  have hpole := rectPole_bound_dt71 hpos hchar Crt word s hs W U
  have hsum := rectTelescope_dt71 hraw Crt word s W U
  have hm := Nat.mul_le_mul_left (h*(U 0+U 1+2)) hmoment
  have hn := Nat.mul_le_mul_left (area U) hnodes
  rw [show 2*h*poleRows s*area U = 2*h*area U*poleRows s by ring] at hpole
  unfold rectDebit
  omega
theorem rectDivides_dt71 {h : ℕ} (hpos : 0 < h) {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (A : ℕ) (s : Shape) (U : Fin 2 → ℕ) (hsmall : s.m*A < K1.p)
    {qs : Finset Surface} (hgeo : ∀ q ∈ qs, Parent q)
    (hpass : ∀ q ∈ qs, ∀ P ∈ evaluated_dt71 Crt word s (s.m*A-1), P ∈ q.asIdeal)
    {f : Equation} (hprod : ProjectedProduct qs f) {W : ℕ} (hW : W < s.m*A)
    {P : Jet} (hP : P ∈ rectEvaluated_dt71 Crt word s W U) (hn : P ≠ 0) :
    f ^ (rectPower A h s W-P.natDegree) ∣ P.leadingCoeff := by
  have htri := rectEvaluated_le_dt71 Crt word s W U hP
  apply hprod.divides_leading P _ hn
  intro q hq
  apply K1_14_3R_1.proof _ _ _ (hgeo q hq)
  · have hd := Nat.div_le_self (s.m*A-1-W) (2*h)
    unfold rectPower
    omega
  intro a c hac
  change a+c < 1+(s.m*A-1-W)/(2*h) at hac
  have hc := (Nat.le_div_iff_mul_le (by omega : 0 < 2*h)).mp
    (show a+c ≤ (s.m*A-1-W)/(2*h) by omega)
  rw [Nat.mul_comm (a+c), Nat.mul_add] at hc
  have hX : W+2*h*a+2*h*c ≤ s.m*A-1 := by omega
  have ha := P0_10_1.evaluated_shift_dt71 Crt word htri 0 a
  have hb := P0_10_1.evaluated_shift_dt71 Crt word ha 1 c
  exact hpass q hq _ (evaluated_mono_dt71 Crt word rfl rfl rfl le_rfl hX hb)
theorem rectLoss_dt71 {h : ℕ} (hpos : 0 < h) (hraw : h ≤ 131082) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (A : ℕ) (s : Shape)
    (U d : Fin 2 → ℕ) (hA : 0 < s.m*A) (hsmall : s.m*A < K1.p) (hbox : U 0 + U 1 ≤ s.U)
    (hs : s.B < K1.p) (hwidth : s.B*(125861) ≤ s.m*A)
    {nodes moment E : ℕ} (hnodes : nodeRows s ≤ nodes) (hmoment : groupedPoleMoment s.B s.J ≤ moment)
    (he : 0 < E) {qs : Finset Surface} (hgeo : ∀ q ∈ qs, Parent q)
    (hpass : ∀ q ∈ qs, ∀ P ∈ evaluated_dt71 Crt word s (s.m*A-1), P ∈ q.asIdeal)
    {f : Equation} (hf : f ≠ 0) (hE : E ≤ f.natDegree) (hprod : ProjectedProduct qs f)
    (hslots : ∀ r, rectSlots U (axisDegree f) r ≤ rectSlots U d r) :
    rectGain_dt71 A h s E U d ≤ rectDebit h nodes moment U := by
  let top := s.m*A
  have htop : top-1+1 = top := by dsimp [top]; omega
  have hrawWidth : rawWidthCond_dt71 h s (top-1) := by
    intro q hq j _
    rw [htop]
    exact (Nat.mul_le_mul_right _ hq).trans (hwidth.trans (by omega : top ≤ top+j))
  have hfloor := rectRankFloor_dt71 hpos hraw hchar Crt word s (top-1) U hbox hs hrawWidth hnodes hmoment
  rw [htop] at hfloor
  have hcap (W : ℕ) (hW : W ∈ range top) :
      Module.finrank FX (rectEvaluated_dt71 Crt word s W U) ≤ rectCapacity_dt71 A h s E U d W := by
    apply rectCutoff_finrank_le_dt71 _ _ _ _ _ _ _ _ hf hE (by omega) he
    · intro P hP j i hn
      exact evaluated_shape_dt71 Crt word (rectEvaluated_le_dt71 Crt word s W U hP) j i hn
    · intro P hP
      exact rectEvaluated_axis_dt71 Crt word hP
    · intro P hP hn
      exact P0_10_1.leading_bound_dt71 hpos hraw Crt word s W P (rectEvaluated_le_dt71 Crt word s W U hP) hn
    · intro P hP hn
      exact rectDivides_dt71 hpos Crt word A s U hsmall hgeo hpass hprod (mem_range.mp hW) hP hn
    · exact hslots
  have hsum := sum_le_sum (s := range top) hcap
  have htotal := rectCapacity_total_dt71 A h s E U d (by omega) (by omega)
  change (∑ W ∈ range top, rectCapacity_dt71 A h s E U d W) + rectGain_dt71 A h s E U d =
    area U * shapeSum s (fun q j => top+j-q*(125861)) at htotal
  omega
end KoalaRect
end
end
section
noncomputable section
set_option maxHeartbeats 1500000
namespace Lower6960.HelperPrefix
open Polynomial Finset
open K1_14 (Jet Shape Banks FX Seeds Equation)
open K1_14_2 (toJet Ambient)
open K1_14_2_2 (Active dual orderOn mass sectionDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (Surface Parent ProjectedProduct)
open scoped Classical
open P1_7_4_2 (sections)
open K1_14_2_2_3
open K1_14_2_2_3 (shiftedWord specialize_shiftedWord)
theorem not_two_common_dt71 (s : Shape) (h N : ℕ) (hh : 0<h)
    (rows : ℕ→Submodule FX Jet) (G H P : Jet) (g : Irreducible G) (h' : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0<G.natDegree) (hs : 0<H.natDegree)
    (gu : K1_14_2.UsesSeed G) (hu : K1_14_2.UsesSeed H)
    (np : P≠0) (inside : P∈rows (N-1)) (small : s.U<K1.p)
    (pc : ∀ j i,((P.coeff j).coeff i).totalDegree≤s.U)
    (caps : ∀ W<N, ∀ R∈rows W,K1_14_3.RowCaps R s)
    (lead : ∀ W<N, ∀ R∈rows W,R≠0 →
      (R.leadingCoeff.natDegree+R.natDegree)*(125861)≤W+R.natDegree)
    (shift : ∀ W<N,∀ R∈rows W,∀ i a,W+2*h*a≤N-1 → K1_14.seedHasse i a R∈rows (N-1))
    (supply : (∑ W∈range N, Lower6960.PowerLayers.layerCost_dt71 s h N W 2 0 1) <
      ∑ W∈range N,Module.finrank FX (rows W))
    (allG : ∀ Q∈rows (N-1),G∣Q) (allH : ∀ Q∈rows (N-1),H∣Q) : False := by
  let F:=G*H
  have fn : F≠0 := mul_ne_zero g.ne_zero h'.ne_zero
  have ds : 2≤F.natDegree := by dsimp only [F];rw [natDegree_mul g.ne_zero h'.ne_zero];omega
  have du : 1≤K1_14_2_2_2_1.seedDegree F := by
    obtain ⟨j,i,pos⟩:=gu
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    dsimp only [F]
    rw [K1_14_2_2_2_1.seedDegree_mul g.ne_zero h'.ne_zero]
    omega
  have dg : F.natDegree+0≤K1_14_2_2_2_1.jetDegree F := by
    have co : (F.coeff F.natDegree).coeff F.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr fn)
    have := (K1_14_2_2_2_1.jetDegree_le F _).1 le_rfl _ _ co
    omega
  apply Lower6960.PowerLayers.no_common_power_dt71 s h N 2 0 1 rows F fn ds du dg caps lead supply
  intro W hw R hr
  apply product_power cop
  · exact Lower6960.PowerLayers.forced_power hh hw g gs gu np (allG P inside) small pc
      (fun i a ha=>allG _ (shift W hw R hr i a ha))
  · exact Lower6960.PowerLayers.forced_power hh hw h' hs hu np (allH P inside) small pc
      (fun i a ha=>allH _ (shift W hw R hr i a ha))
end Lower6960.HelperPrefix
end
end
end

/- DobbyTightCore71 -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
section
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.FreeSource
open Finset
open K1_14 (Shape FX L shapeSum triangle slots)
open K1_14_1 (PoleData CRTLift evaluated_dt71)
open P1_7 (Bank debit)
open P1_7_5 (kept)
open HelperSource (cutoffCount WidthGuard_dt71)
def rawGain_dt71 (s : Shape) (A h r : ℕ) : ℕ :=
  triangle s.U * shapeSum s (fun q j => cutoffCount s A h r+j-q*(125861))
theorem gain_eq_raw_dt71 (s : Shape) (A h r : ℕ) (hk : 1≤125861) :
    HelperSource.gain_dt71 s A h r (s.J+1) 0 0 = rawGain_dt71 s A h r := by
  unfold HelperSource.gain_dt71 rawGain_dt71 shapeSum
  simp only [mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hjs : j<s.J+1 := Nat.lt_succ_of_le (hj'.trans (min_le_right _ _))
  have hjq : j≤q := hj'.trans (min_le_left _ _)
  have hweight : j≤q*(125861) := hjq.trans (by
    simpa using Nat.mul_le_mul_left q hk)
  have hwidth : s.m*A+j-q*(125861)-2*h*r = cutoffCount s A h r+j-q*(125861) := by
    unfold cutoffCount
    omega
  simp [HelperSource.coordinateGain_dt71, HelperSource.orderCap, Nat.div_eq_of_lt hjs,
    kept, slots, hwidth]
theorem buffered_fit_dt71 (t : Bank) (A h r : ℕ) (width : WidthGuard_dt71 t A h r) :
    (cutoffCount t.shape A h r-1)+2*h*r < t.shape.m*A := by
  change t.shape.B * (125861) < t.shape.m*A-2*h*r at width
  unfold cutoffCount
  omega
theorem nonzero_row_dt71 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (t : Bank) (A r : ℕ) (hh : 0<h) (hk : h≤131082) (checked : P3_7_1.BankOK t)
    (width : WidthGuard_dt71 t A h r) (positive : debit h t < rawGain_dt71 t.shape A h r) :
    ∃ P ∈ evaluated_dt71 Crt word t.shape (cutoffCount t.shape A h r-1), P≠0 := by
  let N := cutoffCount t.shape A h r
  have hw : t.shape.B*(125861)<N := width
  have hs : N-1+1=N := by omega
  have floor := HelperSource.crt_rank_floor_dt71 Crt word t hh hk checked.nodes checked.moment.1
    checked.moment.2 (N-1) (by
      intro q hq j _
      rw [hs]
      exact (Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j)))
  unfold K1_14_1.rawVolumeAt_dt71 at floor
  rw [hs] at floor
  have hf : rawGain_dt71 t.shape A h r ≤ debit h t +
      ∑ W ∈ range N, Module.finrank FX (evaluated_dt71 Crt word t.shape W) := floor
  exact HelperSource.nonzero_of_supply_dt71 Crt word t.shape N (by omega)
end Lower6960.FreeSource
end
end
section
noncomputable section
namespace Research6966.FarSourceArithmetic
open Finset
open K1_14 (Shape slots)
open K1_14_4 (shapeSum_swap)
open Lower6960.HelperSource (phaseLayer_dt71 compressedPhase_dt71 column_eq_dt71 gain_eq_compressed_dt71 surplus_dt71 WidthGuard_dt71)
open HelperWindowPrefix (volume volume_eq_shapeSum)
open HelperWindowGrouping (sumCount sumCount_eq)
set_option maxHeartbeats 1000000
def fastLayer_dt71 (s : Shape) (A h r d c v δ i : ℕ) : ℕ :=
  let j := (i+δ)*d
  let used := (i+δ)*c
  let step := 125861
  if j≤s.J ∧ used+j≤s.B then
    slots s.U ((i+δ)*v)*
      volume (s.m*A-2*h*(r+i)-(step-1)*j) (s.B-used-j) (s.J-j) step
  else 0
theorem fastLayer_eq_dt71 (s : Shape) (A h r d c v δ i : ℕ) (narrow : s.J<125861) :
    fastLayer_dt71 s A h r d c v δ i = phaseLayer_dt71 s A h r d c v δ i := by
  unfold fastLayer_dt71 phaseLayer_dt71
  dsimp only
  rw [P1_7_1_3.evaluate_eq]
  simp_rw [column_eq_dt71]
  let j := (i+δ)*d
  let used := (i+δ)*c
  let step := 125861
  let stop := s.m*A-2*h*(r+i)-(step-1)*j
  let B := s.B-used-j
  let J := s.J-j
  let box : Shape := ⟨s.m,B,J,s.U⟩
  change (if j≤s.J ∧ used+j≤s.B then slots s.U ((i+δ)*v)*volume stop B J step else 0) =
    slots s.U ((i+δ)*v)*
      ∑ a ∈ range (s.J+1-j), ∑ q ∈ Ico (j+a) (s.B+1-used),
        (s.m*A+(j+a)-q*step-2*h*(r+i))
  by_cases room : j≤s.J ∧ used+j≤s.B
  · rw [ite_eq_left room]
    have nw : box.J<step := (Nat.sub_le _ _).trans_lt narrow
    rw [show volume stop B J step = _ from volume_eq_shapeSum box stop step nw,
      ← shapeSum_swap box, show s.J+1-j=J+1 by dsimp only [J];omega]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    have lengths : s.B+1-used-(j+a)=B+1-a := by dsimp only [B];omega
    rw [lengths]
    apply sum_congr rfl
    intro t _
    have pos : 1≤step := (Nat.zero_le _).trans_lt narrow
    have fixed : (step-1)*j+j=j*step := by
      have eq := congrArg (·*j) (Nat.sub_add_cancel pos : step-1+1=step)
      rwa [Nat.add_mul,Nat.one_mul,Nat.mul_comm step j] at eq
    have pays : a≤(a+t)*step := by
      exact (Nat.le_add_right a t).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a+t) pos)
    have product : (j+a+t)*step=j*step+(a+t)*step := by
      rw [Nat.add_assoc,Nat.add_mul]
    change stop+a-step*(a+t) = s.m*A+(j+a)-(j+a+t)*step-2*h*(r+i)
    rw [Nat.mul_comm step (a+t), product]
    dsimp only [stop]
    omega
  · rw [ite_eq_right room]
    symm
    apply mul_eq_zero.mpr
    right
    by_cases enough : j≤s.J
    · have large : s.B+1-used≤j := by omega
      apply sum_eq_zero
      intro a _
      rw [sum_Ico_eq_sum_range, show s.B+1-used-(j+a)=0 by omega, range_zero, sum_empty]
    · rw [show s.J+1-j=0 by omega,range_zero,sum_empty]
def fastPhase_dt71 (s : Shape) (A h r d c v δ : ℕ) : ℕ :=
  sumCount (fastLayer_dt71 s A h r d c v δ) (s.J/d+1)
theorem fastPhase_eq_dt71 (s : Shape) (A h r d c v δ : ℕ) (narrow : s.J<125861) :
    fastPhase_dt71 s A h r d c v δ = compressedPhase_dt71 s A h r d c v δ := by
  unfold fastPhase_dt71 compressedPhase_dt71
  rw [sumCount_eq,P1_7_1_3.evaluate_eq]
  exact sum_congr rfl (fun i _=>fastLayer_eq_dt71 s A h r d c v δ i narrow)
end Research6966.FarSourceArithmetic
end
end
section
noncomputable section
namespace KoalaRectAxes
open KoalaRect (area rectDebit rectGain_dt71 rectSlots)
open K1_14 (Shape)
theorem gain_swap_dt71 (A h : ℕ) (s : Shape) (E : ℕ) (u d : Fin 2 → ℕ) :
    rectGain_dt71 A h s E (swap u) (swap d) = rectGain_dt71 A h s E u d := by
  simp only [rectGain_dt71, slots_swap]
end KoalaRectAxes
end
end
section
noncomputable section
namespace Lower6960.PrefixRows
open Polynomial Finset
open K1 (I K)
open K1_14 (Shape Jet FX Seeds Equation L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated_dt71 nodeL)
open K1_14_2 (Ambient toJet UsesSeed jetMarkHom)
open Lower6960.DifferentialContact (Native native_strip native_power weaken)
open Lower6960.HelperPrefix (one_helper timesShape)
open K1_14_2_2_3 (shiftedWord shift_word)
open K1_14_2_2_2_1 (divisor_caps)
open scoped Classical
theorem contact_of_crt_dt71 {h agreement W reserve : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (P : Jet)
    (inside : P ∈ evaluated_dt71 Crt word s W) (width : W + 2*h*reserve < s.m*agreement)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (z : K) (S : (Polynomial K)) (residues : MarkResidues D z S)
    (degree : (liftPoly S).natDegree ≤ 125861+2*h)
    (hits : Finset I) (many : agreement ≤ hits.card)
    (agree : ∀ i ∈ hits, (liftPoly S).eval (nodeL i) = word i) :
    Native (RingHom.ker (jetMarkHom z S)) (reserve+1) P := by
  intro w hw
  have shift : K1_14_3.SeedShift h (evaluated_dt71 Crt word) s :=
    fun _ _ hin i r => P0_10_1.evaluated_shift_dt71 Crt word hin i r
  have mem := shift_word shift inside w
  have fit : W+2*h*w.length<s.m*agreement :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : w.length≤reserve)) _) width
  apply RingHom.mem_ker.mpr
  rw [K1_14_2.eval_toJet]
  exact P0_10_1.contact_vanish_dt71 Crt word noPole z S residues degree hits many agree _ _ fit _ mem
end Lower6960.PrefixRows
end
end
end

/- DobbyTightRanks71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Lower6960.HelperSource
open Finset
open K1_14 (Shape shapeSum)
open P1_7 (Bank debit)
theorem debit_mono_dt71 (t : Bank) {h H : ℕ} (le : h ≤ H) :
    debit h t ≤ debit H t := by
  unfold debit
  apply Nat.add_le_add le_rfl
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 le))
theorem gain_anti_dt71 (s : Shape) (A r d c v : ℕ) {h H : ℕ} (le : h ≤ H) :
    gain_dt71 s A H r d c v ≤ gain_dt71 s A h r d c v := by
  simp only [gain_dt71, shapeSum, coordinateGain_dt71]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.mul_le_mul_right (r+i) (Nat.mul_le_mul_left 2 le)) _)
theorem width_down_dt71 (t : Bank) (A r : ℕ) {h H : ℕ} (le : h ≤ H)
    (hw : WidthGuard_dt71 t A H r) : WidthGuard_dt71 t A h r := by
  unfold WidthGuard_dt71 cutoffCount at hw ⊢
  exact hw.trans_le (Nat.sub_le_sub_left (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 le)) _)
theorem positive_down_dt71 (t : Bank) (A r d c v : ℕ) {h H : ℕ} (le : h ≤ H)
    (hp : 0 < surplus_dt71 t A H r d c v) : debit h t < gain_dt71 t.shape A h r d c v := by
  have ht : debit H t < gain_dt71 t.shape A H r d c v := by
    unfold surplus_dt71 at hp
    omega
  exact lt_of_le_of_lt (debit_mono_dt71 t le)
    (ht.trans_le (gain_anti_dt71 t.shape A r d c v le))
end Lower6960.HelperSource
end
namespace KDobbyTight.Template
open KShort
open Lower6960
def widths (rect : Fin 4) (i : Fin 17) : ℕ :=
  (([
    [28613, 33026, 32457, 37874, 40793, 62749, 61484, 152444, 231672, 354094, 358837, 764547, 1229465, 125056, 156112, 189509, 71065],
    [23539, 27162, 26666, 31079, 33429, 51264, 50365, 124776, 191006, 289617, 293756, 626816, 1011877, 102894, 128456, 156044, 58535],
    [10334, 11849, 11804, 11856, 13248, 16213, 19230, 25129, 31126, 43308, 36450, 47531, 72250, 49464, 60718, 107543, 41815],
    [12128, 13848, 13886, 13571, 15287, 18631, 22105, 29804, 29817, 34670, 41774, 59591, 69072, 62294, 76296, 89185, 45892]] : List (List ℕ)).getD rect.val []).getD i.val 0
inductive Choice
  | prior
  | r0
  | r1
  | r2
  | r3
  | r4
  | r5
  | r6
  | r7
  | r8
  | r9
  | r10
  | r11
  | r12
  | r13
  | r14
  | r15
  | r16
  | r17
  | r18
  | r19
  | r20
  | r21
  | r22
  | r23
  | r24
  | r25
  | r26
  | r27
  | r28
  | r29
  | r30
  | r31
  | r32
  | r33
def pick (rect : Fin 4) (i : Fin 17) : Choice :=
  let v : List Choice := if rect.val = 2 then
    [.r0, .r1, .r2, .r3, .r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15, .r16]
  else
    [.r17, .r18, .r19, .r20, .r21, .r22, .r23, .r24, .r25, .r26, .r27, .r28, .r29, .r30, .r31, .r32, .r33]
  v.getD i.val .prior
def choose (r : Choice) (rect : Fin 4) (i : Fin 17) (w : ℕ) : P1_7.Bank :=
  match r with
  | .prior =>
    let b := RescueSource.bank 2 i
    { b with shape := { b.shape with U := w } }
  | .r0 => Row0.bank w
  | .r1 => Row1.bank w
  | .r2 => Row2.bank w
  | .r3 => Row3.bank w
  | .r4 => Row4.bank w
  | .r5 => Row5.bank w
  | .r6 => Row6.bank w
  | .r7 => Row7.bank w
  | .r8 => Row8.bank w
  | .r9 => Row9.bank w
  | .r10 => Row10.bank w
  | .r11 => Row11.bank w
  | .r12 => Row12.bank w
  | .r13 => Row13.bank w
  | .r14 => Row14.bank w
  | .r15 => Row15.bank w
  | .r16 => Row16.bank w
  | .r17 => Row17.bank w
  | .r18 => Row18.bank w
  | .r19 => Row19.bank w
  | .r20 => Row20.bank w
  | .r21 => Row21.bank w
  | .r22 => Row22.bank w
  | .r23 => Row23.bank w
  | .r24 => Row24.bank w
  | .r25 => Row25.bank w
  | .r26 => Row26.bank w
  | .r27 => Row27.bank w
  | .r28 => Row28.bank w
  | .r29 => Row29.bank w
  | .r30 => Row30.bank w
  | .r31 => Row31.bank w
  | .r32 => Row32.bank w
  | .r33 => Row33.bank w
def bank (rect : Fin 4) (i : Fin 17) : P1_7.Bank :=
  choose (pick rect i) rect i (widths rect i)
def reserve (i : Fin 17) := ([0, 1, 1, 1, 2, 4, 6, 10, 9, 12, 16, 25, 29, 26, 34, 42, 1] : List ℕ).getD i.val 0
open P1_7_1_3 (blockEstimate block_append momentEstimate)
namespace Row100
def bank (w : ℕ) : P1_7.Bank := ⟨⟨65,90,20,w⟩,8982364160,2008779⟩
private theorem b0 : blockEstimate 90 20 20 110 = 2008779 := by decide +kernel
private theorem receipt : momentEstimate 90 20 = 2008779 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=65) (B:=90) (J:=20) (N:=8982364160) (M:=2008779)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row100
namespace Row101
def bank (w : ℕ) : P1_7.Bank := ⟨⟨76,106,24,w⟩,14483456000,3866923⟩
private theorem b0 : blockEstimate 106 24 24 130 = 3866923 := by decide +kernel
private theorem receipt : momentEstimate 106 24 = 3866923 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=76) (B:=106) (J:=24) (N:=14483456000) (M:=3866923)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row101
namespace Row102
def bank (w : ℕ) : P1_7.Bank := ⟨⟨90,125,28,w⟩,23574347776,7333362⟩
private theorem b0 : blockEstimate 125 28 28 153 = 7333362 := by decide +kernel
private theorem receipt : momentEstimate 125 28 = 7333362 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=90) (B:=125) (J:=28) (N:=23574347776) (M:=7333362)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row102
namespace Row104
def bank (w : ℕ) : P1_7.Bank := ⟨⟨108,150,34,w⟩,40746352640,15177896⟩
private theorem b0 : blockEstimate 150 34 34 184 = 15177896 := by decide +kernel
private theorem receipt : momentEstimate 150 34 = 15177896 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=108) (B:=150) (J:=34) (N:=40746352640) (M:=15177896)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row104
namespace Row105
def bank (w : ℕ) : P1_7.Bank := ⟨⟨125,174,39,w⟩,62400757760,27047773⟩
private theorem b0 : blockEstimate 174 39 39 213 = 27047773 := by decide +kernel
private theorem receipt : momentEstimate 174 39 = 27047773 := b0
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=125) (B:=174) (J:=39) (N:=62400757760) (M:=27047773)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row105
namespace Row107
def bank (w : ℕ) : P1_7.Bank := ⟨⟨180,250,57,w⟩,186291322880,115121986⟩
private theorem b0 : blockEstimate 250 57 57 153 = 64867200 := by decide +kernel
private theorem b1 : blockEstimate 250 57 210 154 = 50254786 := by decide +kernel
private theorem b2 : blockEstimate 250 57 57 307 = 115121986 := block_append b0 b1 rfl rfl rfl
private theorem receipt : momentEstimate 250 57 = 115121986 := b2
theorem rank (w : ℕ) : P3_7_1.BankOK (bank w) :=
  P3_7_1.checked (bank w) (m:=180) (B:=250) (J:=57) (N:=186291322880) (M:=115121986)
    rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) receipt
end Row107
def freeWidth (i : Fin 17) : ℕ := ([770, 857, 905, 1622, 1117, 1340, 1843, 3523, 1879, 2264, 5700, 2511, 4386, 50934, 271272, 2956, 13183] : List ℕ).getD i.val 0
def defaultBank (i : Fin 17) : P1_7.Bank :=
  let b := FreeSource.bank i
  { b with shape := { b.shape with U := freeWidth i } }
theorem defaultRank (i : Fin 17) : P3_7_1.BankOK (defaultBank i) := by
  have ok := (FreeSource.checked i).debit_ok
  exact ⟨ok.nodes, ok.moment⟩
def freeBank (i : Fin 17) : P1_7.Bank :=
  let w := freeWidth i
  match i.val with
  | 0 => Row100.bank w
  | 1 => Row101.bank w
  | 2 => Row102.bank w
  | 4 => Row104.bank w
  | 5 => Row105.bank w
  | 7 => Row107.bank w
  | _ => defaultBank i
theorem freeRank (i : Fin 17) : P3_7_1.BankOK (freeBank i) := by
  fin_cases i
  · exact Row100.rank (freeWidth 0)
  · exact Row101.rank (freeWidth 1)
  · exact Row102.rank (freeWidth 2)
  · exact defaultRank 3
  · exact Row104.rank (freeWidth 4)
  · exact Row105.rank (freeWidth 5)
  · exact defaultRank 6
  · exact Row107.rank (freeWidth 7)
  · exact defaultRank 8
  · exact defaultRank 9
  · exact defaultRank 10
  · exact defaultRank 11
  · exact defaultRank 12
  · exact defaultRank 13
  · exact defaultRank 14
  · exact defaultRank 15
  · exact defaultRank 16
def odeExcess (rect : Fin 4) : ℕ := if rect.val = 2 then 0 else if rect.val = 3 then 2 else 1
def odeSeed (rect : Fin 4) : ℕ := if rect.val = 2 then 22 else if rect.val = 1 then 5 else 1
def odeJetCap (rect : Fin 4) : ℕ := if rect.val = 2 then 1 else if rect.val = 3 then 7 else 2
def odeSeedCap (rect : Fin 4) : ℕ := if rect.val = 2 then 85 else if rect.val = 0 then 4 else 78
theorem rank (rect : Fin 4) (i : Fin 17) : P3_7_1.BankOK (bank rect i) := by
  unfold bank
  generalize pick rect i = x
  cases x with
  | prior =>
    have ok := (RescueSource.checked 2 i).bank_ok
    exact ⟨ok.nodes, ok.moment⟩
  | r0 => exact Row0.rank (widths rect i)
  | r1 => exact Row1.rank (widths rect i)
  | r2 => exact Row2.rank (widths rect i)
  | r3 => exact Row3.rank (widths rect i)
  | r4 => exact Row4.rank (widths rect i)
  | r5 => exact Row5.rank (widths rect i)
  | r6 => exact Row6.rank (widths rect i)
  | r7 => exact Row7.rank (widths rect i)
  | r8 => exact Row8.rank (widths rect i)
  | r9 => exact Row9.rank (widths rect i)
  | r10 => exact Row10.rank (widths rect i)
  | r11 => exact Row11.rank (widths rect i)
  | r12 => exact Row12.rank (widths rect i)
  | r13 => exact Row13.rank (widths rect i)
  | r14 => exact Row14.rank (widths rect i)
  | r15 => exact Row15.rank (widths rect i)
  | r16 => exact Row16.rank (widths rect i)
  | r17 => exact Row17.rank (widths rect i)
  | r18 => exact Row18.rank (widths rect i)
  | r19 => exact Row19.rank (widths rect i)
  | r20 => exact Row20.rank (widths rect i)
  | r21 => exact Row21.rank (widths rect i)
  | r22 => exact Row22.rank (widths rect i)
  | r23 => exact Row23.rank (widths rect i)
  | r24 => exact Row24.rank (widths rect i)
  | r25 => exact Row25.rank (widths rect i)
  | r26 => exact Row26.rank (widths rect i)
  | r27 => exact Row27.rank (widths rect i)
  | r28 => exact Row28.rank (widths rect i)
  | r29 => exact Row29.rank (widths rect i)
  | r30 => exact Row30.rank (widths rect i)
  | r31 => exact Row31.rank (widths rect i)
  | r32 => exact Row32.rank (widths rect i)
  | r33 => exact Row33.rank (widths rect i)
end KDobbyTight.Template
namespace KDobbyTight
open Lower6960
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
def adjust (t : P1_7.Bank) (a : ℕ × ℕ) : P1_7.Bank :=
  ⟨{t.shape with m := a.1}, a.2, t.poleMoment⟩
theorem adjust_ok {t : P1_7.Bank} (h : P3_7_1.BankOK t) (a : ℕ × ℕ)
    (hl : 2*t.shape.J ≤ a.1) (hu : a.1+t.shape.J ≤ t.shape.B+1)
    (hn : 262144 * P1_7_1_2.sixPerNode (a.1-2*t.shape.J) t.shape.J = 6*a.2) :
    P3_7_1.BankOK (adjust t a) := by
  have he := P1_7_1_2.six_nodeRows (adjust t a).shape hl hu
  change 6 * _ = 262144 * P1_7_1_2.sixPerNode (a.1-2*t.shape.J) t.shape.J at he
  rw [hn] at he
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) he,h.moment⟩
abbrev reserve := Template.reserve
def freeReserve (i : Fin 17) : ℕ :=
  ([0, 1, 2, 9, 4, 6, 10, 16, 13, 10, 16, 21, 32, 65, 109, 10, 109] : List ℕ).getD i.val 0
abbrev odeSeed := Template.odeSeed
abbrev odeSeedCap := Template.odeSeedCap
abbrev odeJetCap := Template.odeJetCap
abbrev odeExcess := Template.odeExcess
def freeTerms (i : Fin 17) : ℕ × ℕ :=
  ([(65, 8982364160), (65, 8982364160), (65, 8982364160), (125, 62400757760), (90, 23574347776), (108, 40746352640), (125, 62400757760), (157, 120884822016), (213, 305944068096), (177, 174736801792), (249, 485738414080), (343, 1268100628480), (343, 1268100628480), (467, 3204672126976), (745, 12958664228864), (108, 40746352640), (1005, 31733694857216)] : List (ℕ × ℕ)).getD i.val (0,0)
def resize (t : P1_7.Bank) (u : ℕ) : P1_7.Bank :=
  { t with shape := { t.shape with U := u } }
theorem resize_ok {t : P1_7.Bank} (h : P3_7_1.BankOK t) (u : ℕ) :
    P3_7_1.BankOK (resize t u) := ⟨h.nodes,h.moment⟩
def sourceIndex (i : Fin 17) : Fin 17 :=
  ([0, 0, 0, 5, 2, 4, 5, 6, 8, 9, 10, 12, 12, 13, 14, 4, 16] : List (Fin 17)).getD i.val 0
def activeWidth (i : Fin 17) : ℕ :=
  ([445, 548, 715, 1532, 867, 1078, 1860, 3808, 1629, 1362, 1904, 2344, 3891, 38988, 125922, 3246, 12901] : List ℕ).getD i.val 0
def freeBank (i : Fin 17) :=
  resize (adjust (Template.freeBank (sourceIndex i)) (freeTerms i)) (activeWidth i)
def free (i : Fin 17) : Research6966.FarSourceArithmetic.Request :=
  ⟨freeBank i, freeReserve i, (freeBank i).shape.J+1, 0, 0⟩
theorem freeRank (i : Fin 17) : P3_7_1.BankOK (freeBank i) := by
  apply resize_ok
  apply adjust_ok (Template.freeRank (sourceIndex i)) <;> fin_cases i <;> decide +kernel
def rescueTerms (j : Fin 4) (i : Fin 17) : ℕ × ℕ :=
  (([[(450, 2705710120960), (511, 3959007739904), (523, 4253635051520), (458, 2862590459904), (534, 4543495536640), (588, 6087984021504), (756, 12872122368000), (813, 16007207321600), (721, 11024366567424), (846, 18044378677248), (1036, 33071853731840), (1404, 82056923054080), (1556, 110930549014528), (2662, 557384606154752), (3199, 966753748254720), (3596, 1370957133119488), (2778, 634483343360000)], [(450, 2705710120960), (511, 3959007739904), (523, 4253635051520), (458, 2862590459904), (534, 4543495536640), (588, 6087984021504), (756, 12872122368000), (813, 16007207321600), (721, 11024366567424), (846, 18044378677248), (1036, 33071853731840), (1404, 82056923054080), (1556, 110930549014528), (2662, 557384606154752), (3199, 966753748254720), (3596, 1370957133119488), (2778, 634483343360000)], [(758, 12727188193280), (869, 19157329379328), (917, 22512637837312), (974, 27007390318592), (1009, 30009037422592), (1234, 54832168435712), (1468, 92306412929024), (1940, 212968882831360), (1367, 74443492687872), (1567, 112120240275456), (2232, 323616732086272), (3618, 1379679216599040), (3059, 833320677539840), (4138, 2065629234069504), (4756, 3135360715980800), (4105, 2010860717604864), (5250, 4239793135026176)], [(450, 2705710120960), (511, 3959007739904), (523, 4253635051520), (458, 2862590459904), (534, 4543495536640), (588, 6087984021504), (756, 12872122368000), (813, 16007207321600), (721, 11024366567424), (846, 18044378677248), (1036, 33071853731840), (1404, 82056923054080), (1556, 110930549014528), (2662, 557384606154752), (3199, 966753748254720), (3596, 1370957133119488), (2778, 634483343360000)]] : List (List (ℕ × ℕ))).getD j.val []).getD i.val (0,0)
def bank (j : Fin 4) (i : Fin 17) := adjust (Template.bank j i) (rescueTerms j i)
def rescue (j : Fin 4) (i : Fin 17) : Research6966.FarSourceArithmetic.Request :=
  ⟨bank j i, reserve i, 1, odeExcess j, odeSeed j⟩
theorem rank (j : Fin 4) (i : Fin 17) : P3_7_1.BankOK (bank j i) := by
  apply adjust_ok (Template.rank j i) <;> fin_cases j <;> fin_cases i <;> decide +kernel
def helperBank := resize (adjust HelperSource.helperBank (292, 765335961600)) 4942
def helper (test : HelperSource.HelperTest) : Research6966.FarSourceArithmetic.Request :=
  ⟨helperBank, 10, test.slope, test.excess, test.seed⟩
theorem helperRank : P3_7_1.BankOK helperBank := by
  apply resize_ok
  apply adjust_ok HelperSource.helper_bank_checked <;> decide +kernel
end KDobbyTight
end
