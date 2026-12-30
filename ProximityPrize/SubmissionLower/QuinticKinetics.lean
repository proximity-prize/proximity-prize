import ProximityPrize.SubmissionLower.SectionScaled
import ProximityPrize.SubmissionLower.SectionPaid
import ProximityPrize.SubmissionLower.SectionWeights
import ProximityPrize.SubmissionLower.SectionDiscount
import ProximityPrize.SubmissionLower.SectionScaleBox
import ProximityPrize.SubmissionLower.CardRank
import ProximityPrize.SubmissionLower.Sky031
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.Cross
import ProximityPrize.SubmissionLower.Sky035

set_option linter.all false
set_option Elab.async false

section UnitQuinticKinetics
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
open Finset
namespace Iris71.Gap

/-- Below c a single transverse derivative controls the order. Between
c and two the multiplicity cap at a polar site is integral. -/
structure Rate (E t A c : ℚ) : Prop where
  one : 1 ≤ A
  quad : E ^ 2 ≤ t*A^2*(E-1)
  line : (E*(t+2) ≤ t*A*(E+1) ∧ c^2 ≤ t*(A*c-1)) ∨ E ≤ A*(E-1)

variable {E t A c z : ℚ}

theorem Rate.high (H : Rate E t A c) (he : 1 < E) (ht : 0 < t)
    (hz : 2 ≤ z) (hl : A*z ≤ E) : E*z^2 ≤ t*((E+z-1)*(A*z)-E*z) := by
  have he' : 0 < E := by linarith
  have ha : 0 < A := by linarith only [H.one]
  have hz' : 1 ≤ z := by linarith
  rcases H.line with hline|hline
  · have hcore : E*z ≤ t*((E+z-1)*A-E) := by
      rcases le_total E (t*A) with h|h
      · have h₁ := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
        linarith only [h₁,hline.1]
      · apply le_of_mul_le_mul_left _ ha
        have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
        linarith only [H.quad,h₁]
    linarith only [mul_le_mul_of_nonneg_right hcore (show 0 ≤ z by linarith)]
  · exact FactorRate.affine ⟨H.one,H.quad,Or.inr hline⟩ he ht hz' hl

theorem Rate.middle (H : Rate E t A c) (he : 3 ≤ E) (ht : 0 < t)
    (h : E*(t+2) ≤ t*A*(E+1) ∧ c^2 ≤ t*(A*c-1))
    (h₂ : A*(E-1) ≤ E) (hl : c ≤ z) (hu : z ≤ 2) :
    z^2 ≤ t*(A*z-1) := by
  have ha : 0 ≤ A := by linarith only [H.one]
  have hA : 2*A ≤ E := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr he),h₂]
  have h4 : 4 ≤ t*(2*A-1) := by
    apply le_of_mul_le_mul_left _ (show 0 < E by linarith)
    linarith only [h.1,mul_le_mul_of_nonneg_left hA ht.le]
  rcases le_total (z+c) (t*A) with h₀|h₀
  · linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h₀),h.2]
  · have hh : t*A ≤ z+2 := by linarith only [hl,hu,h₀]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh),h4]

theorem Rate.large (H : Rate E t A c) (he : 1 < E) (ht : 0 < t)
    (hz : 1 ≤ z) (hl : E ≤ A*z) : E*z^2 ≤ t*(A*z*(A*z-1)) := by
  have he' : 0 < E := by linarith
  have hz' : 0 < z := by linarith
  have ha : 0 < A := by linarith only [H.one]
  apply le_of_mul_le_mul_left _ he'
  have h₁ := mul_le_mul_of_nonneg_right H.quad (sq_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_right hl (show 0 ≤ t*A*z by positivity)
  linarith only [h₁,h₂]
theorem Rate.support (H : Rate E t A c) (he₀ : 3 ≤ E) (ht : 0 < t)
    (hz : 1 ≤ z) (hz₀ : c ≤ z) :
    ∃ c : ℚ, 0 < c ∧ ∀ m f : ℚ, m*(m-1) ≤ f → ((m ≤ z ∧ (z < 2 → m ≤ 1)) ∨ E*(m-1) ≤ f) →
      c*(m-A*z) ≤ t*f-E*z^2 := by
  have he : 1 < E := by linarith
  by_cases hstrong : E ≤ A*(E-1)
  · obtain ⟨d,hd,hs⟩ := FactorRate.support ⟨H.one,H.quad,Or.inr hstrong⟩ he ht hz
    exact ⟨d,hd,fun m f hq hm => hs m f hq (hm.imp_left And.left)⟩
  by_cases hsmall : z < 2
  · have hh := H.middle he₀ ht (H.line.resolve_right hstrong)
      (le_of_not_ge hstrong) hz₀ hsmall.le
    refine ⟨t*E,mul_pos ht (by linarith),?_⟩
    intro m f hq hm
    have hfm : E*(m-1) ≤ f := by
      rcases hm with hm|hm
      · have h₀ : 0 ≤ E-m := by linarith only [hm.2 hsmall,he]
        linarith only [mul_nonneg h₀ (sub_nonneg.mpr (hm.2 hsmall)),hq]
      exact hm
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ E by linarith),
      mul_le_mul_of_nonneg_left hfm ht.le]
  have htwo := le_of_not_gt hsmall
  rcases le_total (A*z) E with hl|hl
  · refine ⟨t*(E+z-1), mul_pos ht (by linarith), ?_⟩
    intro m f hq hm
    have hze : z ≤ E := by
      have h := mul_le_mul_of_nonneg_right H.one (show 0 ≤ z by linarith)
      linarith only [h,hl]
    have hbound : (E+z-1)*m - E*z ≤ f := by
      rcases hm with hm|hm
      · replace hm := hm.1
        have h := mul_nonneg (sub_nonneg.mpr (hm.trans hze)) (sub_nonneg.mpr hm)
        linarith only [h,hq]
      · rcases le_total E m with h|h
        · have hh := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hze.trans h))
          linarith only [hh,hq]
        · have hh := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)
          linarith only [hh,hm]
    linarith only [H.high he ht htwo hl, mul_le_mul_of_nonneg_left hbound ht.le]
  · refine ⟨t*(2*A*z-1), mul_pos ht (by linarith only [he,hl]), ?_⟩
    intro m f hq _
    have h := mul_nonneg ht.le (sq_nonneg (m - A*z))
    linarith only [H.large he ht hz hl, mul_le_mul_of_nonneg_left hq ht.le,h]
variable {ι : Type*} {I : Finset ι} {weight m f : ι → ℚ}
variable {W a V y «Y» : ℚ}
structure Bill (I : Finset ι) (weight m f : ι → ℚ) (E V y «Y» c : ℚ) : Prop where
  degree : «Y» ≤ y
  quad : ∀ i ∈ I, m i*(m i-1) ≤ f i
  low : y/«Y» < c → ∀ i ∈ I, m i ≤ 1
  alt : ∀ i ∈ I, (m i ≤ y/«Y» ∧ (y/«Y» < 2 → m i ≤ 1)) ∨ E*(m i-1) ≤ f i
  bezout : (∑ i ∈ I, weight i * f i) ≤ E*V*y^2
theorem Bill.bound (B : Bill I weight m f E V y «Y» c)
    (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (H : Rate E (W/(V*«Y»^2)) (a*«Y») c) :
    (∑ i ∈ I, weight i*m i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  let t := W/(V*«Y»^2)
  let z := y/«Y»
  have ht : 0 < t := by unfold t; positivity
  have hz : 1 ≤ z := (one_le_div hY).mpr B.degree
  by_cases hlow : z < c
  · have hunit : 1 ≤ a*y := by
      have hc := one_le_mul_of_one_le_of_one_le H.one hz
      have hzy : a*«Y»*z = a*y := by unfold z; field_simp
      rwa [hzy] at hc
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      ((B.low hlow i hi).trans hunit) (hw i hi)
  obtain ⟨d,hd,hs⟩ := H.support he ht hz (le_of_not_gt hlow)
  have hlocal : ∀ i ∈ I, d*(weight i*m i - weight i*(a*y)) ≤
      t*(weight i*f i) - weight i*(E*z^2) := by
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hs _ _ (B.quad i hi) (B.alt i hi)) (hw i hi)
    have heq : a*«Y»*z = a*y := by unfold z; field_simp
    rw [← heq]
    change weight i * (d*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
    linarith only [h]
  have hsum := sum_le_sum hlocal
  simp only [← mul_sum, sum_sub_distrib, ← sum_mul] at hsum
  have he' : 0 < E := by linarith
  have hbez : t * (∑ i ∈ I, weight i*f i) ≤ (∑ i ∈ I, weight i) * (E*z^2) := by
    calc
      _ ≤ t * (E*V*y^2) := mul_le_mul_of_nonneg_left B.bezout ht.le
      _ = W * (E*z^2) := by unfold t z; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hd)
structure Boost (E t A c η : ℚ) : Prop where
  one : 9/10 ≤ A
  save : 1 ≤ A*η
  mid : c^2 ≤ t*(A*c-1)
  high : 2*E ≤ t*A*(2*A-1)
  budget : 2*E ≤ t*A

variable {η : ℚ}
theorem Boost.middle (H : Boost E t A c η) (he : 3 ≤ E) (ht : 0 < t)
    (hl : c ≤ z) (hu : z ≤ 2) : z^2 ≤ t*(A*z-1) := by
  have h4 : 4 ≤ t*(2*A-1) := by
    have h₁ := mul_nonneg ht.le (show 0 ≤ 4*A-3 by linarith only [H.one])
    linarith only [h₁,H.budget,he]
  rcases le_total (z+c) (t*A) with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h),H.mid]
  · have hh : t*A ≤ z+2 := by linarith only [hl,hu,h]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh),h4]

theorem Boost.large (H : Boost E t A c η) (ht : 0 < t) (hz : 2 ≤ z) :
    E*z^2 ≤ t*(A*z*(A*z-1)) := by
  have ha : 0 < A := by linarith only [H.one]
  have hz₀ : 0 ≤ z := by linarith only [hz]
  have h₁ := mul_le_mul_of_nonneg_right H.high (sq_nonneg z)
  have h₂ := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ t*A*z by positivity)
  linarith only [h₁,h₂]

theorem Boost.support (H : Boost E t A c η) (he₀ : 3 ≤ E) (ht : 0 < t)
    (hz₀ : c ≤ z) :
    ∃ d : ℚ, 0 < d ∧ ∀ m f : ℚ, m*(m-1) ≤ f → ((m ≤ z ∧ (z < 2 → m ≤ 1)) ∨ E*(m-1) ≤ f) →
      d*(m-A*z) ≤ t*f-E*z^2 := by
  have he : 1 < E := by linarith
  by_cases hsmall : z < 2
  · have hh := H.middle he₀ ht hz₀ hsmall.le
    refine ⟨t*E,mul_pos ht (by linarith),?_⟩
    intro m f hq hm
    have hfm : E*(m-1) ≤ f := by
      rcases hm with hm|hm
      · have h₀ : 0 ≤ E-m := by linarith only [hm.2 hsmall,he]
        linarith only [mul_nonneg h₀ (sub_nonneg.mpr (hm.2 hsmall)),hq]
      exact hm
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ E by linarith),
      mul_le_mul_of_nonneg_left hfm ht.le]
  have htwo := le_of_not_gt hsmall
  have hA : 0 < 2*A*z-1 := by
    linarith only [mul_le_mul htwo H.one (by norm_num : (0:ℚ) ≤ 9/10) (by linarith only [htwo] : 0 ≤ z)]
  refine ⟨t*(2*A*z-1), mul_pos ht hA, ?_⟩
  intro m f hq _
  have h := mul_nonneg ht.le (sq_nonneg (m - A*z))
  linarith only [H.large ht htwo, mul_le_mul_of_nonneg_left hq ht.le,h]

theorem Bill.boost (B : Bill I weight m f E V y «Y» c)
    (he : 3 ≤ E) (hV : 0 < V) (hY : 0 < «Y») (hW : 0 < W)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (H : Boost E (W/(V*«Y»^2)) (a*«Y») c η)
    (cap : y/«Y» < η → y/«Y» < c → (∑ i ∈ I, weight i*m i) ≤ 2*E*V*«Y»*y) :
    (∑ i ∈ I, weight i*m i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  let t := W/(V*«Y»^2)
  let z := y/«Y»
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := pos_of_mul_pos_left (by linarith only [H.one] : 0 < a*«Y») hY.le
  have hy := hY.trans_le B.degree
  by_cases hs : z < η ∧ z < c
  · apply (cap hs.1 hs.2).trans
    have hp : 2*E*V*«Y» ≤ W*a := by
      have hh := H.budget
      change 2*E ≤ W/(V*«Y»^2)*(a*«Y») at hh
      field_simp at hh
      linarith only [hh]
    exact (mul_le_mul_of_nonneg_right hp hy.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (by positivity))
  by_cases hlow : z < c
  · have hunit : 1 ≤ a*y := by
      have hc := H.save.trans (mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => hs ⟨h,hlow⟩))
        (show 0 ≤ a*«Y» by positivity))
      have hzy : a*«Y»*z = a*y := by unfold z; field_simp
      rwa [hzy] at hc
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      ((B.low hlow i hi).trans hunit) (hw i hi)
  obtain ⟨d,hd,hs'⟩ := H.support he ht (le_of_not_gt hlow)
  have hlocal : ∀ i ∈ I, d*(weight i*m i - weight i*(a*y)) ≤
      t*(weight i*f i) - weight i*(E*z^2) := by
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hs' _ _ (B.quad i hi) (B.alt i hi)) (hw i hi)
    have heq : a*«Y»*z = a*y := by unfold z; field_simp
    rw [← heq]
    change weight i * (d*(m i-a*«Y»*z)) ≤ weight i * (t*f i-E*z^2) at h
    linarith only [h]
  have hsum := sum_le_sum hlocal
  simp only [← mul_sum, sum_sub_distrib, ← sum_mul] at hsum
  have he' : 0 < E := by linarith
  have hbez : t * (∑ i ∈ I, weight i*f i) ≤ (∑ i ∈ I, weight i) * (E*z^2) := by
    calc
      _ ≤ t * (E*V*y^2) := mul_le_mul_of_nonneg_left B.bezout ht.le
      _ = W * (E*z^2) := by unfold t z; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hsum.trans (sub_nonpos.mpr hbez)) hd)

end Iris71.Gap
end


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Transverse
open Finset MvPolynomial Atlas71 Atlas71.Multi
open scoped Classical Pointwise
variable {w : (Fin 5 →₀ ℕ) → ℕ} {i : Fin 5} {F H : R}

theorem derivBound (hw : ∀ a b, w (a+b) = w a + w b) (F : R) (i : Fin 5) :
    wt w (pderiv i F) ≤ wt w F := by
  refine Finset.sup_le fun d hd => ?_
  have ht : w (d+Finsupp.single i 1) ≤ wt w F := Finset.le_sup (f:=w) (support_partial hd)
  rw [hw] at ht
  omega

theorem product (hw : ∀ a b, w (a+b) = w a + w b) (F H : R) :
    wt w (F*H) ≤ wt w F + wt w H := by
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul F H hd)
  rw [hw]
  exact Nat.add_le_add (Finset.le_sup (f:=w) ha) (Finset.le_sup (f:=w) hb)

theorem difference (w : (Fin 5 →₀ ℕ) → ℕ) (F H : R) :
    wt w (F-H) ≤ max (wt w F) (wt w H) := by
  refine Finset.sup_le fun d hd => ?_
  by_cases hd₁ : d ∈ F.support
  · exact (Finset.le_sup (f:=w) hd₁).trans (le_max_left ..)
  have hd₂ : d ∈ H.support := by
    rw [mem_support_iff] at hd hd₁ ⊢
    rw [coeff_sub,not_ne_iff.mp hd₁,zero_sub] at hd
    exact neg_ne_zero.mp hd
  exact (Finset.le_sup (f:=w) hd₂).trans (le_max_right ..)

theorem jetBound (h : wt (jetF slots) F ≤ 1) :
    wt (jetF slots) (pderiv 2 F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun d hd => ?_
  have ht := (Finset.le_sup (f:=jetF slots) (support_partial hd)).trans h
  rw [jetF_add,show jetF slots (Finsupp.single 2 1) = 1 by
    change (Finsupp.single (2:Fin 5) (1:ℕ)) 0 + (Finsupp.single (2:Fin 5) 1) 1 + (Finsupp.single (2:Fin 5) 1) 2 = 1
    simp [Finsupp.single_apply]] at ht
  omega

theorem top (h : wt (jetF slots) F ≤ 1) : degreeOf 2 F ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro d hd
  exact (Nat.le_add_left _ _).trans ((Finset.le_sup (f:=jetF slots) hd).trans h)

theorem zeroTop (h : wt (jetF slots) F ≤ 1) (hp : pderiv 2 F = 0) :
    degreeOf 2 F = 0 := by
  by_contra hn
  have ht := top h
  have hz : degreeOf 2 F = 1 := by omega
  suffices hne : pderiv 2 F ≠ 0 from hne hp
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [hz]
  norm_num

theorem planeIdx (h : wt (jetF slots) F ≤ 1) (hp : degreeOf 2 F = 0) :
    wt (idxF slots) F ≤ 1 := by
  refine Finset.sup_le fun d hd => ?_
  have hj := (Finset.le_sup (f:=jetF slots) hd).trans h
  have hk := degreeOf_le_iff.mp hp.le d hd
  change d 0+d 1+d 2 ≤ 1 at hj
  change d 1+2*d 2 ≤ 1
  omega

/-- This minor eliminates the only occurrence of the second jet coordinate. -/
def minor (F H : R) := pderiv 2 F * H - pderiv 2 H * F
theorem detBound (h : wt (jetF slots) F ≤ 1) (h' : wt (jetF slots) H ≤ 1) :
    wt (jetF slots) (minor F H) ≤ 1 := by
  apply (difference _ _ _).trans
  apply max_le
  · refine (product (jetF_add slots) _ _).trans ?_
    rwa [jetBound h,zero_add]
  · refine (product (jetF_add slots) _ _).trans ?_
    rwa [jetBound h',zero_add]

theorem minorFree (h : wt (jetF slots) F ≤ 1) (h' : wt (jetF slots) H ≤ 1) :
    degreeOf 2 (minor F H) = 0 := by
  apply zeroTop (detBound h h')
  have aux (G : R) (hg : wt (jetF slots) G ≤ 1) : pderiv 2 (pderiv 2 G) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hu
    apply mem_vars_iff_degreeOf_ne_zero.mp hu
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro d hd
    exact (Nat.le_add_left _ _).trans ((Finset.le_sup (f:=jetF slots) hd).trans (jetBound hg).le)
  rw [minor,map_sub,pderiv_mul,pderiv_mul,aux F h,aux H h']
  ring

theorem minorNe (hf : Prime F) (h₂ : pderiv 2 F ≠ 0) (hi : pderiv i F ≠ 0) :
    minor F (pderiv i F) ≠ 0 := by
  intro he
  have hh : F ∣ pderiv 2 F * pderiv i F := by
    rw [sub_eq_zero.mp he]
    exact dvd_mul_left ..
  rcases hf.dvd_or_dvd hh with ha|ha
  · exact (partial_smaller h₂).not_ge (totalDegree_le_of_dvd_of_isDomain ha h₂)
  · exact (partial_smaller hi).not_ge (totalDegree_le_of_dvd_of_isDomain ha hi)

theorem minorSeed (F : R) (i : Fin 5) (j : Fin 2) :
    wt (seedF slots j) (minor F (pderiv i F)) ≤ 2 * wt (seedF slots j) F := by
  rw [two_mul]
  have hw := seedF_add slots j
  apply (difference _ _ _).trans
  apply max_le
  · exact (product hw _ _).trans (Nat.add_le_add (derivBound hw ..) (derivBound hw ..))
  · exact (product hw _ _).trans
      (Nat.add_le_add ((derivBound hw ..).trans (derivBound hw ..)) le_rfl)

theorem minorMem {P : Ideal R} (hf : F ∈ P) (hg : H ∈ P) : minor F H ∈ P :=
  P.sub_mem (P.mul_mem_left _ hg) (P.mul_mem_left _ hf)
end Iris71.Geo.Transverse
end


set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasLensControl71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
open Transverse
namespace Lens
variable (l₀ : Lens τ ι ν)

/-- The part of the magnitude contributed by the parameter exponents is
subadditive on the eliminated minor. -/
def Thin : Prop :=
  ∀ f : R, ∀ i : Fin 5,
    l₀.magnitude (minor f (pderiv i f)) ≤ l₀.coeff * intrinsic (minor f (pderiv i f)) +
      2*(l₀.magnitude f-l₀.coeff * intrinsic f)
theorem base_thin : baseLens.Thin := by
  intro f i
  change intrinsic _ ≤ 1 * intrinsic _ + 2*(intrinsic f-1*intrinsic f)
  simp
theorem pane_thin (p : Pane) : p.lens.Thin := by
  intro f i
  let j := p.o (.inl 0)
  let C₀ : ℚ := 4*((rest p.o limits 0:ℚ)+1)
  have hd : (wt (seedF slots j) (minor f (pderiv i f)):ℚ) ≤ 2*(wt (seedF slots j) f:ℚ) :=
    by exact_mod_cast minorSeed f i j
  have hs : 0 < C₀ := by unfold C₀; positivity
  change p.rate _ ≤ 3/4 * intrinsic _ + 2*(p.rate f-3/4 * intrinsic f)
  unfold Pane.rate
  rw [add_sub_cancel_left]
  apply add_le_add_right
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hs.le
  linarith only [hd]

theorem linear_jet (h₂ : degreeOf 2 F ≠ 0) (hsmall : intrinsic F < (109/100)*topRate) :
    wt (jetF slots) F ≤ 1 := by
  have h₂' := Nat.pos_of_ne_zero h₂
  have hh : 2 ≤ wt (idxF slots) F := by
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup F.support
      (show F.support.Nonempty from by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [MvPolynomial.degreeOf_eq_sup,h] at h₂) (fun d => d 2)
    rw [MvPolynomial.degreeOf_eq_sup,he] at h₂'
    refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
    change 2 ≤ d 1+2*d 2
    omega
  by_contra! he
  have h₁ : (2:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast Nat.succ_le_of_lt he
  have h₃ : (2:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast hh
  rw [intrinsic,staticFee,area_formula,topRate,Dual.V] at hsmall
  linarith only [h₁,h₃,hsmall]

theorem eliminated (ht : l₀.Thin) (h₂ : degreeOf 2 F ≠ 0)
    (hs : l₀.magnitude F < 109/100*(l₀.coeff * topRate))
    (i : Fin 5) : l₀.magnitude (minor F (pderiv i F)) < l₀.coeff * 3 := by
  have hd : intrinsic F < 109/100*topRate := by
    apply lt_of_mul_lt_mul_left _ l₀.positive.le
    linarith only [l₀.rel F,hs]
  have hj := linear_jet h₂ hd
  have hx := (derivBound (jetF_add slots) F i).trans hj
  let H := minor F (pderiv i F)
  have hs₁ : (wt (jetF slots) H:ℚ) ≤ 1 := by exact_mod_cast detBound hj hx
  have hs₂ : (wt (idxF slots) H:ℚ) ≤ 1 := by
    exact_mod_cast planeIdx (detBound hj hx) (minorFree hj hx)
  have hc : intrinsic H ≤ 9/4 := by
    rw [intrinsic,staticFee,area_formula,Dual.V]
    linarith only [hs₁,hs₂]
  have h₀ := (mul_le_mul_of_nonneg_left
    (show (1:ℚ) ≤ degreeOf 2 F from by exact_mod_cast Nat.pos_of_ne_zero h₂)
    (show (0:ℚ) ≤ topRate by unfold topRate; norm_num)).trans (high_factor F)
  have hh := mul_le_mul_of_nonneg_left h₀ l₀.positive.le
  have hb := mul_le_mul_of_nonneg_left hc l₀.positive.le
  have hv := ht F i
  unfold topRate at hs hh
  unfold H at hb
  linarith only [hh,hb,hv,hs,l₀.positive]

theorem simple (ht : l₀.Thin) (hQ : l₀.coeff * 3 ≤ Q.Y)
    (h : l₀.Screen Q P) (q : Weigh N G C) (hp : Parent P axis)
    (hf : Prime F) (hb : SmallFactor F) (hm : ¬ Fixed F)
    (hs : l₀.magnitude F < 109/100*(l₀.coeff * topRate)) : van N P F ≤ C := by
  by_contra! hv
  have hF := (van_pos N hp.prime hf.ne_zero).mp ((Nat.zero_le _).trans_lt hv)
  obtain ⟨i,hi,hw⟩ := moving_deriv q hb hm
  have hH := (van_pos N hp.prime hi).mp
    ((Nat.sub_pos_of_lt (hw.trans_lt hv)).trans_le (van_partial N hp.prime hf.ne_zero hi))
  obtain ⟨f,d,hf',hl⟩ := h
  by_cases h₂ : degreeOf 2 F = 0
  · have hg := (hf'.test F h₂).mp hF
    have hd := (hf'.test _ (Nat.eq_zero_of_le_zero ((deriv_degree 2 i F).trans h₂.le))).mp hH
    have hh := ((hf.irreducible.dvd_iff.mp hg).resolve_left hf'.irreducible.not_isUnit).dvd.trans hd
    exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hh hi)
  have hcost := l₀.eliminated ht h₂ hs i
  have hjet : wt (jetF slots) F ≤ 1 := by
    apply linear_jet h₂
    apply lt_of_mul_lt_mul_left _ l₀.positive.le
    linarith only [l₀.rel F,hs]
  have hdeg := minorFree hjet ((derivBound (jetF_add slots) F i).trans hjet)
  have hdiv := (hf'.test _ hdeg).mp (minorMem hF hH)
  exact (hcost.trans_le hQ).not_ge (hl.trans (l₀.dvd hdiv (minorNe hf (small_deriv hb h₂) hi)))
theorem axis_integral (hm : l₀.Compatible Q E) (h : l₀.Screen Q P)
    (q : Weigh N G C) (hp : Parent P true) (hf : Prime F) (hs : SmallFactor F) :
    (van N P F:ℚ)/C ≤ l₀.magnitude F / Q.Y ∧
      (l₀.magnitude F / Q.Y < 2 → (van N P F:ℚ)/C ≤ 1) := by
  by_cases ht : F ∈ P
  · have hc := l₀.floor hm h hf.ne_zero ht
    obtain ⟨f,d,hf',_⟩ := h
    obtain ⟨i,hi⟩ := factor_deriv hs hf
    have hd : jetPlaces.card = dim P := by rw [hp.size];decide
    have hu := Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
      hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
    have hb : (van N P F:ℚ)/C ≤ ((max (degreeOf 2 F) 1:ℕ):ℚ) := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
      rw [mul_comm]
      exact_mod_cast hu
    refine ⟨hb.trans ?_,?_⟩
    · rw [le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
      exact max_le hc.2 hc.1
    intro hsmall
    have hd₂ : (degreeOf 2 F:ℚ) < 2 := by
      apply lt_of_mul_lt_mul_left _ Q.degree.le
      linarith only [hc.2,(div_lt_iff₀ Q.degree).mp hsmall]
    have hd₁ : degreeOf 2 F < 2 := by exact_mod_cast hd₂
    exact hb.trans (by exact_mod_cast (show max (degreeOf 2 F) 1 ≤ 1 by omega))
  rw [Nat.eq_zero_of_not_pos (mt (van_pos N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
  exact ⟨div_nonneg (l₀.cost_nonneg _) Q.degree.le,fun _ => zero_le_one⟩
end Lens
end Iris71.Geo
end
end



set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
namespace Iris71
def SectionAt (d : ℕ) (R v z a T : ℚ) : Prop :=
  ∃ L : ℕ → ℚ, L 0 = R ∧ L 672 = 0 ∧
    ∀ i < 672, L i ≤ L (i+1) ∨ ∃ x y : ℚ,
      0 < x ∧ x ≤ (1-(i:ℚ)/672) ∧ 0 ≤ y ∧
      L i ≤ L (i+1) + (d:ℚ)*(103/69200)*(x*y^(d-2)) ∧
      (max 0 (v-z-a*((1-(i:ℚ)/672)-x)))^2 ≤ T^2*x*(x-y)
def SectionLine (d : ℕ) (a T c : ℚ) : Prop :=
  0 < c ∧ ∀ x y g : ℚ, 0 < x → 0 ≤ y → 0 ≤ g → g^2 ≤ x*(x-y) →
    (c^(d-1))*(x*y^(d-2)) ≤ (a*x-T*g)^(d-1) ∧ 0 ≤ a*x-T*g
end Iris71

section
set_option maxHeartbeats 1000000
namespace Iris71.SectionAt
variable {d : ℕ} {a T c D R v z r : ℚ}

private theorem power_step (hd : GoodDim d) {w δ : ℚ} (hw : 0 ≤ w) (hδ : 0 ≤ δ) :
    w^d + (d:ℚ)*δ*w^(d-1) ≤ (w+δ)^d := by
  rcases hd with rfl|rfl
  · norm_num
    linarith only [show 0 ≤ 3*w*δ^2 + δ^3 by positivity]
  · norm_num
    linarith only [show 0 ≤ 6*w^2*δ^2 + 4*w*δ^3 + δ^4 by positivity]

private theorem line_step (hc : SectionLine d a T c) (hT : 0 < T) {x y t : ℚ}
    (hx : 0 < x) (hy : 0 ≤ y)
    (hp : (max 0 (v-z-a*(t-x)))^2 ≤ T^2*x*(x-y)) :
    0 ≤ a*t-(v-z) ∧ c^(d-1)*(x*y^(d-2)) ≤ (a*t-(v-z))^(d-1) := by
  let g := (max 0 (v-z-a*(t-x)))/T
  have hg : 0 ≤ g := div_nonneg (le_max_left ..) hT.le
  have hsq : g^2 ≤ x*(x-y) := by
    rw [show g=max 0 (v-z-a*(t-x))/T from rfl,div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hT)).mpr
    linarith only [hp]
  obtain ⟨hb,hn⟩ := hc.2 x y g hx hy hg hsq
  have hu : a*x-T*g ≤ a*t-(v-z) := by
    rw [show T*g=max 0 (v-z-a*(t-x)) from mul_div_cancel₀ _ hT.ne']
    linarith only [le_max_right (0:ℚ) (v-z-a*(t-x))]
  exact ⟨hn.trans hu,hb.trans (pow_le_pow_left₀ hn hu _)⟩

private theorem area_bound (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hc : SectionLine d a T c) :
    a*c^(d-1)*R ≤ (672*103/69200:ℚ)*(max 0 ((673/672)*a-(v-z)))^d := by
  obtain ⟨L,h₀,h₁,hstep⟩ := h
  let t (i : ℕ) : ℚ := 1-(i:ℚ)/672
  let u (i : ℕ) := max 0 (a*t i-(v-z)+a/672)
  have hpos : 0 < a*c^(d-1) := mul_pos ha (pow_pos hc.1 _)
  have next (i : ℕ) : u (i+1) = max 0 (a*t i-(v-z)) := by
    unfold u t
    congr 1
    push_cast
    ring
  have bound (i : ℕ) (hi : i ≤ 672) :
      a*c^(d-1)*L i ≤ (672*103/69200:ℚ)*(u i)^d := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [h₁,mul_zero]
      exact mul_nonneg (by norm_num) (pow_nonneg (le_max_left ..) _)
    | of_succ i hi ih =>
      rw [next] at ih
      rcases hstep i hi with hl|⟨x,y,hx,_,hy,hl,hp⟩
      · refine (mul_le_mul_of_nonneg_left hl hpos.le).trans (ih.trans ?_)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (le_max_left ..)
          (max_le_max le_rfl (le_add_of_nonneg_right (by positivity))) _
      obtain ⟨hw,hb⟩ := line_step (t:=t i) hc hT hx hy hp
      rw [max_eq_right hw] at ih
      unfold u
      rw [max_eq_right (add_nonneg hw (show 0 ≤ a/672 by positivity))]
      have h₁ := mul_le_mul_of_nonneg_left hl hpos.le
      have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ a*(d:ℚ) by positivity)
      have h₃ := power_step hd hw (show 0 ≤ a/672 by positivity)
      linarith only [ih,h₁,h₂,h₃]
  have hu : u 0 = max 0 ((673/672)*a-(v-z)) := by
    unfold u t
    congr 1
    push_cast
    ring
  have hfin := bound 0 (by decide)
  rwa [h₀,hu] at hfin

theorem height_le (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hD : 0 ≤ D) (hc : SectionLine d a T c)
    (fit : (672*103/69200:ℚ)*D^d ≤ a*c^(d-1)) (hr : 0 ≤ r)
    (ht : r^d ≤ R) (hR : 0 < R) : v ≤ z + (673/672)*a - D*r := by
  have n : d ≠ 0 := by rcases hd with rfl|rfl <;> decide
  have b := area_bound h hd ha hT hc
  have hu : 0 < (673/672)*a-(v-z) := by
    by_contra! h'
    rw [max_eq_left h',zero_pow n,mul_zero] at b
    exact (not_lt_of_ge b) (mul_pos (mul_pos ha (pow_pos hc.1 _)) hR)
  rw [max_eq_right hu.le] at b
  have hv : D*r ≤ (673/672)*a-(v-z) := by
    apply le_of_pow_le_pow_left₀ n hu.le
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < 672*103/69200 by norm_num)
    rw [mul_pow,←mul_assoc]
    exact (mul_le_mul fit ht (pow_nonneg hr _) (mul_pos ha (pow_pos hc.1 _)).le).trans b
  linarith only [hv]

theorem height (h : SectionAt d R v z a T) (hd : GoodDim d)
    (ha : 0 < a) (hT : 0 < T) (hD : 0 ≤ D) (hc : SectionLine d a T c)
    (fit : (672*103/69200:ℚ)*D^d ≤ a*c^(d-1)) (hr : 0 ≤ r)
    (ht : r^d < R) : v ≤ z + (673/672)*a - D*r :=
  h.height_le hd ha hT hD hc fit hr ht.le ((pow_nonneg hr _).trans_lt ht)
end Iris71.SectionAt
end

namespace Iris71
structure SharpRate (P : Motion) (cut : ℚ) (W a T : ℚ) : Prop where
  heavy : 3 ≤ P.E
  weight : 0 < W
  coefficient : 0 < a
  scale : 0 < T
  second : P.E*P.V ≤ T^2*W
  moving : Gap.Rate P.E (W/(P.V*P.Y^2)) (a*P.Y) cut ∨
    Gap.Boost P.E (W/(P.V*P.Y^2)) (a*P.Y) cut P.gain
  fixed : StaticRate P.C P.L P.A P.f W a
namespace Motion
variable {ι κ : Type*}
def SharpFactor (P : Motion) (cut : ℚ) (I : Finset ι) (weight N order : ι → ℚ) (y : ℚ) : Prop :=
  (0 ≤ y ∧ ∀ i ∈ I, order i ≤ 0) ∨
  (∃ cost, Gap.Bill I weight order cost P.E P.V y P.Y cut ∧
    (y/P.Y < P.gain → y/P.Y < cut → (∑ i ∈ I, weight i*order i) ≤ 2*P.E*P.V*P.Y*y)) ∨
  (∃ J ⊆ I, ∃ D : ℚ, 0 ≤ D ∧
    (D < P.L → (∑ i ∈ J, N i) ≤ P.A*D^3) ∧
    P.E*D ≤ P.C*y ∧ (∑ i ∈ I, weight i*order i) ≤ P.E * ∑ i ∈ J, weight i)
def SharpLayer (κ : Type*) (P : Motion) (cut r₁ r₂ : ℚ) (I : Finset ι) (weight t N : ι → ℚ) (R v : ℚ) : Prop :=
  Profile P.dim R r₁ r₂ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.SharpFactor cut I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ 1-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)
def ScaledLayer (ρ : ℚ) (κ : Type*) (P : Motion) (cut r₁ r₂ : ℚ) (I : Finset ι) (weight t N : ι → ℚ) (R v : ℚ) : Prop :=
  Profile P.dim R r₁ r₂ ∧ r₁ ≤ ρ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.SharpFactor cut I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ ρ-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)
variable {cut r₁ r₂ : ℚ} {P : Motion} {I : Finset ι} {weight t N order : ι → ℚ} {y W a T : ℚ}
theorem SharpFactor.bound (F : P.SharpFactor cut I weight N order y) (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (∑ i ∈ I, weight i * order i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  rcases F with ⟨hy,ho⟩|⟨cost,hc,hcap⟩|⟨J,hJ,D,hD,hc,hd,ho⟩
  · exact (sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ho i hi)).trans
      (mul_nonneg (H.weight.le.trans hm) (mul_nonneg H.coefficient.le hy))
  · rcases H.moving with old|new
    · exact hc.bound H.heavy P.volume P.degree H.weight hw hm old
    · exact hc.boost H.heavy P.volume P.degree H.weight hw hm new hcap
  · exact H.fixed.group P.constant P.rate H.coefficient (by linarith only [P.heavy])
      hD H.weight hm hw hJ (fun i hi => hprice i (hJ hi)) hc hd ho
theorem sum_sharp_order {K : Finset κ} {mult deg : κ → ℚ} {ord : κ → ι → ℚ}
    {x : ℚ} (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i)
    (hfactor : ∀ j ∈ K, 0 ≤ mult j ∧ P.SharpFactor cut I weight N (ord j) (deg j))
    (hdegree : (∑ j ∈ K, mult j * deg j) ≤ x) :
    (∑ i ∈ I, weight i * ∑ j ∈ K, mult j * ord j i) ≤
      (∑ i ∈ I, weight i) * (a*x) := by
  calc
    _ = ∑ j ∈ K, mult j * ∑ i ∈ I, weight i * ord j i := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))
    _ ≤ ∑ j ∈ K, mult j * ((∑ i ∈ I, weight i) * (a*deg j)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        ((hfactor j hj).2.bound H hw hm hprice) (hfactor j hj).1
    _ = (∑ i ∈ I, weight i) * (a * ∑ j ∈ K, mult j * deg j) := by
      rw [mul_sum K, mul_sum K]
      exact sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdegree H.coefficient.le) (H.weight.le.trans hm)
theorem SharpLayer.moving {R v : ℚ} (F : SharpLayer κ P cut r₁ r₂ I weight t N R v)
    (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (max 0 (v-mean I weight t-a*(1-r₁))) ^ 2 ≤ T ^ 2 * (r₁^2-r₂) := by
  obtain ⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(1-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_sharp_order H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have ht := hp.pos
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  exact (hcost.trans hT').trans_eq (by ring)
theorem ScaledLayer.moving {ρ : ℚ} {R v : ℚ} (F : ScaledLayer ρ κ P cut r₁ r₂ I weight t N R v)
    (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (max 0 (v-mean I weight t-a*(ρ-r₁))) ^ 2 ≤ T ^ 2 * (r₁^2-r₂) := by
  obtain ⟨hp,_,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(ρ-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_sharp_order H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have ht := hp.pos
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  exact (hcost.trans hT').trans_eq (by ring)
end Motion
end Iris71
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000
noncomputable section
namespace Atlas71.Multi
open Finset Iris71
open scoped Classical
variable {ι : Type} {U : Finset ι} {W b cost a val : ι → ℚ}
variable {G V D C y H «Y» : ℚ}
theorem factor_sharp {cut : ℚ} (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hv : ∀ i ∈ U, charge G V D C (W i) * b i ≤ val i)
    (ha : ∀ i ∈ U, 0 ≤ a i)
    (ht : D * (∑ i ∈ U, a i * val i) ≤ y^2)
    (hd : «Y» ≤ normalized y D)
    (hq : ∀ i ∈ U, cost i * (cost i - C) ≤ a i * b i)
    (low : normalized y D / «Y» < cut → ∀ i ∈ U, cost i / C ≤ 1)
    (hl : ∀ i ∈ U, (cost i / C ≤ normalized y D / «Y» ∧ (normalized y D / «Y» < 2 → cost i / C ≤ 1)) ∨
      (G*C)*(cost i - C) ≤ a i * b i) :
    Gap.Bill U W (fun i => cost i / C) (fun i => a i * b i / C^2)
      G V (normalized y D) «Y» cut := by
  refine ⟨hd,?_,low,?_,cost_normal hG hV hD hC hv ha ht⟩
  · intro i hi
    rw [le_div_iff₀ (sq_pos_of_pos hC)]
    refine (le_of_eq ?_).trans (hq i hi)
    field_simp
  · intro i hi
    exact (hl i hi).imp_right fun h => (le_div_iff₀ (sq_pos_of_pos hC)).mpr
      ((le_of_eq (by field_simp)).trans h)
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
variable {cut : ℚ}
theorem Targets.moving_sharp (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (h : Targets N π J' U P n C D (d 0) W m)
    {V₀ : Submodule K A} (q : Stage D (enlarge (liftSystem F π V₀)) ⊥ (n+2) d) (hi : IndexTwo D n)
    (hd : Fintype.card σ = n + 2 + r)
    (hc : ∀ i ∈ U, dim ((J' i).comap π) = n+r)
    {j : σ} (hf : f ≠ 0) (hf' : pderiv j f ≠ 0) (hw : N.w j = C)
    (hy : NZ (Ideal.span {π f}) (π (pderiv j f)))
    (hx : π (pderiv j f) ∈ envelope E (π f))
    (hz : P.Y ≤ rate E D n (d 0) (π f))
    (low : rate E D n (d 0) (π f) / P.Y < cut → ∀ i ∈ U, orders N π J' C f i ≤ 1)
    (cap : rate E D n (d 0) (π f) / P.Y < P.gain → rate E D n (d 0) (π f) / P.Y < cut →
      (∑ i ∈ U, W i * orders N π J' C f i) ≤ 2*P.E*P.V*P.Y*rate E D n (d 0) (π f))
    (hl : ∀ i ∈ U, (orders N π J' C f i ≤ rate E D n (d 0) (π f) / P.Y ∧
      (rate E D n (d 0) (π f) / P.Y < 2 → orders N π J' C f i ≤ 1)) ∨
      (Touch N π (J' i) C ∧ (m i:ℚ) = P.E * C * C)) :
    P.SharpFactor cut U W count (orders N π J' C f) (rate E D n (d 0) (π f)) := by
  let B₀ := envelope E (π f)
  have hB : Good B₀ := envelope_good E _
  obtain ⟨S,hS,hs⟩ := pair_total q.good hB q.dim_le
    ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
  have hm := hi _ hB
  have hv := q.dim_deg.2
  rw [deg,q.dim_deg.1] at hv
  rw [hv] at hm
  have hD : (0:ℚ) < d 0 := Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
  have h₁ : (d 0:ℚ) * (∑ i ∈ U, copies S (J' i) * deg (J' i) D) ≤
      price E D (n+1) (π f) ^ 2 :=
    (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
  refine Or.inr (Or.inl ⟨_,factor_sharp
    (cost:=fun i => van N ((J' i).comap π) f)
    (b:=fun i => m i) (a:=fun i => copies S (J' i)) (val:=fun i => deg (J' i) D)
    (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
    h.weight (fun i _ => copies_nonneg _ _) h₁ hz ?_ low ?_,cap⟩)
  · intro i hq
    have ht := (h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
    rw [hw] at ht
    exact partial_cost ht
  · intro i hq
    rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
    · exact Or.inl ha
    right
    have hh := light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
      (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
      (by rw [hc i hq,hd];omega) (by rw [hc i hq,h.dim_eq i hq])
    rw [hw] at hh
    rw [he]
    have hE := P.heavy
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
    ring
theorem layer_sharp (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.SharpFactor cut U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.SharpLayer ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated E (m:=14448) (D:=88024) (by decide)
    p.stage p.pos p.sub hi
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨p.profile hh.size hr,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := paid_squares hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
private theorem section_profile {V₀ : Submodule F B}
    (p : LayerData E lim V₀ (n+2) R d)
    (hd : P.dim = n+2) (h : 0 < R) : Iris71.Profile P.dim R (ratio d 1) (ratio d 2) := by
  rw [hd]
  have he := P.good
  unfold Iris71.GoodDim at he
  rcases he with he|he
  · have hn : n = 1 := by omega
    subst n
    exact p.three.profile h
  · have hn : n = 2 := by omega
    subst n
    exact p.four.profile h
set_option maxHeartbeats 5600000 in
theorem section_layer {V : Submodule K A} {ρ₀ : ℚ} (p : LayerData E lim (liftSystem F π V) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hg₀ : g ≠ 0) (hsub : V ≤ discount (N.V t) g)
    (hout : ∀ i ∈ U, g ∉ (J' i).comap π)
    (hρ : 0 ≤ ρ₀)
    (hfit : ∀ x ∈ enlarge (liftSystem F π V),
      (wt (jetF E) x:ℚ) ≤ ρ₀*88024 ∧ (wt (idxF E) x:ℚ) ≤ ρ₀*28896 ∧
      ∀ i, (wt (seedF E i) x:ℚ) ≤ ρ₀*((lim i:ℚ)+1))
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π V), π f ∣ x) →
      P.SharpFactor cut U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.ScaledLayer ρ₀ ℕ cut (ratio d 1) (ratio d 2) U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated_scaled E p.stage p.pos p.sub hi hρ
    (fun f h => (hfit f h).1) (fun f h => (hfit f h).2.1) (fun f h => (hfit f h).2.2)
  have ht₁ : ratio d 1 ≤ ρ₀ := by
    apply (div_le_iff₀ h₀).mpr
    exact (le_add_of_nonneg_left (price_nonneg E hD hd x)).trans hprice
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨section_profile (P:=P) p hh.size hr,ht₁,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal_scaled (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := section_paid_squares (V:=V) hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he hg₀ hsub hout
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : Motion}
variable {w N t : ι → ℚ} {x y v R : ℚ}
variable {cut r₁ r₂ : ℚ}
theorem SharpFactor.inclusion {a : J → ℚ}
    (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.SharpFactor cut J.attach (fun i => w i) (fun i => N i) a y) :
    P.SharpFactor cut I w N (liftZero J a) y := by
  rcases ha with ⟨hy,hm⟩|⟨f,hf,hcap⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
  · left
    refine ⟨hy,?_⟩
    intro i hi
    unfold liftZero
    split
    next hj => exact hm ⟨i,hj⟩ (mem_attach ..)
    exact le_rfl
  · right;left
    refine ⟨liftZero J f,⟨hf.degree,?_,?_,?_,?_⟩,?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
      simp [liftZero,hj]
    · intro hc i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.low hc ⟨i,hj⟩ (mem_attach ..)
      simp [liftZero,hj]
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
      left
      simp only [liftZero,dif_neg hj]
      exact ⟨div_nonneg (P.degree.le.trans hf.degree) P.degree.le,fun _ => zero_le_one⟩
    · rw [sum_lift h hw]
      simp only [liftZero_eq];exact hf.bezout
    · intro hg hc
      rw [sum_lift h hw]
      simp only [liftZero_eq];exact hcap hg hc
  right;right
  refine ⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j.property
  · rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
    exact h₁
  rw [sum_lift h hw,sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp only [liftZero_eq];exact h₃
theorem SharpLayer.inclusion (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.SharpLayer κ cut r₁ r₂ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.SharpLayer κ cut r₁ r₂ I w t N R v := by
  obtain ⟨hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨hp,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,SharpFactor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
theorem ScaledLayer.inclusion {ρ : ℚ} (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.ScaledLayer ρ κ cut r₁ r₂ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.ScaledLayer ρ κ cut r₁ r₂ I w t N R v := by
  obtain ⟨hp,hρ,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨hp,hρ,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,SharpFactor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
end Iris71.Motion
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
def cutoff (Q : Motion) := 109/100*(l₀.coeff * topRate)/Q.Y
def Rebates (Q : Motion) (U₀ : Finset κ) (M : κ → Ideal R) (w : κ → ℚ) : Prop :=
  ∀ F : R, Prime F → ¬ Fixed F → SmallFactor F →
    Q.Y ≤ l₀.magnitude F → l₀.magnitude F / Q.Y < Q.gain →
    l₀.magnitude F / Q.Y < l₀.cutoff Q →
    ∀ I ⊆ U₀, (∀ i ∈ I, F ∈ M i ∧ w i ≠ 0) →
    (∑ i ∈ I, w i) ≤ 2 * Q.E * Q.V * Q.Y ^ 2

theorem rebate_free (h : Q.gain ≤ 1) : l₀.Rebates Q U₀ M w := by
  intro F _ _ _ hy hs
  exact ((one_le_div Q.degree).mpr hy).not_gt (hs.trans_le h) |>.elim

theorem rebate_lift {I : Finset κ} (hr : l₀.Rebates Q U₀ M w) (hi : I ⊆ U₀) :
    l₀.Rebates Q I.attach (fun k => M k) (fun k => w k) := by
  intro F hf hm hb hy hs hc S _ hS
  have H : S.image Subtype.val ⊆ U₀ := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hi j.property
  have HH := hr F hf hm hb hy hs hc (S.image Subtype.val) H (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact hS j hj)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at HH
  exact HH

theorem rebate_sum (hr : l₀.Rebates Q U₀ M w) (hf : Prime F)
    (hm : ¬ Fixed F) (hb : SmallFactor F)
    (hy : Q.Y ≤ l₀.magnitude F) (hs : l₀.magnitude F/Q.Y < Q.gain)
    (hc : l₀.magnitude F/Q.Y < l₀.cutoff Q)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (ho : ∀ i ∈ U₀, Multi.orders N l₀.π (fun i => l₀.image (M i)) C F i ≤ 1) :
    (∑ i ∈ U₀, w i * Multi.orders N l₀.π (fun i => l₀.image (M i)) C F i) ≤
      2*Q.E*Q.V*Q.Y*l₀.magnitude F := by
  classical
  let I := U₀.filter (fun i => F ∈ M i ∧ w i ≠ 0)
  have hv := hr F hf hm hb hy hs hc I (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  have hE := lt_trans zero_lt_one Q.heavy
  have hV := Q.volume
  have hY := Q.degree
  refine le_trans (b:=∑ i ∈ I, w i) ?_ (hv.trans ?_)
  · rw [show I = U₀.filter (fun i => F ∈ M i ∧ w i ≠ 0) from rfl,Finset.sum_filter]
    apply sum_le_sum
    intro i hi
    split
    · exact mul_le_of_le_one_right (hw i hi) (ho i hi)
    next h =>
      by_cases hz : w i = 0
      · simp [hz]
      have out : F ∉ M i := fun ht => h ⟨ht,hz⟩
      rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
        (mt (van_pos N (hp i).prime hf.ne_zero).mp out),Nat.cast_zero,zero_div,mul_zero]
  · rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (by positivity)


theorem fixed_sharp (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i) (hc : Invoices Q U₀ M count)
    (hf : Prime F) (hh : Fixed F) (hb : SmallFactor F) :
    Q.SharpFactor (l₀.cutoff Q) U₀ w count (orders N l₀.π (fun i => l₀.image (M i)) C F) (l₀.magnitude F) := by
  let I := U₀.filter (fun i => F ∈ M i)
  refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
    fun ht => hc F hf hh hb ht I (filter_subset _ _) (fun i h => (mem_filter.mp h).2),
    l₀.static_bound hm F,?_⟩)
  rw [mul_sum,show I = U₀.filter (fun i => F ∈ M i) from rfl,Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  rw [Multi.orders,l₀.center (hp i)]
  split
  · rw [mul_comm Q.E]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),← hs.ratio]
    exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
  next he =>
    rw [Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
      Nat.cast_zero,zero_div,mul_zero]
theorem per_sharp (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hr : l₀.Rebates Q U₀ M w) (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π (N.V j₀)), l₀.π F ∣ f) :
    Q.SharpFactor (l₀.cutoff Q) U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e (l₀.layer_ne p) hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_sharp q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving_sharp (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    · intro hsml k hk
      rw [he,cutoff] at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    · intro hg hsml
      rw [he] at hg hsml ⊢
      apply l₀.rebate_sum hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
      intro k hk
      unfold cutoff at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_integral hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
theorem per_scaled {V' : System} (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V') (l₀.n+2) x d₀)
    (hbox : V' ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hr : l₀.Rebates Q U₀ M w) (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π V'), l₀.π F ∣ f) :
    Q.SharpFactor (l₀.cutoff Q) U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [p.volume];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    have hV' : V' ≠ ⊥ := by
      intro he
      have h : liftSystem Fν l₀.π V' = ⊥ := by simp [liftSystem,he]
      apply p.pos
      rw [h]
      exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e hV' hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_sharp q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving_sharp (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    · intro hsml k hk
      rw [he,cutoff] at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    · intro hg hsml
      rw [he] at hg hsml ⊢
      apply l₀.rebate_sum hr hf h hb (l₀.floor hm (hl i hi) hf.ne_zero hh).1 hg hsml hp hd.nonneg
      intro k hk
      unfold cutoff at hsml
      rw [Multi.orders,l₀.center (hp k),div_le_one (Nat.cast_pos.mpr hs.pos)]
      exact Nat.cast_le.mpr (l₀.simple hthin hY (hl k hk) q (hp k) hf hb h
        ((div_lt_div_iff_of_pos_right Q.degree).mp hsml))
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_integral hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
theorem layer_tight (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hr : l₀.Rebates Q U₀ M w) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.SharpLayer ℕ (l₀.cutoff Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_sharp p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_sharp hthin hY q hs hm p hbox hp hl h.some hr hc)
theorem section_tight {V' : System} {ρ₀ : ℚ} {Z₀ : R} (hthin : l₀.Thin) (hY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π V') (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : V' ≤ boxSpace slots Ω 88021 28892 limits)
    (hg₀ : Z₀ ≠ 0) (hsub : V' ≤ discount (N.V j₀) Z₀)
    (hout : ∀ i ∈ U₀, Z₀ ∉ M i)
    (hρ : 0 ≤ ρ₀)
    (hfit : ∀ f ∈ enlarge (liftSystem Fν l₀.π V'),
      (wt (jetF l₀.u) f:ℚ) ≤ ρ₀*88024 ∧ (wt (idxF l₀.u) f:ℚ) ≤ ρ₀*28896 ∧
      ∀ i, (wt (seedF l₀.u i) f:ℚ) ≤ ρ₀*((l₀.lim i:ℚ)+1))
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hr : l₀.Rebates Q U₀ M w) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.ScaledLayer ρ₀ ℕ (l₀.cutoff Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  have hvol : d₀ 0 = l₀.W := p.volume
  rw [←hvol] at h
  exact section_layer p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    hg₀ hsub (by intro i hi; rw [l₀.center (hp i)]; exact hout i hi) hρ hfit
    (fun _ => l₀.per_scaled hthin hY q hs hm p hbox hp hl h.some hr hc)
end Lens
end Iris71.Geo
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
open Koala29.Sections (choose_sections rank_jump_nat prev_le price_height balanced_69200 weight_jet weight_idx weight_seed)
set_option maxHeartbeats 4700000
set_option maxRecDepth 30000
local notation "CapA" => (![3119999,276799] : Fin 2 → ℕ)
local notation "CapD" => (92151602049024 * ∏ i, ((CapA i:ℚ)+1))

def Coherent (l : Lens τ ι ν) :=
  ∃ o : (ι ⊕ ν) ≃ Fin 2, Aligned slots l.u l.e o ∧ l.lim = rest o CapA

def localMass (U₁ : System) := 6*(finrank Ω U₁:ℚ)/CapD

private theorem exposed_section
    {d : ℕ → ℕ} {U₁ U₂ : System} (o : (ι ⊕ ν) ≃ Fin 2)
    (hlim : l₀.lim = rest o CapA)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π U₁) (l₀.n+2) x d)
    (hd : 69200 * (l₀.n+1).factorial * finrank Ω U₁ ≤
          69200 * (l₀.n+1).factorial * finrank Ω U₂ +
          103 * (∏ i, (gone o CapA i + 1)) * d (l₀.n+1)) :
    localMass U₁ ≤ localMass U₂ + ((l₀.n+2:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1) := by
  have hs : 6*d 0*(∏ i, (gone o CapA i + 1)) =
    ((l₀.n+1)+1)*(l₀.n+1).factorial*(92151602049024*(∏ i, (CapA i+1))) := by
    rw [p.volume, hlim, prod_split o CapA,
      show (l₀.n+2).factorial = (l₀.n+1+1)*(l₀.n+1).factorial from Nat.factorial_succ _]
    ring
  have zz := rank_jump_nat (p.stage.positive 0 (Nat.zero_le _)) hd hs
    (Finset.prod_pos fun _ _ => Nat.succ_pos _)
  change localMass U₁ ≤ localMass U₂ + ((l₀.n+1+1:ℕ):ℚ)*(103/69200)*ratio d (l₀.n+1)
  rw [Nat.cast_add, Nat.cast_one]
  simpa only [localMass, ratio, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using zz

theorem section_bound (hco : l₀.Coherent)
    (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C)
    (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 CapA) (hjt : j₀ ≤ N.T)
    (hx : 0 < x) (hrank : x ≤ localMass (N.V j₀))
    (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (hprice : ∀ i ∈ U₀, Q.f*w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) (hr : l₀.Rebates Q U₀ M w)
    {W a₀ T : ℚ} {I : Finset κ} (rate : SharpRate Q (l₀.cutoff Q) W a₀ T)
    (hI : I ⊆ U₀) (hw₀ : W ≤ ∑ i ∈ I, w i) :
    SectionAt (l₀.n+2) x (j₀ / unitC C) (mean I w t) a₀ T := by
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  obtain ⟨o,hA,hlim⟩ := hco
  have hhlim : ∀ i, CapA i + 1 = 3120000 ∨ CapA i + 1 = 276800 := by
    intro i;fin_cases i <;> decide
  let r : τ → ℕ := fun x => Sum.elim (fun i : Fin 3 => ![88,43,0] i)
    (fun j => if CapA (o (.inl j))+1 = 3120000 then 4643 else 412) (l₀.u.symm x)
  have rx (i : Fin 3) : r (xSlot l₀.u i) = ![88,43,0] i := by simp [r,xSlot]
  have rs (i : ι) : r (seedSlot l₀.u i) =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by simp [r,seedSlot]
  obtain ⟨s,j,c,pair,mults,hg,hout,weights⟩ := choose_sections l₀.e r (J.image M)
    (by intro p h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact (hp' ⟨k,hk⟩).1.prime)
  let g : R := ∏ i ∈ s, Koala29.Sections.factor (l₀.e (.inl (j i))) (c i)
  have gj : wt (jetF slots) g = 131 := by
    unfold g
    rw [weights _ (jetF_add slots), weight_jet hA r, rx, rx, rx];rfl
  have gi : wt (idxF slots) g = 43 := by
    unfold g
    rw [weights _ (idxF_add slots), weight_idx hA r, rx, rx];rfl
  have gs (i : ι) : wt (seedF slots (o (.inl i))) g =
      if CapA (o (.inl i))+1 = 3120000 then 4643 else 412 := by
    unfold g
    rw [weights _ (seedF_add slots _), weight_seed hA r i]
    exact rs i
  let V := fun k : ℕ => discount (N.V j₀) (g^k)
  let L := fun k : ℕ => if k = 0 then x else localMass (V k)
  refine ⟨L,if_pos rfl,?_,?_⟩
  · have hzero : V 672 = ⊥ := (hA.box_scaled hhlim hg gj gi gs hbox (le_refl 672)).2.1 rfl
    change localMass (V 672) = 0
    rw [hzero,localMass,finrank_bot,Nat.cast_zero,mul_zero,zero_div]
  intro k hk
  by_cases h : L k ≤ L (k+1)
  · exact Or.inl h
  right
  have hL : L k ≤ localMass (V k) := by
    by_cases he : k = 0
    · subst k
      have hz : V 0 = N.V j₀ := by
        ext f
        change g^0*f ∈ N.V j₀ ↔ f ∈ N.V j₀
        simp
      simpa only [L,if_pos rfl,hz] using hrank
    simp [L,he]
  have hN : L (k+1) = localMass (V (k+1)) := by simp [L]
  have hM : 0 < localMass (V k) := by
    apply lt_of_le_of_lt _ ((lt_of_not_ge h).trans_le hL)
    rw [hN]
    unfold localMass
    exact div_nonneg (by positivity) (by positivity)
  obtain ⟨hv,_,hfit⟩ := hA.box_scaled hhlim hg gj gi gs hbox hk.le
  letI := (box_good slots Ω 88021 28892 CapA).2
  letI : Module.Finite Ω (V k) := Submodule.finiteDimensional_of_le hv
  let _ : LinearOrder τ := LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
  obtain ⟨d,hd⟩ := hA.data MonomialOrder.lex l₀.card hv hM le_rfl
  have discountAB (a b : ℕ) (h₁ : a*(88+43+0) ≤ b*88024)
      (h₂ : a*(43+2*0) ≤ b*28896)
      (h₃ : ∀ i, a*(if CapA (o (.inl i))+1 = 3120000 then 4643 else 412) ≤ b*(CapA (o (.inl i))+1)) :
      a*(l₀.n+1).factorial * finrank Ω (V k) ≤
        a*(l₀.n+1).factorial * finrank Ω (discount (V k) g) +
        b*(∏ i, (gone o CapA i + 1)) * d (l₀.n+1) := by
    have hab := Koala29.Sections.balanced l₀.u (rest o CapA) s j
      (fun i => algebraMap Ω Fν (c i)) (a:=a) (b:=b)
      (by rw [mults,mults,mults,rx,rx,rx];exact h₁)
      (by rw [mults,mults,rx,rx];exact h₂)
      (by intro i;rw [mults,rs];exact h₃ i)
    exact hA.discount_rank (n:=l₀.n+1) (a:=a) (b:=b)
      (V:=V k) (H:=paddedBox l₀.u Fν (rest o CapA)) (d:=d)
      MonomialOrder.lex hv s j c l₀.card hd.stage pair hab
  have dh := discountAB 69200 103 (by decide) (by decide)
    (by intro i;rcases hhlim (o (.inl i)) with hi|hi <;> rw [hi] <;> decide)
  have hnext : discount (V k) g = V (k+1) := by
    ext f
    change g^k*(g*f) ∈ N.V j₀ ↔ g^(k+1)*f ∈ N.V j₀
    rw [pow_succ,mul_assoc]
  change 69200 * (l₀.n+1).factorial * finrank Ω (V k) ≤
    69200 * (l₀.n+1).factorial * finrank Ω (discount (V k) g) +
    103 * (∏ i, (gone o CapA i + 1)) * d (l₀.n+1) at dh
  rw [hnext] at dh
  have p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (V k))
      (l₀.n+2) (localMass (V k)) d := by rw [hlim]; exact hd
  have step := l₀.exposed_section o hlim p dh
  have inside : V k ≤ boxSpace slots Ω 88021 28892 limits := by
    intro f hf
    obtain ⟨ha,hb,he⟩ := (box_mem slots).mp (hv hf)
    refine (box_mem slots).mpr ⟨ha,hb,fun n => (he n).trans ?_⟩
    fin_cases n <;> decide
  have hpw (i : J) : g^k ∉ M i := fun z =>
    hout (M i) (mem_image_of_mem M i.property) ((hp' i).1.prime.mem_of_pow_mem k z)
  have scaled : Q.ScaledLayer (1-(k:ℚ)/672) ℕ (l₀.cutoff Q) (ratio d 1) (ratio d 2)
      I w t count (localMass (V k)) (j₀ / unitC C) := by
    apply Motion.ScaledLayer.inclusion hj' (fun i hi hn => by
      by_contra hh;exact hn (mem_filter.mpr ⟨hi,hh⟩))
    exact l₀.section_tight (M:=fun i : J => M i) (ax:=fun i => ax i)
      thin minY q hs hm p hjt hM inside (pow_ne_zero k hg) le_rfl
      (fun i _ => hpw i)
      (by have hkk : (k:ℚ) < 672 := by exact_mod_cast hk
          linarith only [hkk])
      (by rw [hlim];exact hfit)
      (fun i _ m _ he => Subtype.ext (hn i (hU i.property) (hne i)
        m (hU m.property) (hne m) he))
      (fun i => (hp' i).1) (fun i _ => (hp' i).2.1) (fun i _ => (hp' i).2.2.1)
      (l₀.rebate_lift hr hU) (hc.lift hU) (fun i _ => (hp' i).2.2.2)
  have hz := scaled.moving rate (fun i hi => hw i (hI hi)) hw₀ (fun i hi => hprice i (hI hi))
  have hkx := scaled.1.pos
  have hd' := Q.good
  rw [hm.size] at hd'
  unfold GoodDim at hd'
  have hpr := prev_le (n:=l₀.n+2) (q:=ratio d) hd' hkx (p.hodge 1 (by omega))
  refine ⟨ratio d 1, ratio d 2 / ratio d 1, hkx, scaled.2.1,
    div_nonneg scaled.1.nonneg hkx.le, ?_, price_height hkx hz⟩
  rw [hN]
  exact hL.trans (step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpr (by positivity))))


structure TightSource (l₀ : Lens τ ι ν) (N : Net Ω (Fin 5)) (C : ℕ) (Q : Motion)
    {μ : ℚ} (rows : Layers μ) {κ : Type} (U₀ : Finset κ) (w t count : κ → ℚ) : Prop where
  nonneg : ∀ i ∈ U₀, 0 ≤ w i
  time : ∀ i ∈ U₀, 0 ≤ t i
  price : ∀ i ∈ U₀, Q.f*w i ≤ count i
  layer : ∀ I ⊆ U₀, 0 < (∑ i ∈ I, w i) → ∀ i < rows.n, 0 < rows.R i →
    ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T → (j:ℚ)/unitC C = rows.level i →
      LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
        Q.SharpLayer ℕ (l₀.cutoff Q) (ratio d 1) (ratio d 2) I w t count (rows.R i) (rows.level i)

  sectioned : l₀.Coherent →
    (∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 CapA) →
    (∀ i < rows.n, 0 < rows.R i → ∃ j : ℕ, j ≤ N.T ∧ (j:ℚ)/unitC C = rows.level i ∧
      rows.R i ≤ localMass (N.V j)) →
    ∀ {W a T : ℚ} {I : Finset κ}, SharpRate Q (l₀.cutoff Q) W a T →
      I ⊆ U₀ → W ≤ ∑ i ∈ I, w i → ∀ i < rows.n, 0 < rows.R i →
      SectionAt (l₀.n+2) (rows.R i) (rows.level i) (mean I w t) a T

theorem source_tight (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) (hr : l₀.Rebates Q U₀ M w) : l₀.TightSource N C Q rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_,?_⟩
  intro I hI _ i hi hR
  intro j d hj he hd
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.SharpLayer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.layer_tight (M:=fun k : J => M k) (ax:=fun k => ax k) thin minY q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (l₀.rebate_lift hr hU) (hc.lift hU) (fun k _ => (hp' k).2.2.2)
  intro hco hb hl W a T I rate hI hw₀ i hi hR
  obtain ⟨j,hj,he,hj'⟩ := hl i hi hR
  rw [←he]
  exact l₀.section_bound hco thin minY q hs hm (hb j) hj hR hj'
    hw hprice hn hp hc hr rate hI hw₀
end Lens
end Iris71.Geo
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace Iris71.Certificate
structure DualRate where
  d : ℕ
  y : ℕ
  second : ℕ
  quad : ℕ
  u : ℕ
  v : ℕ
  m : ℕ
  b : ℕ
  cross : ℕ
  base : ℕ
  static : ℕ
  gain : ℕ := 1000
structure DualRate.Valid (C : DualRate) (P : Motion) (S : ℕ) (cut : ℚ) : Prop where
  den : 0 < C.d
  volume : P.E*P.V ≤ rat C.d C.second
  degree : rat C.d C.y ≤ P.Y
  quadratic : P.E^2*P.V ≤ rat C.d C.quad * (P.E-1)
  heavy : 3 ≤ P.E
  positive : 0 < cut
  intercept : P.E ≤ rat S C.u * P.Y * (P.E+1)
  slope : 2*P.E*P.V*P.Y^2 ≤ rat (S*S) C.v * P.Y * (P.E+1)
  intercept' : 1 ≤ rat S C.m * P.Y * cut
  slope' : P.V*P.Y^2*cut^2 ≤ rat (S*S) C.b * P.Y * cut
  transition : P.E ≤ rat C.d C.cross * (P.E-1)
  limit : P.C ≤ rat C.d C.base * P.L
  length : 0 ≤ P.L
  cubic : P.A*P.C^3 ≤ P.f * rat C.d C.static
  save : rat 1000 C.gain ≤ P.gain
  ceiling : 2*P.E*P.V*P.Y ≤ 2 * rat C.d C.second * rat C.d (C.y+1)
-- [ag1 esp_quinticrows_nat: dualRate]
private theorem dr_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem dr_mul (a b : ℕ) : Nat.mul a b = a * b := rfl

def DualRate.check (C : DualRate) (S W a T : ℕ) : Bool :=
  let s2 := Nat.mul S S
  let s3 := Nat.mul s2 S
  let a2 := Nat.mul a a
  let wcd := Nat.mul W C.d
  let aw := Nat.mul a W
  let ay := Nat.mul a C.y
  Nat.ble 1 W && Nat.ble 1 a && Nat.ble 1 T &&
  Nat.ble (Nat.mul C.second s3) (Nat.mul (Nat.mul T T) wcd) &&
  ((Nat.ble (Nat.mul S C.d) ay &&
    Nat.ble (Nat.mul C.quad s3) (Nat.mul wcd a2) &&
    ((Nat.ble (Nat.add (Nat.mul C.u W) C.v) aw &&
      Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw) ||
     Nat.ble (Nat.mul C.cross S) ay)) ||
   (Nat.ble (9*S*C.d) (10*a*C.y) &&
    Nat.ble (1000*S*C.d) (a*C.y*C.gain) &&
    Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw &&
    Nat.ble (2*C.second*S^3*C.y + W*a*S*C.d^2) (2*W*a^2*C.y*C.d) &&
    Nat.ble (2*C.second*(C.y+1)*S^2) (W*a*C.d^2))) &&
  Nat.ble (Nat.mul C.base S) (Nat.mul a C.d) &&
  Nat.ble (Nat.mul C.static (Nat.mul s3 S)) (Nat.mul (Nat.mul a2 a) wcd)
variable {C : DualRate} {S W a T : ℕ} {P : Motion} {cut : ℚ}
theorem slope_bound {u v : ℕ} (hS : 0 < S) (h : u*W+v ≤ a*W) :
    rat S u * rat S W + rat (S*S) v ≤ rat S a * rat S W := by
  have hs : (0:ℚ) < S := by exact_mod_cast hS
  have hv := Nat.cast_le (α := ℚ) |>.mpr h
  unfold rat
  push_cast at hv ⊢
  field_simp
  linarith only [hv]
private theorem DualRate.check_boost (hS : 0 < S) (HC : C.Valid P S cut)
    (hW : 0 < W) (ha : 0 < a)
    (h : 9*S*C.d ≤ 10*a*C.y ∧ 1000*S*C.d ≤ a*C.y*C.gain ∧
      C.m*W+C.b ≤ a*W ∧
      2*C.second*S^3*C.y + W*a*S*C.d^2 ≤ 2*W*a^2*C.y*C.d ∧
      2*C.second*(C.y+1)*S^2 ≤ W*a*C.d^2) :
    Gap.Boost P.E (rat S W/(P.V*P.Y^2)) (rat S a*P.Y) cut P.gain := by
  obtain ⟨ho,hs,hm,hx,hb⟩ := h
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  have hy := P.degree
  have hv := P.volume
  have hA := rat_pos hS ha
  have hW' := rat_pos hS hW
  have hy₀ := mul_le_mul_of_nonneg_left HC.degree hA.le
  have one : (9:ℚ)/10 ≤ rat S a * rat C.d C.y := by
    unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr ho
    push_cast at hh
    linarith only [hh]
  refine ⟨one.trans hy₀, ?_, ?_, ?_, ?_⟩
  · calc
      1 ≤ rat S a * rat C.d C.y * rat 1000 C.gain := by
        unfold rat
        field_simp
        have hh := Nat.cast_le (α := ℚ) |>.mpr hs
        push_cast at hh ⊢
        linarith only [hh]
      _ ≤ _ := mul_le_mul hy₀ HC.save (by unfold rat; positivity) (mul_nonneg hA.le hy.le)
  · have hc := HC.positive
    have hu := slope_bound hS hm
    have h₀ := mul_le_mul_of_nonneg_right HC.intercept' hW'.le
    have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ P.Y*cut by positivity)
    field_simp
    linarith only [h₀,h₁,HC.slope']
  · have hx' : 2 * rat C.d C.second * rat C.d C.y + rat S W * rat S a ≤
        2 * rat S W * rat S a ^ 2 * rat C.d C.y := by
      unfold rat
      field_simp
      have hh := Nat.cast_le (α := ℚ) |>.mpr hx
      push_cast at hh
      linarith only [hh]
    have hCy : 0 < rat C.d C.y := by
      by_contra! hn
      linarith only [one, mul_nonpos_of_nonneg_of_nonpos hA.le hn]
    have h₁ : 2 * P.E * P.V * rat C.d C.y + rat S W * rat S a ≤
        2 * rat S W * rat S a ^ 2 * rat C.d C.y := by
      linarith only [hx',mul_le_mul_of_nonneg_right HC.volume hCy.le]
    have hbase : 2*P.E*P.V ≤ 2 * rat S W * rat S a ^ 2 := by
      apply le_of_mul_le_mul_right _ hCy
      linarith only [h₁,mul_nonneg hW'.le hA.le]
    have step := mul_nonneg (sub_nonneg.mpr hbase) (sub_nonneg.mpr HC.degree)
    have hY : 2*P.E*P.V*P.Y + rat S W*rat S a ≤ 2*rat S W*rat S a^2*P.Y := by
      linarith only [step,h₁]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (show 0 < P.V * P.Y^2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hY hy.le]
  · have hb' : 2 * rat C.d C.second * rat C.d (C.y+1) ≤ rat S W * rat S a := by
      unfold rat
      field_simp
      have hh := Nat.cast_le (α := ℚ) |>.mpr hb
      push_cast at hh ⊢
      linarith only [hh]
    have hY : 2*P.E*P.V*P.Y ≤ rat S W * rat S a := by
      exact le_trans (by linarith only [HC.ceiling]) hb'
    rw [div_mul_eq_mul_div,le_div_iff₀ (show 0 < P.V * P.Y^2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hY hy.le]
theorem DualRate.check.sound (hS : 0 < S) (HC : C.Valid P S cut)
    (h : C.check S W a T = true) : SharpRate P cut (rat S W) (rat S a) (rat S T) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  have he := sub_pos.mpr P.heavy
  have hy := P.degree
  have hv := P.volume
  unfold DualRate.check at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, dr_add, dr_mul, and_assoc] at h
  obtain ⟨hW1,ha1,hT1,hq0,hcase,hb,hc0⟩ := h
  have hW : 0 < W := by omega
  have ha : 0 < a := by omega
  have hT : 0 < T := by omega
  have hq : C.second * S ^ 3 ≤ T ^ 2 * W * C.d := by
    rw [show C.second * S ^ 3 = C.second * (S * S * S) by ring,
        show T ^ 2 * W * C.d = T * T * (W * C.d) by ring]; exact hq0
  have hc : C.static * S ^ 4 ≤ a ^ 3 * W * C.d := by
    rw [show C.static * S ^ 4 = C.static * (S * S * S * S) by ring,
        show a ^ 3 * W * C.d = a * a * a * (W * C.d) by ring]; exact hc0
  have hA := rat_pos hS ha
  have hW' := rat_pos hS hW
  have hy₀ := mul_le_mul_of_nonneg_left HC.degree hA.le
  refine ⟨HC.heavy,hW',hA,rat_pos hS hT, HC.volume.trans ?_, ?_,⟨?_,?_⟩⟩
  · unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hq
    push_cast at hh
    linarith only [hh]
  · rcases hcase with ⟨hy',hq'0,hl⟩|boost
    · left
      have hq' : C.quad * S ^ 3 ≤ W * a ^ 2 * C.d := by
        rw [show C.quad * S ^ 3 = C.quad * (S * S * S) by ring,
            show W * a ^ 2 * C.d = W * C.d * (a * a) by ring]; exact hq'0
      refine ⟨?_,?_,?_⟩
      · apply le_trans _ hy₀
        unfold rat
        field_simp
        have hh := Nat.cast_le (α := ℚ) |>.mpr hy'
        push_cast at hh
        linarith only [hh]
      · have h₁ : rat C.d C.quad ≤ rat S W * rat S a^2 := by
          unfold rat
          field_simp
          have hh := Nat.cast_le (α := ℚ) |>.mpr hq'
          push_cast at hh
          linarith only [hh]
        have hh := HC.quadratic.trans (mul_le_mul_of_nonneg_right h₁ he.le)
        calc
          P.E^2 ≤ rat S W * rat S a^2 * (P.E-1) / P.V := (le_div_iff₀ hv).mpr hh
          _ = _ := by field_simp
      · rcases hl with hl|hl
        · left
          have hE : 0 < P.E := lt_trans zero_lt_one P.heavy
          have hc := HC.positive
          constructor
          · have hu := slope_bound hS hl.1
            have h₀ := mul_le_mul_of_nonneg_right HC.intercept hW'.le
            have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ P.Y*(P.E+1) by positivity)
            field_simp
            linarith only [h₀,h₁,HC.slope]
          have hu := slope_bound hS hl.2
          have h₀ := mul_le_mul_of_nonneg_right HC.intercept' hW'.le
          have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ P.Y*cut by positivity)
          field_simp
          linarith only [h₀,h₁,HC.slope']
        · right
          have h₁ : rat C.d C.cross ≤ rat S a * rat C.d C.y := by
            unfold rat
            field_simp
            have hh := Nat.cast_le (α := ℚ) |>.mpr hl
            push_cast at hh
            linarith only [hh]
          exact HC.transition.trans (mul_le_mul_of_nonneg_right (h₁.trans hy₀) he.le)
    · exact Or.inr (DualRate.check_boost hS HC hW ha boost)
  · have h₁ : rat C.d C.base ≤ rat S a := by
      exact (div_le_div_iff₀ hd hS').mpr (by exact_mod_cast hb)
    exact HC.limit.trans (mul_le_mul_of_nonneg_right h₁ HC.length)
  · apply HC.cubic.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ P.rate.le
    unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hc
    push_cast at hh
    linarith only [hh]
end Iris71.Certificate
end
namespace Iris71.Certificate.Interval

def mg0 : Motion :=
  ⟨3,(15959/1000),(179983597752/1332089297027),(95307986/24914673),(359044779565521/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg0 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2156280545857391139494,2300426581411732414946,24599787,9727676534956444,22587668,5981749139843208,1069589422407794015310,196025504168853739954,424589783367142790636,1000⟩
theorem okg0 : dg0.Valid mg0 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg0,mg0,rat]

def mh0 : Motion :=
  ⟨4,(15959/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(478726372754028/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh0 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2156280545857391139494,2300426581411732414946,31915335,7497924297152249,30116891,4486311854882406,1069589422407794015310,261367338891804986606,996470338668761958221,1000⟩
theorem okh0 : dh0.Valid mh0 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh0,mh0,rat]

def mg1 : Motion :=
  ⟨3,(8187/500),(179983597752/1332089297027),(95307986/24914673),(368381428698906/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg1 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2212352757558050160917,2356254979332347686669,24636606,9742236211465211,22587668,5981749139843208,1065044880967867828802,201122977959822741902,458581862446623207292,1000⟩
theorem okg1 : dg1.Valid mg1 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg1,mg1,rat]

def mh1 : Motion :=
  ⟨4,(8187/500),(179983597752/1332089297027),(3389035031273/1149396914400),(491175238265208/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh1 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2212352757558050160917,2356254979332347686669,31963104,7509146643193616,30116891,4486311854882406,1065044880967867828802,268163970613096989202,1076246395180927219166,1000⟩
theorem okh1 : dh1.Valid mh1 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh1,mh1,rat]

def mg2 : Motion :=
  ⟨3,(3511/200),(179983597752/1332089297027),(95307986/24914673),(78990301463409/33302232425675),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg2 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2371922111819443665256,2515197382844478015316,24732373,9780105993736776,22587668,5981749139843208,1060404711567502265177,215629282892676696842,565138659345063893521,1000⟩
theorem okg2 : dg2.Valid mg2 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg2,mg2,rat]

def mh2 : Motion :=
  ⟨4,(3511/200),(179983597752/1332089297027),(3389035031273/1149396914400),(105320401951212/33302232425675),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh2 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2371922111819443665256,2515197382844478015316,32087350,7538336014324684,30116891,4486311854882406,1060404711567502265177,287505710523568929122,1326324686398389775773,1000⟩
theorem okh2 : dh2.Valid mh2 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh2,mh2,rat]

def mg3 : Motion :=
  ⟨3,(3219/200),(179983597752/1332089297027),(95307986/24914673),(72420900145461/33302232425675),11,(1280599063616191/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg3 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2174656017643631204346,2318720675983719392775,24612050,9732525770162146,22587668,5981749139843208,1066247101689301093078,197696001603966473123,438999108311547900270,1000⟩
theorem okg3 : dg3.Valid mg3 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg3,mg3,rat]

def mh3 : Motion :=
  ⟨4,(3219/200),(179983597752/1332089297027),(3389035031273/1149396914400),(96561200193948/33302232425675),11,(1280599063616191/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh3 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2174656017643631204346,2318720675983719392775,31931245,7501662003514172,30116891,4486311854882406,1066247101689301093078,263594668805288630830,1030287602931392211854,1000⟩
theorem okh3 : dh3.Valid mh3 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh3,mh3,rat]

def mg4 : Motion :=
  ⟨3,(10751/1000),(179983597752/1332089297027),(95307986/24914673),(241875457428969/166511162128375),11,(1553570959901679/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dg4 : DualRate := ⟨1000000000000000000000,3825375753476676173915,1452608067454903950166,1601578231279630024432,23916628,9457529879238536,22587668,5981749139843208,1102553584247769459543,132055278859536722743,158728603486371476629,1000⟩
theorem okg4 : dg4.Valid mg4 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg4,mg4,rat]

def mh4 : Motion :=
  ⟨4,(10751/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(322500609905292/166511162128375),11,(1553570959901679/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,(1000/1000)⟩
def dh4 : DualRate := ⟨1000000000000000000000,2948533260194212332748,1452608067454903950166,1601578231279630024432,31029017,7289699941991699,30116891,4486311854882406,1102553584247769459543,176073705146048963657,372520374885506949184,1000⟩
theorem okh4 : dh4.Valid mh4 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh4,mh4,rat]
end Iris71.Certificate.Interval
end UnitQuinticKinetics

section UnitQuinticFlight
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Tangent
variable {x y r R a T L X₀ U m k g α β : ℚ}

theorem pair (x y : ℚ) : 4*x*y ≤ (x+y)^2 := by
  linarith only [sq_nonneg (x-y)]

theorem four {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    256*x*y*z^2 ≤ (x+y+2*z)^4 := by
  have h₁ := mul_le_mul_of_nonneg_right (pair x y) (sq_nonneg (8*z))
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 4*(x+y)*(2*z) by positivity) (pair (x+y) (2*z)) 2
  linarith only [h₁,h₂]

theorem five {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3125*x*y*z^3 ≤ (x+y+3*z)^5 := by
  have h₁ := mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
  have h₂ := mul_nonneg (sq_nonneg (x+y-2*z))
    (show 0 ≤ 4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
  linarith only [h₁,h₂]

theorem support (n : ℕ) (hn : n=2 ∨ n=3)
    (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hX : 0 < X₀) (hU : 0 < U) (hm : 0 ≤ m)
    (hroot : X₀*U*m^n ≤ R) (hvol : R ≤ x*y*(r/x)^n) :
    (n+2:ℚ)*m ≤ m*x/X₀ + m*y/U + n*(r/x) := by
  have h := hroot.trans hvol
  have hp : m^(n+2) ≤ (m*x/X₀)*(m*y/U)*(r/x)^n := by
    calc
      _ = m^2/(X₀*U)*(X₀*U*m^n) := by rw [pow_add];field_simp
      _ ≤ m^2/(X₀*U)*(x*y*(r/x)^n) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  rcases hn with rfl|rfl
  · norm_num at hp ⊢
    have h₁ := four (x:=m*x/X₀) (y:=m*y/U) (z:=r/x) (by positivity) (by positivity) (by positivity)
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    linarith only [hp,h₁]
  · norm_num at hp ⊢
    have h₁ := five (x:=m*x/X₀) (y:=m*y/U) (z:=r/x) (by positivity) (by positivity) (by positivity)
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    linarith only [hp,h₁]

theorem plane (n : ℕ) (hn : n=2 ∨ n=3)
    (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hX : 0 < X₀) (hU : 0 < U) (hm : 0 ≤ m)
    (hroot : X₀*U*m^n ≤ R) (hvol : R ≤ x*y*(r/x)^n)
    (hT : 0 < T) (hk : 0 < k)
    (hcost : (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r))
    (hα : (n:ℚ)*motionSlope a T k+T*m/X₀ ≤ 2*n*k*α)
    (hβ : T*m/U ≤ 2*n*k*β) :
    2*n*k*(L-a) + (n+2:ℚ)*T*m ≤ 2*n*k*(α*x+β*y) := by
  have h₁ := support n hn hx hy hr hX hU hm hroot hvol
  have h₂ := motion_tangent hT hk.le hx hcost
  simp only [div_eq_mul_inv] at h₁ h₂ hα hβ
  linarith only [mul_le_mul_of_nonneg_left h₁ hT.le,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hα hx.le,mul_le_mul_of_nonneg_right hβ hy]

def capThree (α β g : ℚ) :=
  min (α+β) (min (4*g*β+max 0 (α-3*β)) ((4*g*α+max 0 (3*β-α))/3))
def capFour (α β g : ℚ) :=
  β + α*g + max 0 (α-4*β)*min (1-g) (1/4)

lemma mul_step {c z : ℚ} (hz : 0 ≤ z) (hz' : z ≤ 1) : c*z ≤ max 0 c :=
  calc
    _ ≤ max 0 c*z := mul_le_mul_of_nonneg_right (le_max_right _ _) hz
    _ ≤ max 0 c := mul_le_of_le_one_right (le_max_left ..) hz'

theorem three_le (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (h : 3*x+y ≤ 4*g) : α*x+β*y ≤ capThree α β g := by
  refine le_min (add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')) (le_min ?_ ?_)
  · linarith only [mul_le_mul_of_nonneg_left h hb,mul_step (c:=α-3*β) hx hx']
  · linarith only [mul_le_mul_of_nonneg_left h ha,mul_step (c:=3*β-α) hy hy']

theorem four_le (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hg : g ≤ 1)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (h : 4*x+y ≤ 1+4*g) : α*x+β*y ≤ capFour α β g := by
  unfold capFour
  rcases le_total x g with h₀|h₀
  · have he := mul_nonneg (le_max_left 0 (α-4*β)) (le_min (sub_nonneg.mpr hg) (by norm_num : (0:ℚ) ≤ 1/4))
    linarith only [mul_le_mul_of_nonneg_left h₀ ha,mul_le_of_le_one_right hb hy',he]
  · have he := mul_le_mul (le_max_right 0 (α-4*β))
      (show x-g ≤ min (1-g) (1/4) from le_min (by linarith) (by linarith))
      (sub_nonneg.mpr h₀) (le_max_left ..)
    linarith only [mul_le_mul_of_nonneg_left h hb,he]
end Iris71.Certificate.Tangent
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Tangent
variable {x y r R a T L X₀ U m k g α β v z : ℚ}

/-- One rational supporting plane for either dimension. No inverse radicals are evaluated in Lean. -/
structure Face (n : ℕ) (ρ a T g L X₀ U m k α β : ℚ) : Prop where
  dim : n=2 ∨ n=3
  low : 0 < X₀
  high : 0 < U
  nonneg : 0 ≤ m
  radius : X₀*U*m^n ≤ ρ
  scale : 0 < k
  left : 0 ≤ α
  right : 0 ≤ β
  slope : (n:ℚ)*motionSlope a T k+T*m/X₀ ≤ 2*n*k*α
  price : T*m/U ≤ 2*n*k*β
  pay : 2*n*k*(a + (if n=2 then capThree α β g else capFour α β g) - L) ≤ (n+2:ℚ)*T*m

variable {n : ℕ} {ρ : ℚ}
theorem Face.sound (f : Face n ρ a T g L X₀ U m k α β)
    (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hT : 0 < T)
    (hvol : ρ ≤ x*y*(r/x)^n)
    (hc : α*x+β*y ≤ if n=2 then capThree α β g else capFour α β g)
    (hcost : (max 0 (v-a*(1-x)))^2 ≤ T^2*(x^2-r)) :
    v ≤ L := by
  have hn : 0 < (n:ℚ) := by rcases f.dim with he|he <;> norm_num [he]
  have hk := f.scale
  have h := plane n f.dim hx hy hr f.low f.high f.nonneg f.radius hvol hT hk hcost f.slope f.price
  have hp : (0:ℚ) < 2*n*k := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,f.pay,mul_le_mul_of_nonneg_left hc hp.le]

theorem Face.base {P : Residual4 R} {V : Residual3 R}
    (f : Face 2 ρ a T g L X₀ U m k α β)
    (hR : 0 < R) (hρ : ρ ≤ R) (hT : 0 < T) (hg : P.r₁ ≤ g)
    (hc : R ≤ min 1 (4*P.r₁-3*V.r₁)*V.r₃)
    (hcost : (max 0 (v-a*(1-V.r₁)))^2 ≤ T^2*(V.r₁^2-V.r₂)) :
    v ≤ L := by
  let y := min 1 (4*P.r₁-3*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR.trans_le hc) (V.pos₃ hR).le
  have hh : 3*V.r₁+y ≤ 4*g := by
    linarith only [hg,show y ≤ 4*P.r₁-3*V.r₁ from min_le_right ..]
  have hx := V.pos₁ hR
  refine f.sound hx hy.le (V.pos₂ hR).le hT ?_
    (three_le hx.le V.bound hy.le (min_le_left ..) f.left f.right hh) hcost
  calc
    _ ≤ y*V.r₃ := hρ.trans hc
    _ ≤ V.r₁*y*(V.r₂/V.r₁)^2 := by
      field_simp
      linarith only [V.hodge₂]

theorem Face.other {P V : Residual4 R}
    (f : Face 3 ρ a T g L X₀ U m k α β)
    (hR : 0 < R) (hρ : ρ ≤ R) (hT : 0 < T) (hg : P.r₁ ≤ g) (hg' : g ≤ 1)
    (hc : R ≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
    (hcost : (max 0 (v-a*(1-V.r₁)))^2 ≤ T^2*(V.r₁^2-V.r₂)) :
    v ≤ L := by
  let y := min 1 (1+4*P.r₁-4*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR.trans_le hc) (hR.le.trans V.rank₄)
  have hh : 4*V.r₁+y ≤ 1+4*g := by
    linarith only [hg,show y ≤ 1+4*P.r₁-4*V.r₁ from min_le_right ..]
  have hx := V.toResidual3.pos₁ hR
  have hr := V.toResidual3.pos₂ hR
  have hz := V.toResidual3.pos₃ hR
  refine f.sound hx hy.le hr.le hT ?_
    (four_le V.bound hy.le (min_le_left ..) hg' f.left f.right hh) hcost
  have hv : V.r₁^2*V.r₄ ≤ V.r₂^3 := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = V.r₁^2*(V.r₂*V.r₄) := by ring
      _ ≤ V.r₁^2*V.r₃^2 := mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
      _ = (V.r₁*V.r₃)^2 := by ring
      _ ≤ (V.r₂^2)^2 := pow_le_pow_left₀ (mul_nonneg hx.le hz.le) V.hodge₂ _
      _ = _ := by ring
  calc
    _ ≤ y*V.r₄ := hρ.trans hc
    _ ≤ V.r₁*y*(V.r₂/V.r₁)^3 := by
      field_simp
      linarith only [hv]
end Iris71.Certificate.Tangent
end

section
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Iris71.Geo.Lens
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open MvPolynomial (degreeOf pderiv rename)
open Iris71.Geo.Transverse
theorem flight_thin : baseProjection.Thin := by
  intro f i
  change intrinsic _ ≤ 1 * intrinsic _ + 2*(intrinsic f-1*intrinsic f)
  simp
theorem project_thin (p : Projection) : p.lens.Thin := by
  intro f i
  let j := p.o (.inl 0)
  let C₀ : ℚ := 4*((rest p.o Atlas71.Physical.Revised.limits 0:ℚ)+1)
  have hd : (wt (seedF slots j) (minor f (pderiv i f)):ℚ) ≤ 2*(wt (seedF slots j) f:ℚ) :=
    by exact_mod_cast minorSeed f i j
  have hs : 0 < C₀ := by unfold C₀; positivity
  change p.rate _ ≤ 3/4 * intrinsic _ + 2*(p.rate f-3/4 * intrinsic f)
  unfold Projection.rate
  rw [add_sub_cancel_left]
  apply add_le_add_right
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hs.le
  linarith only [hd]

end Iris71.Geo.Lens
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
variable {G C M : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {z s : ℚ} {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop}
variable {F : Motion}

theorem WindowSurvey.inside (u : WindowSurvey N G C E rows) (a : ℕ) :
    N.V a ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.limits := by
  intro f hf
  obtain ⟨ha,hb,hc⟩ := (box_mem slots).mp (u.box a hf)
  refine (box_mem slots).mpr ⟨ha,hb,fun n => (hc n).trans ?_⟩
  fin_cases n <;> decide

/-- The zero ideal is reserved for the unassigned part of the count. -/
structure Register (N : Net Ω (Fin 5)) (C : ℕ) (E : ℚ) (i : Bin)
    (pool : Finset (Ideal R)) (b : Ideal R → Bool) (r : Ideal R → Entry) : Prop where
  time : ∀ P ∈ pool, value 215000 ≤ (r P).t
  stop : ∀ P ∈ pool, (r P).t ≤ value i.stop
  samples : ∀ P ∈ pool, 0 ≤ (r P).N
  idle : ∀ P ∈ pool, P = ⊥ → (r P).family = .base ∧ (r P).H = 0 ∧ (r P).J = 0
  parent : ∀ P ∈ pool, P ≠ ⊥ → Parent P (b P)
  start : ∀ P ∈ pool, P ≠ ⊥ → Early N C P (value 215000) (value i.gap) (r P).t
  jet : ∀ P ∈ pool, P ≠ ⊥ → (r P).G = multiplier (b P) E*degreeG P
  first : ∀ P ∈ pool, P ≠ ⊥ → (r P).H = firstProjection.actual E (b P) P
  second : ∀ P ∈ pool, P ≠ ⊥ → (r P).J = secondProjection.actual E (b P) P

namespace Register
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {l₀ : Lens τ ι ν}
theorem tight (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ F.Y) (hc : l₀.Compatible F E)
    (hz : Lens.Invoices F pool id (fun P => (r P).N))
    (w : Entry → ℚ)
    (reb : l₀.Rebates F pool id (fun P => w (r P)))
    (ha : ∀ P ∈ pool, w (r P) ≠ 0 → P ≠ ⊥ ∧ w (r P) = l₀.bill E (b P) P ∧
      l₀.Screen F P ∧ F.f * w (r P) ≤ (r P).N) :
    l₀.TightSource N C F rows pool (fun P => w (r P)) (fun P => (r P).t) (fun P => (r P).N) := by
  apply l₀.source_tight (M:=id) (ax:=b) thin minY ss.weights ss.scale hc ss.inside _ _ _ _ _ hz reb
  · intro P hp
    by_cases hw : w (r P) = 0
    · exact hw.ge
    obtain ⟨hn,he,_⟩ := ha P hp hw
    rw [he]
    exact l₀.nn ss.scale.large (reg.parent P hp hn)
  · intro P hp
    exact (Dual.val_nn _).trans (reg.time P hp)
  · intro P hp
    by_cases hw : w (r P) = 0
    · rw [hw,mul_zero]
      exact reg.samples P hp
    exact (ha P hp hw).2.2.2
  · exact fun _ _ _ _ _ _ h => h
  intro P hp hw
  obtain ⟨hn,he,hs,_⟩ := ha P hp hw
  exact ⟨reg.parent P hp hn,he,hs,(reg.start P hp hn).1⟩

theorem outer (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (hp : i.check = true) (p : Projection) (w : Entry → ℚ)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (ha : ∀ P ∈ pool, P ≠ ⊥ → w (r P) = p.actual E (b P) P)
    (hz : ∀ P ∈ pool, P = ⊥ → w (r P) = 0) :
    CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
      (fun P => w (r P)) (fun P => (r P).t) := by
  let U := pool.filter (· ≠ ⊥)
  have hv (P) (h : P ∈ U) := mem_filter.mp h
  have hc := p.coarse (U₀:=U) (M:=id) (f:=b) (t:=fun P => (r P).t) ss.weights ss.scale
    (Dual.val_nn 215000) (clock_range hp).1 hF (fun _ _ _ _ h => h)
    (fun P h => reg.parent P (hv P h).1 (hv P h).2)
    (fun P h => reg.start P (hv P h).1 (hv P h).2)
    (fun P h => reg.time P (hv P h).1)
  refine extend_coarse hc (fun P h => (ha P (hv P h).1 (hv P h).2).symm) ?_ ?_
  · intro P h hn
    exact hz P h (by by_contra h₀;exact hn (mem_filter.mpr ⟨h,h₀⟩))
  intro P h
  by_cases he : P = ⊥
  · exact (hz P h he).ge
  rw [ha P h he]
  exact p.actual_nn ss.scale.large (reg.parent P h he)

end Register
end Iris71.Geo
end
end
namespace Iris71
namespace Motion
open Finset
structure Timed (F : Motion) (cut : ℚ) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type} (I : Finset ι) (w t n : ι → ℚ) (z s c b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ w i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*w i ≤ n i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (z < L.level i → P.atClock (L.level i-z) s c b Q) ∧
      Alignment P mode U ∧
      F.SharpLayer ℕ cut U.r₁ U.r₂ J w t n (L.R i) (L.level i)

  sectionAt : ∀ {W a T : ℚ} {J : Finset ι}, SharpRate F cut W a T →
    J ⊆ I → W ≤ (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
      SectionAt ((if mode = 3 then 2 else 3)+1) (L.R i) (L.level i) (mean J w t) a T

end Motion
end Iris71
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
local instance tightBothInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

variable {z s c b Q : ℚ} {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {F : Motion}

theorem WindowSurvey.massWitness (ss : WindowSurvey N G C E tab) :
    ∀ i < tab.n, 0 < tab.R i → ∃ j : ℕ, j ≤ N.T ∧ (j:ℚ)/unitC C = tab.level i ∧
      tab.R i ≤ Lens.localMass (N.V j) := by
  intro i hi hR
  obtain ⟨j,he,hr⟩ := ss.raw i hi
  obtain ⟨k,d,hk,hk',_⟩ := ss.base.layer i hi hR
  have heq := he.trans hk'.symm
  rw [div_eq_div_iff ss.scale.fac.ne' ss.scale.fac.ne'] at heq
  have hjk : j = k := Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ss.scale.fac.ne' heq)
  exact ⟨j,hjk.symm ▸ hk,he,hr⟩

theorem WindowSurvey.tightBase (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : baseProjection.TightSource N C F tab I w t n) :
    F.Timed (baseProjection.cutoff F) 3 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderBoth,alignBoth,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.otherSynchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

theorem WindowSurvey.tightLeft (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : firstProjection.lens.TightSource N C F tab I w t n) :
    F.Timed (firstProjection.lens.cutoff F) 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderS,alignS,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.oppositeSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

end Iris71.Geo
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι : Type} {F : Motion} {mode n : ℕ} {m t₀ s δ b Q cut : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β : ℚ}

/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem Timed.stop (h : F.Timed cut mode L I weight t N t₀ s δ b Q)
    (rate : SharpRate F cut W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    {i : ℕ} (hi : i < L.n) (hR : 0 < L.R i) (hρ : ρ ≤ L.R i)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (cap : ∀ P : Residual4 (L.R i),
      (t₀ < L.level i → P.atClock (L.level i-t₀) s δ b Q) →
      z < L.level i-mean J weight t → P.r₁ ≤ g)
    (f : Face n ρ a T g z X₀ U m₀ k α β) :
    L.level i ≤ mean J weight t+z := by
  obtain ⟨P,V,hp,hlink,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hR
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw
    (fun j hj => h.price j (hJ hj))
  by_contra! hz
  have h₀ := cap P hp (by linarith only [hz])
  suffices L.level i-mean J weight t ≤ z by linarith only [this,hz]
  subst n
  cases hlink with
  | base V hv => exact Face.base f hR hρ rate.scale h₀ hv hc
  | left => exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
  | right V hv => exact Face.other f hR hρ rate.scale h₀ hg hv hc
end Iris71.Motion
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι : Type} {F : Motion} {mode n : ℕ} {m t₀ s δ b Q cut : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β v : ℚ}

def StrictCap (t₀ s δ b Q ρ v g : ℚ) : Prop :=
  ∀ {R w : ℚ}, ρ < R → v < w → ∀ P : Residual4 R,
    (t₀ < w → P.atClock (w-t₀) s δ b Q) → P.r₁ ≤ g

theorem cap_strict_one : StrictCap t₀ s δ b Q ρ v 1 := fun _ _ P _ => P.bound

theorem Timed.width (h : F.Timed cut mode L I weight t N t₀ s δ b Q)
    (rate : SharpRate F cut W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    (ht : mean J weight t ≤ z) (hρ : 0 ≤ ρ)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (hv : 0 ≤ v) (cap : StrictCap t₀ s δ b Q ρ v g)
    (f : Face n ρ a T g (v-z) X₀ U m₀ k α β) :
    L.Width ρ v := by
  refine ⟨hv,?_⟩
  intro i hi hr
  by_contra! hh
  have hc := h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
    (fun P hp _ => cap hr hh P hp) f
  linarith

def StrictRoute (n : ℕ) (t₀ s δ b Q ρ a T z v : ℚ) : Prop :=
  0 ≤ v ∧ ∃ g X₀ U m₀ k α β, g ≤ (1:ℚ) ∧ StrictCap t₀ s δ b Q ρ v g ∧
    Face n ρ a T g (v-z) X₀ U m₀ k α β

theorem Timed.average (h : F.Timed cut mode L I weight t N t₀ s δ b Q)
    (rate : SharpRate F cut W a T) (hn : n = if mode = 3 then 2 else 3)
    {D : ℕ} (hd : 0 < D) (x : ℕ → ℚ)
    (paths : ∀ j < D, L.Width (strip D j) (x j) ∨ StrictRoute n t₀ s δ b Q (strip D j) a T z (x j))
    (budget : ∑ j ∈ range D, x j < (D:ℚ)*m) :
    AtMass I weight t W z := by
  intro J hJ _ hw
  by_contra! hh
  apply not_le_of_gt budget
  apply L.integrate hd
  intro j hj
  rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
  · exact hw'
  exact h.width rate hJ hw hh.le (strip_nonneg _ _) hn hg hv hc hf
end Iris71.Motion
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Iris71.Certificate.Interval
open Iris71.Geo
structure Terms (E : ℚ) where
  g : Motion
  h : Motion
  gl : DualRate
  hl : DualRate
  gc : baseProjection.Compatible g E
  hc : firstProjection.lens.Compatible h E
  gm : baseProjection.coeff * 3 ≤ g.Y
  hm : firstProjection.lens.coeff * 3 ≤ h.Y
  limits : h.L = g.L
  amount : h.A = g.A
  gv : gl.Valid g 100000000 (baseProjection.cutoff g)
  hv : hl.Valid h 100000000 (firstProjection.lens.cutoff h)

def bill0 : Terms (15959/1000) where
  g := mg0
  h := mh0
  gl := dg0
  hl := dh0
  gc := by constructor <;> norm_num [mg0,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh0,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg0]
  hm := by norm_num [Projection.lens,mh0]
  limits := rfl
  amount := rfl
  gv := by
    convert okg0 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg0]
  hv := by
    convert okh0 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh0]

def bill1 : Terms (16374/1000) where
  g := mg1
  h := mh1
  gl := dg1
  hl := dh1
  gc := by constructor <;> norm_num [mg1,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh1,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg1]
  hm := by norm_num [Projection.lens,mh1]
  limits := rfl
  amount := rfl
  gv := by
    convert okg1 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg1]
  hv := by
    convert okh1 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh1]

def bill2 : Terms (17555/1000) where
  g := mg2
  h := mh2
  gl := dg2
  hl := dh2
  gc := by constructor <;> norm_num [mg2,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh2,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg2]
  hm := by norm_num [Projection.lens,mh2]
  limits := rfl
  amount := rfl
  gv := by
    convert okg2 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg2]
  hv := by
    convert okh2 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh2]

def bill3 : Terms (16095/1000) where
  g := mg3
  h := mh3
  gl := dg3
  hl := dh3
  gc := by constructor <;> norm_num [mg3,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh3,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg3]
  hm := by norm_num [Projection.lens,mh3]
  limits := rfl
  amount := rfl
  gv := by
    convert okg3 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg3]
  hv := by
    convert okh3 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh3]

def bill4 : Terms (10751/1000) where
  g := mg4
  h := mh4
  gl := dg4
  hl := dh4
  gc := by constructor <;> norm_num [mg4,baseProjection,topRate,Dual.V]
  hc := by constructor <;> norm_num [mh4,Projection.lens,topRate,Dual.V]
  gm := by norm_num [baseProjection,mg4]
  hm := by norm_num [Projection.lens,mh4]
  limits := rfl
  amount := rfl
  gv := by
    convert okg4 using 1
    norm_num [Lens.cutoff,baseProjection,topRate,mg4]
  hv := by
    convert okh4 using 1
    norm_num [Lens.cutoff,Projection.lens,topRate,mh4]
end Iris71.Certificate.Interval
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
variable {G C M : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop}
variable {a : Certificate.Interval.Terms E}

structure Screening {E : ℚ} (a : Certificate.Interval.Terms E)
    (pool : Finset (Ideal R)) (r : Ideal R → Entry) : Prop where
  invoices : Lens.Invoices a.g pool id (fun P => (r P).N)
  base : ∀ P ∈ pool, (r P).g ≠ 0 →
    baseProjection.Screen a.g P ∧ a.g.f * (r P).g ≤ (r P).N
  projected : ∀ P ∈ pool, (r P).h ≠ 0 →
    firstProjection.lens.Screen a.h P ∧ a.h.f * (r P).h ≤ (r P).N

structure FourSources {E : ℚ} (a : Certificate.Interval.Terms E) (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ}
    (rows : Layers (value M)) (i : Bin) (pool : Finset (Ideal R)) (r : Ideal R → Entry) : Prop where
  g : baseProjection.TightSource N C a.g rows pool (fun P => (r P).g)
    (fun P => (r P).t) (fun P => (r P).N)
  h : firstProjection.lens.TightSource N C a.h rows pool (fun P => (r P).h)
    (fun P => (r P).t) (fun P => (r P).N)
  B : CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
    (fun P => (r P).H) (fun P => (r P).t)
  J : CoarseSource rows (value 215000) (value i.gap) (E*Dual.V) pool
    (fun P => (r P).J) (fun P => (r P).t)
  jet : a.g.Timed (baseProjection.cutoff a.g) 3 rows pool (fun P => (r P).g)
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
  plane : a.h.Timed (firstProjection.lens.cutoff a.h) 5 rows pool (fun P => (r P).h)
    (fun P => (r P).t) (fun P => (r P).N)
    (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)

theorem Register.sources (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (loc : Located N C rows fees l i j) (bill : Screening a pool r)
    (sg : baseProjection.Rebates a.g pool id (fun P => (r P).g))
    (sh : firstProjection.lens.Rebates a.h pool id (fun P => (r P).h)) :
    FourSources a N C rows i pool r := by
  have hg := reg.tight ss Lens.flight_thin a.gm a.gc bill.invoices Entry.g sg (by
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Entry.g,(reg.idle P hp he).1]
      rfl
    refine ⟨hn,?_,bill.base P hp hw⟩
    unfold Entry.g at hw ⊢
    split_ifs at hw ⊢
    · exact reg.jet P hp hn
    contradiction)
  have inv : Lens.Invoices a.h pool id (fun P => (r P).N) := by
    intro F hf hu hs hcost I hI hi
    rw [a.amount]
    rw [a.limits] at hcost
    exact bill.invoices F hf hu hs hcost I hI hi
  have hh := reg.tight ss (Lens.project_thin firstProjection) a.hm a.hc inv Entry.h sh (by
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Entry.h,(reg.idle P hp he).1]
      rfl
    refine ⟨hn,?_,bill.projected P hp hw⟩
    unfold Entry.h at hw ⊢
    split_ifs at hw ⊢
    · exact reg.first P hp hn
    contradiction)
  exact ⟨hg,hh,reg.outer ss loc.valid firstProjection Entry.H ss.left reg.first
    (fun P hp he => (reg.idle P hp he).2.1),
    reg.outer ss loc.valid secondProjection Entry.J ss.right reg.second
      (fun P hp he => (reg.idle P hp he).2.2),
    ss.tightBase loc.lower hg,ss.tightLeft loc.lower hh⟩
end Iris71.Geo
end
end
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance tagShadowInf : Infinite (Generic 1) :=
  Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f F : R} {r : ℚ} {d : ℕ → ℕ}

/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def tagLoss (f : R) : ℚ :=
  3/4 * (staticFee slots f / spaceVolume) + (wt (seedF slots 1) f:ℚ)*88024/(4*276800)

theorem tagLoss_nn (f : R) : 0 ≤ tagLoss f :=
  add_nonneg (mul_nonneg (by norm_num) (div_nonneg (area_pos _ _) (by norm_num [spaceVolume])))
    (by positivity)

theorem tagLoss_mul (hc : c ≠ 0) (hf : f ≠ 0) :
    tagLoss (c*f) = tagLoss c + tagLoss f := by
  simp only [tagLoss,staticFee,area_formula,wt,
    sup_weight_mul_field _ (jetF_add slots) hc hf,
    sup_weight_mul_field _ (idxF_add slots) hc hf,
    sup_weight_mul_field _ (seedF_add slots 1) hc hf,Nat.cast_add]
  ring

theorem tagLoss_pow (hc : c ≠ 0) (n : ℕ) : tagLoss (c^n) = n*tagLoss c := by
  unfold tagLoss staticFee
  rw [area_formula,area_formula,wt_pow (jetF_add slots) hc,wt_pow (idxF_add slots) hc,
    wt_pow (seedF_add slots 1) hc]
  push_cast
  ring

theorem tagLoss_max (hf : f ∈ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits) :
    tagLoss f ≤ 88024 - (3/4 * (jetArea 3 3 / spaceVolume) + 88024/(4*276800)) := by
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  have h₁' : (wt (jetF slots) f:ℚ) ≤ 88021 := by exact_mod_cast h₁
  have h₂' : (wt (idxF slots) f:ℚ) ≤ 28892 := by exact_mod_cast h₂
  have h₃' : (wt (seedF slots 1) f:ℚ) ≤ 276799 :=
    by exact_mod_cast (show wt (seedF slots 1) f ≤ 276799 from h₃ 1)
  norm_num [tagLoss,staticFee,area_formula,spaceVolume]
  linarith only [h₁',h₂',h₃']

theorem tagLoss_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d) :
    ratio d 1 * 88024 = tagLoss f +
      (3/4 * (jetArea 3 3 / spaceVolume) + 88024/(4*276800)) := by
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₄ := unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
  have he : d 0 = spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₄
  rw [mul_div_right_comm] at ht₄
  unfold ratio
  rw [ht₄]
  simp only [tagLoss,staticFee,area_formula,Nat.cast_add]
  push_cast
  ring

theorem tag_forced_width (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits) (hF : F ≠ 0)
    (hd : ∀ f ∈ U, F ∣ f)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d) :
    p.four.r₁ * 88024 + tagLoss F ≤ 88024 := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsS Ω) U = ⊥ := by simp [liftSystem,hz]
    apply p.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  have hV := discount_ne hn hd
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hV
  let V := discount (discount U F) c
  have hm : multiple (F*c) V = U := by
    rw [show multiple (F*c) V = multiple F (multiple c V) from by
      apply le_antisymm
      · rintro _ ⟨g,hg,rfl⟩
        exact ⟨c*g,⟨g,hg,rfl⟩,(mul_assoc F c g).symm⟩
      rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,mul_assoc F c g⟩]
    rw [show multiple c V = discount U F from multiple_discount _ hdiv,
      multiple_discount _ hd]
  have hsub : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (divide_box slots hF (hv h))
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hsub
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hV hdiv)).choose
  have hh := tagLoss_width (d:=d) (r:=r) (mul_ne_zero hF hc) hpr hf ht
    (by rw [hm];exact p)
  have hcf : F*(c*f) ∈ U := hf
  have hk := tagLoss_max (hv hcf)
  rw [tagLoss_mul hF (mul_ne_zero hc ht.1),tagLoss_mul hc ht.1] at hk
  change ratio d 1 * 88024 + tagLoss F ≤ 88024
  linarith only [hk,hh,tagLoss_nn c]

variable {N : Net Ω (Fin 5)} {C D : ℕ} {z k : ℚ}
local notation "unitC" => Atlas71.Physical.factor

/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def TagShadow (N : Net Ω (Fin 5)) (C : ℕ) (z k : ℚ) : Prop :=
  ∀ {t : ℕ} {r : ℚ} {d : ℕ → ℕ}, t ≤ N.T →
  ∀ p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 r d,
    p.four.r₁ ≤ 1 - k*((t:ℚ)/unitC C - z)

theorem tag_shadow_of_force (hc : 0 < C) (hd : 0 < D) (hk : 0 ≤ k)
    (hcost : k*D ≤ tagLoss F*C)
    (hb : ∀ t, N.V t ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hn : F ≠ 0) (hf : ∀ i ≤ N.T, ∀ j : ℕ,
      z*unitC C + (j:ℚ)*D < i → ∀ f ∈ N.V i, F^(j+1) ∣ f) :
    TagShadow N C z k := by
  intro t r d ht p
  have hC : 0 < (C:ℚ) := by exact_mod_cast hc
  have hD : 0 < (D:ℚ) := by exact_mod_cast hd
  have hcu : 0 < unitC C := by unfold Atlas71.Physical.factor; positivity
  rcases le_or_gt ((t:ℚ)/unitC C) z with h|h
  · linarith only [p.four.bound,mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr h)]
  let y := ((t:ℚ)-z*unitC C)/D
  have hy : 0 < y := div_pos (sub_pos.mpr ((lt_div_iff₀ hcu).mp h)) hD
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hy).ne'
  have hj₁ : (j:ℚ) < y := Nat.lt_ceil.mp (by rw [hj]; omega)
  have hj₂ := Nat.le_ceil y
  rw [hj,Nat.cast_succ] at hj₂
  have hlt : z*unitC C + (j:ℚ)*D < t := by
    linarith only [(lt_div_iff₀ hD).mp hj₁]
  have hh := tag_forced_width (hb t) (pow_ne_zero (j+1) hn) (hf t ht j hlt) p
  rw [tagLoss_pow hn,Nat.cast_succ] at hh
  have hs := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hj₂) hk
  have hs' := mul_le_mul_of_nonneg_left hcost (show 0 ≤ (j:ℚ)+1 by positivity)
  have he : ((t:ℚ)/unitC C)*unitC C = t := div_mul_cancel₀ _ hcu.ne'
  unfold Atlas71.Physical.factor at *
  apply le_of_mul_le_mul_right _ hC
  linarith only [mul_le_mul_of_nonneg_right hh hC.le,hs,hs',congrArg (fun a : ℚ => k*a) he]

open DivisorBox
open Iris71.Certificate.Corridor (Bounded)
variable {G M : ℕ} {E : ℚ} {tab : Layers (Iris71.Dual.val M)}

theorem tagLoss_min (hx : 4 ≤ wt (jetF slots) F) (hy : 1 ≤ wt (idxF slots) F)
    (hb : 6 ≤ wt (seedF slots 1) F) : (304:ℚ)/100 ≤ tagLoss F := by
  have hx' : (4:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast hx
  have hy' : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast hy
  have hb' : (6:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast hb
  rw [tagLoss,staticFee,area_formula,spaceVolume]
  linarith only [hx',hy',hb']

/-- A divisor outside the two smaller tag classes reduces the first
    residual of the section in every subsequent layer. -/
theorem WindowSurvey.tagAlternative (ss : WindowSurvey N G C E tab)
    (b : Bounded N (z*unitC C) G C) :
    TagShadow N C z (304/100) ∨
    ∀ {F}, Force N (z*unitC C) C F → Slim F ∧
      (4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → wt (seedF slots 1) F ≤ 5) := by
  by_cases h : TagShadow N C z (304/100)
  · exact .inl h
  right
  intro F hf
  refine ⟨b.moving hf,?_⟩
  intro hx hy
  by_contra! h'
  exact h (tag_shadow_of_force ss.weights.pos ss.weights.pos (by norm_num)
    (mul_le_mul_of_nonneg_right (tagLoss_min hx hy h') (Nat.cast_nonneg _)) ss.box hf.1 hf.2)

variable {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {H : Motion}

/-- The pressure witness and this shadow witness may use different
    projections, so each estimate can be applied independently. -/
theorem WindowSurvey.tightTag (ss : WindowSurvey N G C E tab)
    (hs : TagShadow N C z k)
    (h : baseProjection.TightSource N C H tab I w t n)
    {J : Finset κ} (hJ : J ⊆ I) (hpos : 0 < ∑ j ∈ J, w j)
    {i : ℕ} (hi : i < tab.n) (hR : 0 < tab.R i) :
    ∃ (P : Residual4 (tab.R i)) (U : Residual3 (tab.R i)),
      P.r₁ ≤ 1-k*(tab.level i-z) ∧
      Motion.Alignment P 3 U ∧
      H.SharpLayer ℕ (baseProjection.cutoff H) U.r₁ U.r₂ J w t n (tab.R i) (tab.level i) := by
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
  have htop := hs hj u
  rw [he] at htop
  exact ⟨u.four,q.three,htop,.base q.three hc,h.layer J hJ hpos i hi hR j d hj he q⟩
end Iris71.Geo
end
end
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
def budget (n : ℕ) : ℚ := (n:ℚ)/10000000000000000
end Iris71.Certificate.Corridor.Auction
namespace Iris71.Residual4
variable {R s h u q Q x y z ρ d b D : ℚ} {P : Residual4 R}

lemma clock_short (hP : P.atClock u s d b Q) (hd : 0 < d) (hs : h ≤ s) (hl : d ≤ h)
    (hb : 0 < b) (hu : s < u) :
    P.atClock u h d b Q := by
  have h₀ := hd.trans_le hl
  have h₁ := h₀.trans_le hs
  have h₂ := h₁.trans hu
  have h₃ := hs.trans_lt hu
  have h₄ := hl.trans h₃.le
  unfold atClock at *
  rw [min_eq_right hu.le,min_eq_right h₄,mul_div_cancel_right₀ _ hd.ne',ite_eq_right hu.not_ge] at hP
  rw [min_eq_right h₃.le,min_eq_right h₄,mul_div_cancel_right₀ _ hd.ne',ite_eq_right h₃.not_ge]
  apply le_of_mul_le_mul_right _ h₁
  have hA := sub_nonneg.mpr P.step₂
  have hB := sub_nonneg.mpr P.step₃
  have hC := sub_nonneg.mpr P.step₄
  have hc : 0 ≤ (d+b)/(u+b) := by positivity
  have he : 0 ≤ b/(u+b) := by positivity
  have hm : 0 ≤ (h+b)/(u+b)*s-(s+b)/(u+b)*h := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div]
    exact div_nonneg (by linarith only [mul_le_mul_of_nonneg_right hs hb.le]) (by positivity)
  unfold post at *
  linarith only [mul_le_mul_of_nonneg_right hP h₀.le,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr P.bound),
    mul_nonneg hm hA,mul_nonneg hm (mul_nonneg hc hB),
    mul_nonneg hm (mul_nonneg hc (mul_nonneg he hC))]

/-- A test at the largest pre-cutoff permits the post-cutoff estimate
    at the smallest gap, without assuming continuity at the switch. -/
lemma atClock.restrict (hP : P.atClock u s d b Q) (hd : 0 < d) (hdD : d ≤ D)
    (hD : D ≤ h) (hs : h ≤ s) (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q)
    (hρ : 0 ≤ ρ) (hR : ρ < R) (hz : z^3 ≤ ρ^2) (hz₁ : z ≤ 1) (hz₂ : ρ ≤ z)
    (hx : 0 ≤ x) (hu : x < u)
    (hpre : x < s → earlyUpper (clockBand D b x) (b/(x+b)) z ρ ≤ q*x^2*min x D/D) :
    P.atClock u h D b Q := by
  have h₀ := hd.trans_le hdD
  have h₁ := h₀.trans_le hD
  have h₂ := h₁.trans_le hs
  have h₃ := hx.trans_lt hu
  have hd' := hP.widen h₃ h₂ hd hb.le (hq.le.trans hQ) hdD
  rcases lt_or_ge s u with hh|hh
  · exact clock_short hd' h₀ hs hD hb hh
  unfold atClock at hd'
  rw [min_eq_left hh,ite_eq_left hh] at hd'
  have hP' := (hd'.trans (P.early_cap hρ hR hz hz₁ hz₂ hx hu h₀ hb)).trans
    (hpre (hu.trans_le hh))
  exfalso
  apply hP'.not_gt
  apply (div_lt_div_iff_of_pos_right h₀).mpr
  have hx' := le_min hx h₀.le
  have hu' := lt_min h₃ h₀
  calc
    _ ≤ q*x^2*min u D := by gcongr
    _ < q*u^2*min u D := by gcongr
    _ ≤ Q*u^2*min u D := by gcongr
    _ = _ := by ring
end Iris71.Residual4
namespace Iris71.Certificate.Corridor.ExtraJet
open Residual4
set_option maxHeartbeats 2300000

structure Range where
  n : ℕ
  q : ℕ
  first : ℕ
  top : ℕ
  gap : ℕ

structure Valid (r : Range) (s d Q z : ℚ) : Prop where
  count : 0 < r.n
  active : 0 < r.q
  low : 215000 < r.top
  good : r.top-215000 ≤ r.first
  positive : 0 < d
  cap : d ≤ value (r.top-215000)
  price : rat 200 r.q ≤ Q
  prior : value r.first ≤ s
  limit : s ≤ value r.gap
  shade : z ≤ value (r.gap+215100)

structure Witness where
  kind : ℕ
  x : ℕ
  p : ℕ
  y : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  b : ℕ

def before (r : Range) (w : Witness) (a i : ℕ) :=
  w.x-215000 < r.gap →
  clockPre r.n 100000000 (r.top-215000) 170000 r.q 200 (w.x-215000) a i
instance (r : Range) (w : Witness) (a i : ℕ) : Decidable (before r w a i) := by
  unfold before;infer_instance

def Witness.test (r : Range) (m A T a : ℕ) (w : Witness) (i : ℕ) : Bool :=
  decide (215000 ≤ w.x) &&
  if w.kind = 0 then
    decide (before r w a i ∧ w.p ≤ 100000000 ∧ w.p^4*r.n ≤ i*100000000^4 ∧
      clockPost 100000000 r.first (r.top-215000) 170000 r.q 200 (max (w.x-215000) r.first) w.p)
  else if w.kind = 4 then decide (T ≤ A ∧ m+A ≤ w.x)
  else
    (decide (m ≤ w.x) && motionGTest r.n 100000000 A T (w.x-m) w.p w.u w.v w.b i) &&
    if w.kind = 3 then decide (100*100000000 + 304*(r.gap+215100) ≤ 100*w.p + 304*w.x)
    else decide (100000000 ≤ w.p ∨ before r w a i ∧
      clockTest r.n 100000000 r.first (r.top-215000) 170000 r.q 200 (w.x-215000) w.p w.y w.t i)

variable {r : Range} {w : Witness} {s d Q z R l : ℚ} {i m A T : ℕ}
variable {root : ℕ → ℕ} {P : Residual4 R}

lemma cap (h : Valid r s d Q z) (hZ : rankTest r.n 100000000 root = true)
    (hi : i < r.n) (hR : strip r.n i < R) (hx : value w.x < l) (ht : 215000 ≤ w.x)
    (hP : value 215000 < l → P.atClock (l-value 215000) s d (value 170000) Q)
    (hc : before r w (root i) i) :
    P.atClock (l-value 215000) (value r.first) (value (r.top-215000)) (value 170000) Q ∧
    (value (w.x-215000) < value r.first →
      earlyUpper (clockBand (value (r.top-215000)) (value 170000) (value (w.x-215000)))
        (value 170000 / (value (w.x-215000)+value 170000)) (value (root i)) (strip r.n i) ≤
      rat 200 r.q * value (w.x-215000)^2 * min (value (w.x-215000)) (value (r.top-215000)) /
        value (r.top-215000)) := by
  have hS : 0 < (100000000:ℕ) := by decide
  have hv := h.low
  have hd : 0 < r.top-215000 := by omega
  have hg := (rat_le hS).mpr h.good
  obtain ⟨hz,hz₁,hz₂⟩ := rankTest.sound h.count hS hZ hi
  have pre : value (w.x-215000) < s →
      earlyUpper (clockBand (value (r.top-215000)) (value 170000) (value (w.x-215000)))
        (value 170000 / (value (w.x-215000)+value 170000)) (value (root i)) (strip r.n i) ≤
      rat 200 r.q * value (w.x-215000)^2 * min (value (w.x-215000)) (value (r.top-215000)) /
        value (r.top-215000) := by
    intro hlt
    have hu : w.x-215000 < r.gap :=
      lt_of_not_ge fun he => (hlt.trans_le h.limit).not_ge ((rat_le hS).mpr he)
    simpa only [rat_min_cap hS] using
      clockPre.sound hS h.count (by decide) hd (by decide) hi hz (hc hu)
  have ht' := ((rat_le hS).mpr ht).trans_lt hx
  exact ⟨(hP ht').restrict h.positive h.cap hg h.prior (rat_pos hS (by decide))
    (rat_pos (by decide) h.active) h.price (strip_nonneg _ _) hR hz₂ (rat_one hS hz) hz₁
    (rat_nonneg _ _) (by rw [rat_sub ht];linarith only [hx]) pre,
    fun u => pre (u.trans_le h.prior)⟩

lemma pure (h : Valid r s d Q z) (hZ : rankTest r.n 100000000 root = true)
    (hi : i < r.n) (hR : strip r.n i < R) (hx : value w.x < l) (ht : 215000 ≤ w.x)
    (hP : value 215000 < l → P.atClock (l-value 215000) s d (value 170000) Q)
    (hc : before r w (root i) i) (hp : w.p ≤ 100000000)
    (hr : w.p^4*r.n ≤ i*100000000^4)
    (hh : clockPost 100000000 r.first (r.top-215000) 170000 r.q 200 (max (w.x-215000) r.first) w.p) :
    False := by
  have hS : 0 < (100000000:ℕ) := by decide
  have h₀ := h.low
  have hd : 0 < r.top-215000 := by omega
  have hs := hd.trans_le h.good
  obtain ⟨hz,hz₁,hz₂⟩ := rankTest.sound h.count hS hZ hi
  obtain ⟨ha,hb⟩ := cap h hZ hi hR hx ht hP hc
  have hv : ClockCheck (rat 200 r.q) (value r.first) (value (r.top-215000))
      (value 170000) (strip r.n i) (value (w.x-215000)) (value w.p) (value (root i)) := by
    refine ⟨rat_nonneg _ _,pow_fraction h.count hS hr,hz₂,rat_nonneg _ _,rat_one hS hp,
      hz₁,rat_one hS hz,hb,?_⟩
    unfold value
    rw [←rat_max hS]
    exact clockPost.sound (s:=r.first) (v:=r.q) (r:=200) (b:=170000) (u:=max (w.x-215000) r.first) hS (by decide) (by decide) hp hh
  have hu := clock_le ⟨P,ha⟩ (sub_pos.mpr (((rat_le hS).mpr ht).trans_lt hx))
    (rat_pos hS hs) (rat_pos hS hd) ((rat_le hS).mpr h.good) (rat_pos hS (by decide))
    (rat_pos (by decide) h.active) h.price (strip_nonneg _ _) hR hv
  change l - value 215000 ≤ rat 100000000 (w.x-215000) at hu
  rw [rat_sub ht] at hu
  unfold value at hx hu
  linarith only [hu,hx]
end Iris71.Certificate.Corridor.ExtraJet
namespace Iris71.Certificate.Corridor.ExtraJet
set_option maxHeartbeats 2600000
variable {r : Range} {w : Witness} {s d Q z R l : ℚ} {i m A T : ℕ}
variable {root : ℕ → ℕ} {P D : Residual4 R} {U V : Residual3 R}

def Move (U : Residual3 R) (l : ℚ) (m A T : ℕ) :=
  (max 0 (l-value m-value A*(1-U.r₁)))^2 ≤ (value T)^2*(U.r₁^2-U.r₂)

lemma base (hn : 0 < r.n) (hR : strip r.n i < R) (hx : value w.x < l)
    (hz : m ≤ w.x)
    (hm : motionGTest r.n 100000000 A T (w.x-m) w.p w.u w.v w.b i = true)
    (hp : P.r₁ ≤ value w.p) (ha : Motion.Alignment P 3 U) (hc : Move U l m A T) : False := by
  cases ha with
  | base U hlink =>
    have hS : 0 < (100000000:ℕ) := by decide
    have hR₀ := (strip_nonneg r.n i).trans_lt hR
    let y := min 1 (4*P.r₁-3*U.r₁)
    have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
    have hy₁ : y ≤ 1 := min_le_left ..
    have ha : 3*U.r₁+y ≤ 4*rat 100000000 w.p := by
      have hd : y ≤ 4*P.r₁-3*U.r₁ := min_le_right ..
      unfold value at hp
      linarith only [hd,hp]
    have hvol : U.r₁*R ≤ y*U.r₂^2 := by
      calc
        U.r₁*R ≤ U.r₁*(y*U.r₃) := mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
        _ = y*(U.r₁*U.r₃) := by ring
        _ ≤ y*U.r₂^2 := mul_le_mul_of_nonneg_left U.hodge₂ hy.le
    have hlt := motionGTest.sound (m:=l-value m) hS hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
      hy₁ ha hvol hc
    rw [rat_sub hz] at hlt
    unfold value at hlt hx
    linarith only [hlt,hx]

lemma trivial_bound (hR : 0 < R) (hm : Move U l m A T) (ht : T ≤ A) :
    l ≤ value (m+A) := by
  have ha : 0 ≤ value A := rat_nonneg _ _
  have hu : 0 < U.r₁ := U.pos₁ hR
  have hv : 0 ≤ U.r₂ := (U.pos₂ hR).le
  have hle : value T ≤ value A := (rat_le (by decide : (0:ℕ)<100000000)).mpr ht
  have ht' : 0 ≤ value T := rat_nonneg _ _
  have hmax : max 0 (l-value m-value A*(1-U.r₁)) ≤ value A * U.r₁ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans hm
    rw [mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hv) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht' hle 2) (sq_nonneg _)
  change l ≤ rat 100000000 (m+A)
  rw [rat_add]
  have h := (le_max_right _ _).trans hmax
  unfold value at h
  linarith only [h]

theorem Witness.sound (h : Valid r s d Q z) (hZ : rankTest r.n 100000000 root = true)
    (hi : i < r.n) (hR : strip r.n i < R)
    (hP : value 215000 < l → P.atClock (l-value 215000) s d (value 170000) Q)
    (hu : Motion.Alignment P 3 U) (hc : Move U l m A T)
    (hD : D.r₁ ≤ 1-(304/100)*(l-z))
    (hv : Motion.Alignment D 3 V) (hd : Move V l m A T)
    (ht : w.test r m A T (root i) i = true) : l ≤ value w.x := by
  have hS : 0 < (100000000:ℕ) := by decide
  by_contra! hx
  unfold test at ht
  obtain ⟨ht,hh⟩ := (Bool.and_eq_true _ _).mp ht
  have ht' := of_decide_eq_true ht
  split at hh
  · obtain ⟨hb,hp,hr,hf⟩ := of_decide_eq_true hh
    exact pure h hZ hi hR hx ht' hP hb hp hr hf
  split at hh
  · obtain ⟨hb,hx'⟩ := of_decide_eq_true hh
    exact hx.not_ge ((trivial_bound ((strip_nonneg _ _).trans_lt hR) hc hb).trans ((rat_le hS).mpr hx'))
  obtain ⟨hh,hj⟩ := (Bool.and_eq_true _ _).mp hh
  obtain ⟨hz,hm⟩ := (Bool.and_eq_true _ _).mp hh
  have hz' := of_decide_eq_true hz
  split at hj
  · apply base h.count hR hx hz' hm _ hv hd
    have hx' := (Nat.cast_le (α:=ℚ)).mpr (of_decide_eq_true hj)
    push_cast at hx'
    have hs := h.shade
    unfold value rat at hx hs ⊢
    push_cast at hs
    linarith only [hx',hx,hs,hD]
  apply base h.count hR hx hz' hm _ hu hc
  rcases of_decide_eq_true hj with hp|⟨hpre,ct⟩
  · exact P.bound.trans ((one_le_div (by norm_num : (0:ℚ) < (100000000:ℕ))).mpr
      (by exact_mod_cast hp))
  have h₁ := h.low
  have h₂ : 0 < r.top-215000 := by omega
  have hg := h.good
  have hs := h₂.trans_le hg
  exact (clockTest.sound h₂ hg h.count rfl hs h₂ hg (by decide) (by decide) h.active ct
    (cap h hZ hi hR hx ht' hP hpre).1 h.price hR
    (by rw [rat_sub ht'];unfold value at hx; exact sub_lt_sub_right hx _)).le
end Iris71.Certificate.Corridor.ExtraJet
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def S : ℕ := 100000000
def rates : DualRate := Iris71.Certificate.Interval.dg0

structure Record where
  A : ℕ
  T : ℕ
  witnesses : ℕ → Witness

def Record.checked (o : Record) (r : Range) (M W z : ℕ) (root : ℕ → ℕ) : Bool :=
  rates.check S W o.A o.T &&
  decide (sumN r.n (fun i => (o.witnesses i).x) < r.n*M) &&
  allN r.n (fun i => (o.witnesses i).test r z o.A o.T (root i) i)

variable {M G C : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {E s d Q z : ℚ} {F : Motion} {ι : Type} {I : Finset ι} {w t v : ι → ℚ}
variable {r : Range} {root : ℕ → ℕ} {o : Record} {W y : ℕ}

structure Source (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ} (L : Layers (value M))
    (I : Finset ι) (w t v : ι → ℚ) (s d Q z : ℚ) (F : Motion) : Prop where
  origin : baseProjection.TightSource N C F L I w t v
  lower : EitherPane N C L (value 215000) s d (value 170000) Q
  tag : TagShadow N C z (304/100)
  rate : rates.Valid F S (baseProjection.cutoff F)

theorem Record.bound (sv : WindowSurvey N G C E L) (h : Valid r s d Q z)
    (src : Source N C L I w t v s d Q z F) (hZ : rankTest r.n S root = true)
    (hk : o.checked r M W y root = true) : AtMass I w t (value W) (value y) := by
  intro J hJ hp hW
  by_contra! hy
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hk
  obtain ⟨⟨hs,hc⟩,hd⟩ := hk
  have hs₀ : 0 < S := by decide
  have hr := DualRate.check.sound hs₀ src.rate hs
  have together := sv.tightBase src.lower src.origin
  have hw := fun i hi => together.nonneg i (hJ hi)
  have hprice := fun i hi => together.price i (hJ hi)
  have bound (j : ℕ) (hj : j < r.n) :
      L.Width (strip r.n j) (value (o.witnesses j).x) := by
    refine ⟨rat_nonneg _ _,?_⟩
    intro i hi hh
    have hR := (strip_nonneg _ _).trans_lt hh
    obtain ⟨P,U,hP,ha,hf⟩ := together.layer J hJ hp i hi hR
    obtain ⟨D,V,hD,hb,hg⟩ := sv.tightTag src.tag src.origin hJ hp hi hR
    refine Witness.sound h hZ hj hh hP ha ?_ hD hb ?_ (hd j hj)
    · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hf.moving hr hw hW hprice)
    · exact le_trans (pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max le_rfl (sub_le_sub (sub_le_sub_left hy.le (L.level i)) le_rfl)) 2) (hg.moving hr hw hW hprice)
  have hl := L.integrate h.count bound
  have hl' := rat_lt hs₀ hc
  rw [rat_sum] at hl'
  apply hl'.not_ge
  refine le_trans ?_ hl
  unfold value rat S
  push_cast
  exact le_of_eq (by ring)
end Iris71.Certificate.Corridor.ExtraJet
end
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Finset Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Geo
open Auction
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

inductive Every (p : ℕ → Prop) : ℕ → Prop
  | nil : Every p 0
  | step {j : ℕ} (prev : Every p j) (here : p j) : Every p (j+1)

theorem Every.get {p : ℕ → Prop} {n : ℕ} (h : Every p n) (j : ℕ) (hj : j < n) : p j := by
  induction h with
  | nil => omega
  | @step n _ here ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
    · exact he.symm ▸ here
    · exact ih hl

structure Complete (r : Range) (M : ℕ) (root : ℕ → ℕ) (J : Rows) : Prop where
  rank : rankTest r.n S root = true
  ends : J.z 0 ≤ 215000 ∧ r.top < J.z (J.last+1)
  lines : Every (fun j => ∃ o : Record, o.checked r M (J.w j) (J.z (j+1)) root = true) (J.last+1)

def pulse (J : Rows) (U B : ℕ) : Bool :=
  allN (J.last+1) fun j => decide (J.w j * (U - J.z j) ≤ B)

variable {M G C : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {E s d Q z : ℚ} {F : Motion} {ι : Type} {I : Finset ι} {w t v : ι → ℚ}
variable {r : Range} {root : ℕ → ℕ} {J : Rows} {U B : ℕ}

theorem Complete.ready (hc : Complete r M root J) (sv : WindowSurvey N G C E L)
    (h : Valid r s d Q z) (src : Source N C L I w t v s d Q z F) :
    J.Ready S 215000 r.top I w t := by
  refine ⟨Dual.val_le.mpr hc.ends.1,rat_lt (by decide : 0 < S) hc.ends.2,?_⟩
  intro j hj
  obtain ⟨o,ho⟩ := hc.lines.get j (Nat.lt_succ_of_le hj)
  exact Record.bound sv h src hc.rank ho

theorem Complete.moment (hc : Complete r M root J) (sv : WindowSurvey N G C E L)
    (h : Valid r s d Q z) (src : Source N C L I w t v s d Q z F)
    (hm : Mass I w t (value 215000) (value r.top)) (hB : pulse J U B = true) :
    (∑ a ∈ I, w a * max 0 (value U - t a)) ≤ Auction.budget B := by
  have hb : 0 ≤ Auction.budget B := by unfold Auction.budget; positivity
  apply Grid.moment (hc.ready sv h src) hm hb
  intro j hj
  have hx : J.w j * (U-J.z j) ≤ B :=
    of_decide_eq_true (allN_eq.mp hB j (Nat.lt_succ_of_le hj))
  change value (J.w j) * max 0 (value U - value (J.z j)) ≤ Auction.budget B
  unfold value
  rcases le_total U (J.z j) with hle|hle
  · rw [max_eq_left (sub_nonpos.mpr ((rat_le (by decide : 0 < 100000000)).mpr hle)),mul_zero]
    exact hb
  · rw [max_eq_right (sub_nonneg.mpr ((rat_le (by decide : 0 < 100000000)).mpr hle)), ← rat_sub hle]
    have hc' := (Nat.cast_le (α:=ℚ)).mpr hx
    unfold rat Auction.budget
    push_cast at hc' ⊢
    linarith only [hc']

end Iris71.Certificate.Corridor.ExtraJet
end

end UnitQuinticFlight

section UnitQuinticBase
section
set_option maxRecDepth 32000
set_option maxHeartbeats 2600000
set_option autoImplicit false
namespace Iris71.Certificate.Corridor
namespace Settlement

def V : ℚ := 92151602049024/682029720077824
def A : ℚ := 3120000/88024
def B : ℚ := 276800/88024
def H : ℚ := 20*A*B*V
def scale : ℚ := 1000000000000000
def p : ℚ := 2130706433
def start : ℚ := 215/100000
def mid : ℚ := 9/1000
def last : ℚ := 45/100000
def frac : ℚ := 1673/10000

structure Frame where
  mass : ℚ
  slope : ℚ
  gate : ℚ
  stop : ℚ
  upper : ℚ

def mkFrame (M E : ℕ) (i j : Bin) : Frame :=
  ⟨value (M-1),E/1000,value (j.gap+215100),value i.stop,i.hi/200⟩
namespace Frame
variable (d : Frame)
def cut := d.gate - 1/1000000
def blend (x : ℚ) := frac / (d.mass-d.gate+frac*(d.gate-x))
def points := H*d.slope^3/(last*start*mid*d.cut)/scale
def curves := H*d.slope^2*710000000/(d.cut-last)/scale
def j := max d.points (2*d.curves)
def coeff := max 371882391 (6700000*d.slope)
def firstPay := d.j*(d.mass-d.gate)/d.mass
def reserve := max (d.coeff*H*d.slope/scale/(d.gate-d.stop))
    ((95/100-d.firstPay)*(d.mass-d.stop)/(d.mass-d.gate))
def secondPay := d.reserve*(d.mass-d.gate)/(d.mass-d.stop)
def pay := d.firstPay+d.secondPay
def four (b : ℚ) : ℚ := (392000*(p*b+30100)+296000000000)/scale
def trim := max (617/1000) (max (four 5-2373/1000*d.pay) (four 4-2055/1000*d.pay))
def left := d.upper*4*B*V*d.slope^2/(mid-start)
def right := d.upper*4*A*V*d.slope^2/(mid-start)
def surfaces := H*d.slope^3*d.blend start/((mid-start)*(d.cut-start))
def lines := H*d.slope^3*d.blend last/((start-last)*(mid-last)*(d.cut-last))
def rate := max 14175 (155/100000*(d.surfaces/p)^2*scale/p)
def extra := max 0 (14860000000-(mid-start)*scale/(4*B*V*d.slope^2))*d.left
def irregular := (29300000*d.right+d.rate*d.surfaces+d.extra)/scale
def fixedCharge : ℚ := if d.slope = 15255/1000 then 965/1000 else 940/1000
def bill := d.j*d.blend 0+d.reserve*d.blend d.stop+d.trim+d.irregular+(d.fixedCharge+33/1000)
def safe (cost : ℕ) : Prop :=
  0 < d.slope ∧ d.slope ≤ 20 ∧ mid < d.stop ∧ d.stop < d.cut ∧ d.gate < d.mass ∧
  95/100 ≤ d.pay ∧ d.left ≤ 3160590 ∧ d.right ≤ 35650000 ∧
  d.surfaces ≤ 11*p ∧ 61/10*d.lines ≤ 33/1000*scale ∧
  (cost:ℚ)/10000000000000000 + d.bill < 26494/100
instance (cost : ℕ) : Decidable (d.safe cost) := by unfold safe;infer_instance
end Frame
end Settlement
end Iris71.Certificate.Corridor
end

section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Iris71.Certificate.Corridor.Settlement
def audit (M E : ℕ) (cost : Bin → ℕ) (l : List Bin) :=
  l.all fun i => l.all fun j =>
    if i.lo = j.lo ∨ i.hi = j.lo then decide ((mkFrame M E i j).safe (cost i)) else true

theorem audit.safe {M E : ℕ} {cost : Bin → ℕ} {l : List Bin}
    (ok : audit M E cost l = true) {i j : Bin} (hi : i ∈ l) (hj : j ∈ l)
    (adjacent : i = j ∨ i.hi = j.lo) :
    (mkFrame M E i j).safe (cost i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo = j.lo ∨ i.hi = j.lo := adjacent.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,decide_eq_true_eq] using h

def lane : ℕ → List Bin
  | 0 => []
  | 1 => []
  | 2 => b2_0::lane2
  | 3 => b3_0::lane3
  | 4 => b4_0::lane4
  | _ => []
def price0 (i : Bin) : ℕ :=
  if i.lo = 0 then 1798211553704456610 else
  if i.lo = 1900 then 2051097120540716691 else
  if i.lo = 3000 then 2221464875280321484 else
  if i.lo = 3900 then 2341314197650861561 else
  if i.lo = 4500 then 2387467449707212272 else
  if i.lo = 4830 then 2399456153675869737 else
  if i.lo = 5080 then 2389620085351354273 else
  if i.lo = 5250 then 2392597373327670678 else
  if i.lo = 5380 then 2401114866392334701 else
  if i.lo = 5480 then 2390897832474300936 else
  if i.lo = 5570 then 2398774087150533683 else
  if i.lo = 5650 then 2404331950050002739 else
  if i.lo = 5720 then 2400188269031702320 else
  if i.lo = 5780 then 2403244262533226540 else
  if i.lo = 5830 then 2400990026694457348 else
  if i.lo = 5870 then 2403278695866877796 else
  if i.lo = 5910 then 2399711948592466550 else
  if i.lo = 5940 then 2402535539123254281 else
  if i.lo = 5970 then 2401744899531372530 else
  if i.lo = 5987 then 2402002859817098258 else
  if i.lo = 6004 then 2402673313989566941 else
  if i.lo = 6021 then 2404645122673192708 else
  if i.lo = 6038 then 2405572674151329173 else
  if i.lo = 6055 then 2406017383517101202 else
  if i.lo = 6072 then 2407245780754960744 else
  if i.lo = 6089 then 2408222250780502880 else
  if i.lo = 6106 then 2399031481095870618 else
  if i.lo = 6123 then 2399952034654952064 else
  if i.lo = 6140 then 2401490342634110542 else
  if i.lo = 6160 then 2403266351361637482 else
  if i.lo = 6190 then 2405340637130641033 else
  if i.lo = 6220 then 2405777371596623476 else
  if i.lo = 6250 then 2406212295398015475 else
  if i.lo = 6280 then 2405359795193053851 else
  if i.lo = 6300 then 2404061202050420424 else
  if i.lo = 6320 then 2405151080077113142 else
  if i.lo = 6340 then 2406190832375253895 else
  if i.lo = 6360 then 2405599489732824465 else
  if i.lo = 6380 then 2406572783792290960 else
  if i.lo = 6400 then 2406447954481265323 else
  if i.lo = 6420 then 2407299715018625876 else
  if i.lo = 6440 then 2407331236583425184 else
  if i.lo = 6460 then 2407638357833819526 else
  if i.lo = 6480 then 2407920035248182346 else
  if i.lo = 6500 then 2402567013628769028 else
  if i.lo = 6520 then 2403341253481574853 else
  if i.lo = 6545 then 2402427406369905351 else
  if i.lo = 6570 then 2399148661743472699 else
  if i.lo = 6600 then 2397972197857931101 else
  if i.lo = 6630 then 2395839093971375944 else
  if i.lo = 6660 then 2386034167840189176 else
  if i.lo = 6700 then 2394031148199750421 else
  if i.lo = 6760 then 2398304158644896900 else
  if i.lo = 6820 then 2401619457878004005 else
  if i.lo = 6880 then 2403646616822376668 else
  if i.lo = 6920 then 2404262691149331740 else
  if i.lo = 6960 then 2407804042631042891 else
  if i.lo = 7000 then 2353462801206034057 else
  if i.lo = 7100 then 2361853735524308330 else
  if i.lo = 7250 then 2329680860002910880 else
  if i.lo = 7500 then 2236731673549116626 else
  if i.lo = 7800 then 1631086986643556615 else
  0
theorem audited0 : audit 11912438 15959 price0 (lane 0) = true := by decide +kernel
def price1 (i : Bin) : ℕ :=
  if i.lo = 0 then 1909110305197872769 else
  if i.lo = 2500 then 2156042963403686527 else
  if i.lo = 3700 then 2310320847954496948 else
  if i.lo = 4500 then 2372091339420444358 else
  if i.lo = 5000 then 2403947454323119289 else
  if i.lo = 5400 then 2402474646962995505 else
  if i.lo = 5700 then 2405879433240781472 else
  if i.lo = 6000 then 2398495011855641820 else
  if i.lo = 6300 then 2397525970506952728 else
  if i.lo = 6600 then 2319787218238301920 else
  if i.lo = 6900 then 2245029817749626123 else
  if i.lo = 7200 then 2009665261617661813 else
  if i.lo = 7500 then 1481617363927935696 else
  0
theorem audited1 : audit 12176043 16374 price1 (lane 1) = true := by decide +kernel
def price2 (i : Bin) : ℕ :=
  if i.lo = 0 then 1845179429756741846 else
  if i.lo = 2500 then 2080734691142889476 else
  if i.lo = 3700 then 2250865909115257835 else
  if i.lo = 4500 then 2300079520270654108 else
  if i.lo = 5000 then 2280127171113216079 else
  if i.lo = 5400 then 2296560983268128549 else
  if i.lo = 5700 then 2257299954507161728 else
  if i.lo = 6000 then 2214043118653298897 else
  if i.lo = 6300 then 2162735038303650563 else
  if i.lo = 6600 then 1931915761916935160 else
  if i.lo = 6900 then 1553424805352037095 else
  0
theorem audited2 : audit 12559854 17555 price2 (lane 2) = true := by decide +kernel
def price3 (i : Bin) : ℕ :=
  if i.lo = 0 then 1943336112980918697 else
  if i.lo = 2500 then 2189487287297946772 else
  if i.lo = 3700 then 2321950490927330345 else
  if i.lo = 4500 then 2397170595186930660 else
  if i.lo = 5000 then 2451560019122768708 else
  if i.lo = 5400 then 2430324965106989970 else
  if i.lo = 5700 then 2430143891890804236 else
  if i.lo = 6000 then 2436938466125136041 else
  if i.lo = 6300 then 2427119539348004027 else
  if i.lo = 6600 then 2362088696274946081 else
  if i.lo = 6900 then 2290424131457790329 else
  if i.lo = 7200 then 2171220079227773515 else
  if i.lo = 7500 then 1434321727370460064 else
  0
theorem audited3 : audit 12096628 16095 price3 (lane 3) = true := by decide +kernel
def price4 (_ : Bin) : ℕ := 2537474575885438349
theorem audited4 : audit 13706000 10751 price4 (lane 4) = true := by decide +kernel

def price (k : ℕ) : Bin → ℕ :=
  match k with
  | 0 => price0
  | 1 => price1
  | 2 => price2
  | 3 => price3
  | _ => price4
end Iris71.Certificate.Corridor.Settlement
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

namespace Iris71.Certificate.Corridor
open Finset Iris71.Dual
namespace Auction
def coord (j : ℕ) (r : Entry) : ℚ := match j with
  | 0 => r.g
  | 1 => r.h
  | 2 => r.H
  | _ => r.J

structure Lot where
  slot : ℕ
  stop : ℕ
  steps : ℕ
  weight : ℕ
  denom : ℕ

namespace Lot
def pay (a : Lot) (r : Entry) := coord a.slot r * max 0 (value a.stop - r.t)
def price (a : Lot) :=
  a.weight * (if a.steps=0 then (a.denom+99999999)/100000000 else 100000000)

variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot}
def Full (a : Lot) (I : Finset ι) (r : ι → Entry) : Prop :=
  (∀ i ∈ I, 0 ≤ a.pay (r i)) ∧ (∑ i ∈ I, a.pay (r i)) ≤ budget a.denom

/-- Strict rounding lets us charge at most m units, even at equality in the moment bound. -/
theorem split (ha : a.Full I r) (u : ι → ℕ)
    (h : ∀ i ∈ I, 0 < u i → (u i:ℚ)*budget a.denom < ((a.steps:ℚ)+1)*a.pay (r i)) :
    ∑ i ∈ I, u i ≤ a.steps := by
  by_contra! bad
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ I, 0 < u i := by
    by_contra! hz
    rw [sum_eq_zero (fun j hj => Nat.eq_zero_of_le_zero (hz j hj))] at bad
    omega
  have lt : (∑ i ∈ I, (u i:ℚ)*budget a.denom) <
      ∑ i ∈ I, ((a.steps:ℚ)+1)*a.pay (r i) := by
    apply sum_lt_sum _ ⟨i,hi,h i hi hi'⟩
    intro j hj
    by_cases hu : 0 < u j
    · exact (h j hj hu).le
    rw [show u j = 0 by omega,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (ha.1 j hj)
  rw [← sum_mul,← Nat.cast_sum,← mul_sum] at lt
  have hu : (a.steps:ℚ)+1 ≤ (∑ i ∈ I, u i : ℕ) := by exact_mod_cast bad
  apply lt.not_ge
  exact le_trans (mul_le_mul_of_nonneg_left ha.2 (by positivity))
    (mul_le_mul_of_nonneg_right hu (by unfold budget;positivity))

def units (a : Lot) (r : Entry) : ℕ :=
  min a.steps (⌈(((a.steps:ℚ)+1)*a.pay r / budget a.denom)⌉₊ - 1)
def collect (a : Lot) (r : Entry) : ℚ :=
  if a.steps=0 then value a.weight * a.pay r else value a.weight * a.units r / a.steps

theorem earns (hd : 0 < a.denom) {i : Entry} {n : ℕ} (hn : n ≤ a.steps)
    (h : (n:ℚ)*budget a.denom < ((a.steps:ℚ)+1)*a.pay i) : n ≤ a.units i := by
  unfold units
  refine le_min hn (Nat.le_sub_one_of_lt ?_)
  exact Nat.lt_ceil.mpr ((lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mpr h)

theorem total (ha : a.Full I r) (hd : 0 < a.denom) :
    ∑ i ∈ I, a.collect (r i) ≤ budget a.price := by
  unfold collect price
  by_cases h : a.steps = 0
  · simp only [h,ite_true,← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ha.2 (Dual.val_nn _)) ?_
    have hceil : a.denom ≤ (a.denom+99999999)/100000000*100000000 := by omega
    have hq := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hceil)
    unfold value rat budget
    push_cast at hq ⊢
    linarith only [hq]
  simp only [h,ite_false,← sum_div,← mul_sum,← Nat.cast_sum]
  have hu : ∑ i ∈ I, a.units (r i) ≤ a.steps := by
    apply split ha
    intro i _ hi
    have hlt : a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i) / budget a.denom)⌉₊ := by
      unfold units at *
      omega
    exact (lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mp (Nat.lt_ceil.mp hlt)
  apply (div_le_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hq := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight hu)
  unfold value rat budget
  push_cast at hq ⊢
  linarith only [hq]

end Lot
end Auction
end Iris71.Certificate.Corridor
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual
structure Scheme where
  main : ℕ
  lots : List Lot
namespace Scheme
variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {s : Scheme}

def price (s : Scheme) (upper : ℕ) :=
  s.main * upper * 500000 + (s.lots.map Lot.price).sum
def charge (s : Scheme) (r : Entry) :=
  value s.main*r.Q + (s.lots.map (fun a => a.collect r)).sum
def valid (s : Scheme) (upper limit : ℕ) : Bool :=
  decide (s.price upper = limit) && s.lots.all (fun a => decide (0 < a.denom))

def Covers (s : Scheme) (I : Finset ι) (r : ι → Entry) : Prop :=
  (∀ a ∈ s.lots, a.Full I r) ∧ ∀ i ∈ I, (r i).N ≤ s.charge (r i)

theorem total_lots {l : List Lot}
    (h : ∀ a ∈ l, a.Full I r) (hd : ∀ a ∈ l, 0 < a.denom) :
    ∑ i ∈ I, (l.map (fun a => a.collect (r i))).sum ≤ budget (l.map Lot.price).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (a.price+(l.map Lot.price).sum) =
      budget a.price + budget (l.map Lot.price).sum by unfold budget;push_cast;ring]
    exact add_le_add (Lot.total (h a (by simp)) (hd a (by simp)))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx)))

theorem total {upper limit : ℕ} (hs : s.valid upper limit = true) (hc : s.Covers I r)
    (hq : (∑ i ∈ I, (r i).Q) ≤ rat 200 upper) :
    ∑ i ∈ I, (r i).N ≤ budget limit := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  rw [← hs.1,price]
  apply le_trans (sum_le_sum hc.2)
  unfold charge
  rw [sum_add_distrib,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
    (total_lots hc.1 hs.2)) ?_
  unfold budget value rat
  push_cast
  exact le_of_eq (by ring)

theorem below {i j : Bin} {limit M E : ℕ} (hs : s.valid i.hi limit = true)
    (hc : s.Covers I r) (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hf : (Settlement.mkFrame M E i j).safe limit)
    {card : ℕ} (he : (card:ℚ)/Settlement.scale ≤
        (∑ a ∈ I, (r a).N) + (Settlement.mkFrame M E i j).bill) :
    card < 264940000000000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hf
  have hu := total hs hc hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold budget at hu
  unfold Settlement.scale at he
  push_cast
  linarith only [he,hu,hb]
end Scheme
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
set_option autoImplicit false
namespace Iris71.Certificate.Corridor.Auction
open Settlement
def a0_0 : Scheme := ⟨473308778,[
    ⟨1,5000000,0,2392994152,16651941234060000⟩,
    ⟨2,4900000,0,274447920,45141062143419083⟩,
    ⟨2,5000000,0,193693683,47197159817011832⟩,
    ⟨3,4900000,0,30679896,45141062143419083⟩,
    ⟨3,5000000,0,86527316,47197159817011832⟩,
    ⟨0,4200000,4,188149894,18505479590680000⟩,
    ⟨0,4400000,1,30545796,19434236408280000⟩,
    ⟨0,4600000,2,776210028,20362993225880000⟩,
    ⟨0,4600000,4,570981673,20362993225880000⟩,
    ⟨0,4600000,5,611939030,20362993225880000⟩,
    ⟨0,4800000,6,211976551,21291750043480000⟩,
    ⟨0,5000000,4,460273656,22220506861080000⟩,
    ⟨0,5000000,5,661244417,22220506861080000⟩,
    ⟨0,5000000,7,38198629,22220506861080000⟩,
    ⟨0,5000000,8,1263664893,22220506861080000⟩,
    ⟨0,5200000,2,1009192450,23149263678680000⟩,
    ⟨0,5200000,4,230137623,23149263678680000⟩,
    ⟨0,5200000,6,566299793,23149263678680000⟩,
    ⟨0,5200000,7,1049755036,23149263678680000⟩,
    ⟨0,5200000,8,157350568,23149263678680000⟩]⟩
def a0_1 : Scheme := ⟨456546368,[
    ⟨0,5300000,0,1822321882,23613642087480000⟩,
    ⟨1,5100000,0,2336176091,17145909888064902⟩,
    ⟨2,5000000,0,50616640,46188798725857469⟩,
    ⟨2,5100000,0,364218617,48344428846897692⟩,
    ⟨3,4900000,0,166360176,44272157556493426⟩,
    ⟨0,4600000,2,760473836,20362993225880000⟩,
    ⟨0,4600000,3,165657812,20362993225880000⟩,
    ⟨0,4800000,2,238432759,21291750043480000⟩,
    ⟨0,5000000,2,90308271,22220506861080000⟩,
    ⟨0,5000000,3,612699761,22220506861080000⟩,
    ⟨0,5200000,2,454323299,23149263678680000⟩,
    ⟨0,5200000,5,1056667779,23149263678680000⟩,
    ⟨0,5200000,8,295279544,23149263678680000⟩,
    ⟨0,5400000,7,118207181,24947000348508192⟩]⟩
def a0_2 : Scheme := ⟨453796174,[
    ⟨0,5400000,0,1134048553,24095347748147286⟩,
    ⟨1,5100000,0,2336176118,17093714262914751⟩,
    ⟨2,5000000,0,305708149,45462882901756598⟩,
    ⟨2,5100000,0,115200662,47495071160716158⟩,
    ⟨3,4900000,0,147908242,43644981546151948⟩,
    ⟨3,5000000,0,18001955,45462882901756598⟩,
    ⟨0,4200000,1,108294097,18505479590680000⟩,
    ⟨0,4400000,4,736370593,19434236408280000⟩,
    ⟨0,4600000,8,544390122,20362993225880000⟩,
    ⟨0,5200000,3,620646327,23149263678680000⟩,
    ⟨0,5400000,2,1532826065,24095347748147286⟩,
    ⟨0,5400000,4,1184409132,24095347748147286⟩,
    ⟨0,5400000,8,514628824,24095347748147286⟩]⟩
def a0_3 : Scheme := ⟨449662795,[
    ⟨0,5400000,0,1337935183,24095347748147286⟩,
    ⟨1,5100000,0,2336176109,17071240477066182⟩,
    ⟨2,5000000,0,285063859,44767984414574048⟩,
    ⟨2,5100000,0,135353439,46685880889139289⟩,
    ⟨3,5000000,0,162302655,44767984414574048⟩,
    ⟨0,4800000,7,346119989,21291750043480000⟩,
    ⟨0,4800000,8,402141555,21291750043480000⟩,
    ⟨0,5200000,1,379279981,23149263678680000⟩,
    ⟨0,5200000,4,532609568,23149263678680000⟩,
    ⟨0,5400000,2,1306280373,24095347748147286⟩,
    ⟨0,5400000,3,84794693,24095347748147286⟩,
    ⟨0,5400000,4,125332642,24095347748147286⟩,
    ⟨0,5400000,5,515547513,24095347748147286⟩,
    ⟨0,5400000,6,534503985,24095347748147286⟩,
    ⟨0,5400000,7,557044959,24095347748147286⟩]⟩
def a0_4 : Scheme := ⟨434754047,[
    ⟨0,5500000,0,1491725185,24519414095268010⟩,
    ⟨1,5200000,0,2281846412,17557262509097421⟩,
    ⟨2,5100000,0,346719802,46067766635380443⟩,
    ⟨2,5200000,0,65354221,48112051446269671⟩,
    ⟨3,5100000,0,158438286,46067766635380443⟩,
    ⟨0,5000000,1,243627134,22036671529785000⟩,
    ⟨0,5200000,1,42225551,22958831329136246⟩,
    ⟨0,5200000,2,157846037,22958831329136246⟩,
    ⟨0,5400000,1,21842559,23967750681001512⟩,
    ⟨0,5400000,2,804339684,23967750681001512⟩,
    ⟨0,5400000,4,1874355001,23967750681001512⟩,
    ⟨0,5400000,8,1286481291,23967750681001512⟩]⟩
def a0_5 : Scheme := ⟨427897853,[
    ⟨0,5500000,0,1892614916,24003376889108413⟩,
    ⟨1,5200000,0,2282210583,17409133461354076⟩,
    ⟨2,5100000,0,297031327,45597317162927382⟩,
    ⟨2,5200000,0,113134347,47582344426374289⟩,
    ⟨3,5100000,0,159374779,45597317162927382⟩,
    ⟨0,5200000,2,62523603,22532983358586482⟩,
    ⟨0,5400000,1,393346755,23490426403117206⟩,
    ⟨0,5400000,2,705556062,23490426403117206⟩,
    ⟨0,5400000,4,1346236406,23490426403117206⟩,
    ⟨0,5600000,1,107347334,25920143944193367⟩,
    ⟨0,5600000,2,494087083,25920143944193367⟩,
    ⟨0,5600000,4,249093922,25920143944193367⟩]⟩
def a0_6 : Scheme := ⟨426279833,[
    ⟨0,5500000,0,1158053872,23637844368954454⟩,
    ⟨1,5200000,0,2285318959,17265957091079405⟩,
    ⟨2,5100000,0,163136430,45157759605731025⟩,
    ⟨2,5200000,0,237489855,47073759692298701⟩,
    ⟨3,4900000,0,31504335,41838622950820814⟩,
    ⟨3,5000000,0,94212056,43422184628459078⟩,
    ⟨3,5100000,0,45395161,45157759605731025⟩,
    ⟨0,5000000,2,638309015,21311699557995000⟩,
    ⟨0,5200000,6,765401900,22202470699395000⟩,
    ⟨0,5400000,2,298619065,23144076402642267⟩,
    ⟨0,5400000,6,858502403,23144076402642267⟩,
    ⟨0,5400000,8,111853758,23144076402642267⟩,
    ⟨0,5600000,1,209721498,24692944419673479⟩,
    ⟨0,5600000,2,900963721,24692944419673479⟩,
    ⟨0,5600000,4,275362630,24692944419673479⟩,
    ⟨0,5600000,6,390405305,24692944419673479⟩,
    ⟨0,5600000,8,335552677,24692944419673479⟩]⟩
def a0_7 : Scheme := ⟨424611565,[
    ⟨0,5600000,0,821619696,23849322610369018⟩,
    ⟨1,5200000,0,2299114875,17135020711309424⟩,
    ⟨2,5200000,0,368313855,46663473395185969⟩,
    ⟨3,5000000,0,144216374,43103309390026693⟩,
    ⟨3,5100000,0,62062779,44796063634494372⟩,
    ⟨0,4600000,4,79509975,19294309633620000⟩,
    ⟨0,4800000,1,12653705,20174323756020000⟩,
    ⟨0,4800000,2,456895800,20174323756020000⟩,
    ⟨0,5000000,2,459125743,21054337878420000⟩,
    ⟨0,5000000,4,171547144,21054337878420000⟩,
    ⟨0,5200000,2,366552860,21938401237943813⟩,
    ⟨0,5400000,6,263164177,22862170126297467⟩,
    ⟨0,5600000,1,261596559,23849322610369018⟩,
    ⟨0,5600000,2,490659208,23849322610369018⟩,
    ⟨0,5600000,4,17770308,23849322610369018⟩,
    ⟨0,5600000,6,2185797142,23849322610369018⟩,
    ⟨0,5600000,8,585067591,23849322610369018⟩]⟩
def a0_8 : Scheme := ⟨416115504,[
    ⟨0,5600000,0,945202617,23596314807399761⟩,
    ⟨1,5200000,0,678109500,17017141040412487⟩,
    ⟨1,5300000,0,1584307268,18107775224269654⟩,
    ⟨2,5200000,0,173626215,46656735320216714⟩,
    ⟨2,5300000,0,189967457,48727117636421553⟩,
    ⟨3,5100000,0,203221537,44791446235181247⟩,
    ⟨0,4800000,2,86774650,19971642859000000⟩,
    ⟨0,5200000,1,42415232,21714235177670929⟩,
    ⟨0,5200000,2,846571875,21714235177670929⟩,
    ⟨0,5400000,1,156992215,22622076920353362⟩,
    ⟨0,5400000,8,265876595,22622076920353362⟩,
    ⟨0,5600000,1,47946138,23596314807399761⟩,
    ⟨0,5600000,2,829030971,23596314807399761⟩,
    ⟨0,5600000,4,109329214,23596314807399761⟩,
    ⟨0,5600000,6,2428300956,23596314807399761⟩,
    ⟨0,5600000,8,265876595,23596314807399761⟩]⟩
def a0_9 : Scheme := ⟨410976060,[
    ⟨0,5600000,0,892109613,23346748220921817⟩,
    ⟨1,5300000,0,2243377918,17315825888580476⟩,
    ⟨2,5200000,0,125210159,46198207586257189⟩,
    ⟨2,5300000,0,244781336,48205063416693003⟩,
    ⟨3,5100000,0,184625284,44385537835357247⟩,
    ⟨3,5200000,0,8841041,46198207586257189⟩,
    ⟨0,5000000,2,707065303,20623803842895000⟩,
    ⟨0,5200000,1,57002317,21485822812295000⟩,
    ⟨0,5200000,2,232430862,21485822812295000⟩,
    ⟨0,5400000,6,167321976,22381877417665601⟩,
    ⟨0,5400000,8,259162753,22381877417665601⟩,
    ⟨0,5600000,1,173002096,23346748220921817⟩,
    ⟨0,5600000,2,781503871,23346748220921817⟩,
    ⟨0,5600000,4,458779763,23346748220921817⟩,
    ⟨0,5600000,6,2144563385,23346748220921817⟩,
    ⟨0,5600000,8,259162753,23346748220921817⟩]⟩
def a0_10 : Scheme := ⟨410415647,[
    ⟨0,5600000,0,796263957,23149611545790150⟩,
    ⟨1,5300000,0,2241020471,17218072862841839⟩,
    ⟨2,5200000,0,117717833,45965335453266380⟩,
    ⟨2,5300000,0,256976637,47937617940700811⟩,
    ⟨3,5000000,0,50341279,42553584006438079⟩,
    ⟨3,5100000,0,123407011,44180768979447098⟩,
    ⟨3,5200000,0,14576738,45965335453266380⟩,
    ⟨0,4800000,2,61217123,19589247742610000⟩,
    ⟨0,5200000,1,59929488,21298252242288847⟩,
    ⟨0,5200000,2,945854492,21298252242288847⟩,
    ⟨0,5400000,1,122913787,22190861354161395⟩,
    ⟨0,5400000,2,369819673,22190861354161395⟩,
    ⟨0,5400000,6,240442526,22190861354161395⟩,
    ⟨0,5400000,8,267042312,22190861354161395⟩,
    ⟨0,5600000,1,51047078,23149611545790150⟩,
    ⟨0,5600000,2,258344961,23149611545790150⟩,
    ⟨0,5600000,4,469127076,23149611545790150⟩,
    ⟨0,5600000,6,2369921509,23149611545790150⟩,
    ⟨0,5600000,8,243791493,23149611545790150⟩]⟩
def a0_11 : Scheme := ⟨409428954,[
    ⟨0,5600000,0,661690944,22963988230702299⟩,
    ⟨1,5300000,0,2248969285,17125046580358913⟩,
    ⟨2,5200000,0,26335986,45801256296381444⟩,
    ⟨2,5300000,0,329850042,47750361998603162⟩,
    ⟨3,5100000,0,187416863,44036484133491832⟩,
    ⟨3,5200000,0,20485223,45801256296381444⟩,
    ⟨0,5200000,2,687741626,21123147790522683⟩,
    ⟨0,5400000,2,75671473,22011649082835481⟩,
    ⟨0,5400000,3,262973869,22011649082835481⟩,
    ⟨0,5400000,6,654831170,22011649082835481⟩,
    ⟨0,5600000,2,905827785,22963988230702299⟩,
    ⟨0,5600000,3,529597231,22963988230702299⟩,
    ⟨0,5600000,4,1486375845,22963988230702299⟩,
    ⟨0,5600000,6,538999470,22963988230702299⟩,
    ⟨0,5600000,8,576414625,22963988230702299⟩]⟩
def a0_12 : Scheme := ⟨415817691,[
    ⟨0,5600000,0,550905629,22795551963510377⟩,
    ⟨1,5300000,0,1940466304,17038006934841785⟩,
    ⟨2,5300000,0,355796965,47648799716468915⟩,
    ⟨3,5100000,0,208123170,43959559336880057⟩,
    ⟨0,4200000,2,196310818,16756542344360000⟩,
    ⟨0,5200000,2,848313954,20964763671192183⟩,
    ⟨0,5200000,3,235078580,20964763671192183⟩,
    ⟨0,5400000,3,137162802,21849822791703845⟩,
    ⟨0,5400000,8,334449427,21849822791703845⟩,
    ⟨0,5600000,2,470190644,22795551963510377⟩,
    ⟨0,5600000,3,229807760,22795551963510377⟩,
    ⟨0,5600000,6,2540548351,22795551963510377⟩,
    ⟨0,5600000,7,742846091,22795551963510377⟩,
    ⟨0,5600000,8,445932570,22795551963510377⟩]⟩
def a0_13 : Scheme := ⟨415571869,[
    ⟨0,5600000,0,567008004,22643771734952666⟩,
    ⟨1,5300000,0,1928319596,16959837482569933⟩,
    ⟨2,5300000,0,360074597,47552263835579300⟩,
    ⟨3,5100000,0,202678020,43887276644780449⟩,
    ⟨0,5000000,2,927517590,19984444335075000⟩,
    ⟨0,5400000,2,343152730,21703777113889455⟩,
    ⟨0,5400000,3,661832594,21703777113889455⟩,
    ⟨0,5400000,8,221884246,21703777113889455⟩,
    ⟨0,5600000,2,304736060,22643771734952666⟩,
    ⟨0,5600000,4,35036736,22643771734952666⟩,
    ⟨0,5600000,6,2598756410,22643771734952666⟩,
    ⟨0,5600000,7,595633499,22643771734952666⟩,
    ⟨0,5600000,8,443768492,22643771734952666⟩]⟩
def a0_14 : Scheme := ⟨414193702,[
    ⟨0,5600000,0,560778066,22485162884186537⟩,
    ⟨1,5300000,0,1921889273,16869823188949310⟩,
    ⟨2,5300000,0,366044159,47342602958733686⟩,
    ⟨3,5100000,0,195079153,43718585921712807⟩,
    ⟨0,5200000,2,1082394981,20674686570650517⟩,
    ⟨0,5400000,1,12960947,21550194824723532⟩,
    ⟨0,5400000,6,422434817,21550194824723532⟩,
    ⟨0,5400000,8,285838449,21550194824723532⟩,
    ⟨0,5600000,2,414369252,22485162884186537⟩,
    ⟨0,5600000,3,879368230,22485162884186537⟩,
    ⟨0,5600000,6,2686082308,22485162884186537⟩,
    ⟨0,5600000,8,349511809,22485162884186537⟩]⟩
def a0_15 : Scheme := ⟨413956003,[
    ⟨0,5600000,0,454081355,22377979697340351⟩,
    ⟨1,5300000,0,1918871381,16813977327361628⟩,
    ⟨2,5200000,0,8158422,45359314565682909⟩,
    ⟨2,5300000,0,359414061,47246233931215495⟩,
    ⟨3,5100000,0,193369723,43644226147068537⟩,
    ⟨0,5400000,6,1640173970,21446810777498225⟩,
    ⟨0,5400000,8,223761905,21446810777498225⟩,
    ⟨0,5600000,2,1618048803,22377979697340351⟩,
    ⟨0,5600000,3,751390510,22377979697340351⟩,
    ⟨0,5600000,6,1132758384,22377979697340351⟩,
    ⟨0,5600000,7,550198369,22377979697340351⟩,
    ⟨0,5600000,8,432346344,22377979697340351⟩]⟩
def a0_16 : Scheme := ⟨414554035,[
    ⟨0,5600000,0,490675291,22251716810158640⟩,
    ⟨1,5300000,0,1915815113,16746104311891239⟩,
    ⟨2,5200000,0,296891591,45224987759419699⟩,
    ⟨2,5300000,0,75610642,47094575604857070⟩,
    ⟨3,5100000,0,195447625,43524237913486659⟩,
    ⟨0,5200000,2,414365726,20456039566203982⟩,
    ⟨0,5200000,3,376537448,20456039566203982⟩,
    ⟨0,5400000,2,243481995,21325080316008462⟩,
    ⟨0,5600000,1,120717660,22251716810158640⟩,
    ⟨0,5600000,3,259368174,22251716810158640⟩,
    ⟨0,5600000,6,524235473,22251716810158640⟩,
    ⟨0,5600000,8,4264465395,22251716810158640⟩]⟩
def a0_17 : Scheme := ⟨414303632,[
    ⟨0,5600000,0,417558049,22167105687135733⟩,
    ⟨1,5300000,0,1914181688,16701089666523545⟩,
    ⟨2,5200000,0,285763230,45223986806773775⟩,
    ⟨2,5300000,0,85877829,47092394783925415⟩,
    ⟨3,5100000,0,196221894,43523134397098419⟩,
    ⟨0,5200000,3,448955004,20376305130780934⟩,
    ⟨0,5400000,2,723662349,21243893324636070⟩,
    ⟨0,5400000,3,240188109,21243893324636070⟩,
    ⟨0,5400000,8,1051041353,21243893324636070⟩,
    ⟨0,5600000,3,327847806,22167105687135733⟩,
    ⟨0,5600000,4,535530156,22167105687135733⟩,
    ⟨0,5600000,8,3027341442,22167105687135733⟩]⟩
def a0_18 : Scheme := ⟨414101098,[
    ⟨0,5600000,0,355918181,22080004632929284⟩,
    ⟨1,5300000,0,1911384209,16656380064391171⟩,
    ⟨2,5200000,0,277789775,45136311181377868⟩,
    ⟨2,5300000,0,93357759,46993012672733699⟩,
    ⟨3,5100000,0,196619446,43446317252694213⟩,
    ⟨0,5000000,2,632560370,19474514675055000⟩,
    ⟨0,5200000,1,139231562,20292782377000048⟩,
    ⟨0,5400000,3,167955717,21159258671025264⟩,
    ⟨0,5600000,3,502833336,22080004632929284⟩,
    ⟨0,5600000,6,598117265,22080004632929284⟩,
    ⟨0,5600000,8,4433291409,22080004632929284⟩]⟩
def a0_19 : Scheme := ⟨412702861,[
    ⟨0,5600000,0,434208976,22031707637401368⟩,
    ⟨1,5300000,0,1910616201,16630684136611835⟩,
    ⟨2,5300000,0,366769370,46991975176002185⟩,
    ⟨3,5100000,0,194156006,43445307451619562⟩,
    ⟨0,4800000,6,116925763,18618331604285000⟩,
    ⟨0,5200000,2,79410962,20247558031871599⟩,
    ⟨0,5200000,3,336051485,20247558031871599⟩,
    ⟨0,5400000,2,27413755,21112592602592145⟩,
    ⟨0,5400000,3,407215710,21112592602592145⟩,
    ⟨0,5400000,8,2883946103,21112592602592145⟩,
    ⟨0,5600000,1,81546828,22031707637401368⟩,
    ⟨0,5600000,2,546498211,22031707637401368⟩,
    ⟨0,5600000,3,95428918,22031707637401368⟩,
    ⟨0,5600000,6,430066053,22031707637401368⟩,
    ⟨0,5600000,8,1294166132,22031707637401368⟩]⟩
def a0_20 : Scheme := ⟨412444636,[
    ⟨0,5600000,0,396259879,21979216595184695⟩,
    ⟨1,5300000,0,1909530582,16603356094704756⟩,
    ⟨2,5300000,0,367335374,46888010211951821⟩,
    ⟨3,5100000,0,139805779,43364340443362959⟩,
    ⟨3,5200000,0,52382540,45043704368349963⟩,
    ⟨0,5000000,2,653216719,19378640706810000⟩,
    ⟨0,5000000,8,133638750,19378640706810000⟩,
    ⟨0,5200000,3,48611980,20197367234296247⟩,
    ⟨0,5400000,6,1581278144,21060531504516816⟩,
    ⟨0,5400000,8,429718168,21060531504516816⟩,
    ⟨0,5600000,2,591981001,21979216595184695⟩,
    ⟨0,5600000,3,742064647,21979216595184695⟩,
    ⟨0,5600000,7,752849261,21979216595184695⟩,
    ⟨0,5600000,8,1440271342,21979216595184695⟩]⟩
def a0_21 : Scheme := ⟨411847834,[
    ⟨0,5600000,0,406943408,21930334971045865⟩,
    ⟨1,5300000,0,1909346290,16577299728812574⟩,
    ⟨2,5300000,0,230771163,46886605105158646⟩,
    ⟨2,5400000,0,132801389,48927120900888777⟩,
    ⟨3,5100000,0,194383361,43363695199040550⟩,
    ⟨0,5000000,2,671102482,19333400182635000⟩,
    ⟨0,5200000,3,339657416,20151076960074859⟩,
    ⟨0,5400000,3,403962830,21013211880337050⟩,
    ⟨0,5600000,3,343035021,21930334971045865⟩,
    ⟨0,5600000,6,1040361674,21930334971045865⟩,
    ⟨0,5600000,8,3552987657,21930334971045865⟩]⟩
def a0_22 : Scheme := ⟨410620643,[
    ⟨0,5600000,0,435612726,21878816778358151⟩,
    ⟨1,5300000,0,1908955073,16549894528089666⟩,
    ⟨2,5300000,0,27997731,46885766593355856⟩,
    ⟨2,5400000,0,331855637,48925328654401578⟩,
    ⟨3,5100000,0,115176304,43363144224120564⟩,
    ⟨3,5200000,0,76364427,45042922181299973⟩,
    ⟨0,5000000,2,503289961,19286362010520000⟩,
    ⟨0,5400000,3,744073151,20964035755266060⟩,
    ⟨0,5400000,6,1666136292,20964035755266060⟩,
    ⟨0,5400000,8,1162837279,20964035755266060⟩,
    ⟨0,5600000,2,695963894,21878816778358151⟩,
    ⟨0,5600000,3,345840369,21878816778358151⟩,
    ⟨0,5600000,6,756954625,21878816778358151⟩,
    ⟨0,5600000,8,409605549,21878816778358151⟩]⟩
def a0_23 : Scheme := ⟨410107815,[
    ⟨0,5600000,0,369665410,21822505661790638⟩,
    ⟨1,5300000,0,1907673043,16522976265400161⟩,
    ⟨2,5400000,0,360538579,48803291075118042⟩,
    ⟨3,5200000,0,187199753,44949293967242765⟩,
    ⟨0,4800000,2,6887884,18430291964840000⟩,
    ⟨0,5000000,2,813328315,19234230545640000⟩,
    ⟨0,5200000,2,169023503,20049482280777012⟩,
    ⟨0,5200000,3,341508633,20049482280777012⟩,
    ⟨0,5400000,3,417426698,20911908704629929⟩,
    ⟨0,5600000,2,85971036,21822505661790638⟩,
    ⟨0,5600000,3,95103925,21822505661790638⟩,
    ⟨0,5600000,6,1171616688,21822505661790638⟩,
    ⟨0,5600000,7,599783430,21822505661790638⟩,
    ⟨0,5600000,8,2720337596,21822505661790638⟩]⟩
def a0_24 : Scheme := ⟨409989552,[
    ⟨0,5600000,0,319673287,21770398782713672⟩,
    ⟨1,5300000,0,1906715256,16496425991582438⟩,
    ⟨2,5400000,0,360449866,48801495049694910⟩,
    ⟨3,5200000,0,187312559,44948609906089596⟩,
    ⟨0,5000000,2,783090468,19187491991085000⟩,
    ⟨0,5200000,3,357397169,20001315308991990⟩,
    ⟨0,5400000,2,181114581,20862679092180354⟩,
    ⟨0,5600000,2,493148827,21770398782713672⟩,
    ⟨0,5600000,3,544853978,21770398782713672⟩,
    ⟨0,5600000,6,2458965775,21770398782713672⟩,
    ⟨0,5600000,7,564404559,21770398782713672⟩,
    ⟨0,5600000,8,1137147312,21770398782713672⟩]⟩
def a0_25 : Scheme := ⟨409871428,[
    ⟨0,5600000,0,291515181,21717894115961162⟩,
    ⟨1,5300000,0,1905737840,16469852984790309⟩,
    ⟨2,5400000,0,360361384,48799608354281502⟩,
    ⟨3,5200000,0,187425074,44948246023026719⟩,
    ⟨0,5200000,3,309549101,19952481355464171⟩,
    ⟨0,5400000,2,834564845,20812664494910718⟩,
    ⟨0,5400000,3,499414927,20812664494910718⟩,
    ⟨0,5600000,3,360526784,21717894115961162⟩,
    ⟨0,5600000,6,1462602271,21717894115961162⟩,
    ⟨0,5600000,8,3102052532,21717894115961162⟩]⟩
def a0_26 : Scheme := ⟨411845101,[
    ⟨0,5600000,0,1030183114,21659614537509975⟩,
    ⟨1,5300000,0,1904009945,16442441556696345⟩,
    ⟨2,5300000,0,366094948,46672647490744814⟩,
    ⟨3,5100000,0,195014503,43196071025580834⟩,
    ⟨0,4200000,2,19280169,15896463261310000⟩,
    ⟨0,5000000,2,48930004,19087723138110000⟩,
    ⟨0,5000000,3,31190165,19087723138110000⟩,
    ⟨0,5200000,2,122585510,19895632475125764⟩,
    ⟨0,5200000,3,288697646,19895632475125764⟩,
    ⟨0,5400000,1,100348801,20755023952428231⟩,
    ⟨0,5400000,8,183832419,20755023952428231⟩,
    ⟨0,5600000,1,83494937,21659614537509975⟩,
    ⟨0,5600000,2,637627329,21659614537509975⟩,
    ⟨0,5600000,3,50555099,21659614537509975⟩,
    ⟨0,5600000,4,2245282641,21659614537509975⟩,
    ⟨0,5600000,6,680937825,21659614537509975⟩,
    ⟨0,5600000,8,343320227,21659614537509975⟩]⟩
def a0_27 : Scheme := ⟨411712046,[
    ⟨0,5600000,0,1003012905,21605009471396455⟩,
    ⟨1,5300000,0,1903007905,16414171379431420⟩,
    ⟨2,5300000,0,365983852,46671463490199068⟩,
    ⟨3,5100000,0,195155920,43195598691644646⟩,
    ⟨0,4400000,2,9536784,16650779930595000⟩,
    ⟨0,5000000,1,48405227,19037988522795000⟩,
    ⟨0,5200000,3,152482405,19844530617293986⟩,
    ⟨0,5400000,1,47764610,20701482971538954⟩,
    ⟨0,5400000,2,210947461,20701482971538954⟩,
    ⟨0,5400000,3,201851552,20701482971538954⟩,
    ⟨0,5600000,1,101405061,21605009471396455⟩,
    ⟨0,5600000,2,675397961,21605009471396455⟩,
    ⟨0,5600000,4,2233014524,21605009471396455⟩,
    ⟨0,5600000,6,740712774,21605009471396455⟩,
    ⟨0,5600000,8,464686849,21605009471396455⟩]⟩
def a0_28 : Scheme := ⟨411658011,[
    ⟨0,5600000,0,972785303,21551661574623124⟩,
    ⟨1,5300000,0,1899581291,16386982407658322⟩,
    ⟨2,5300000,0,365865839,46670344304131813⟩,
    ⟨3,5100000,0,195306144,43195115259442542⟩,
    ⟨0,5000000,8,110550840,18989452325085000⟩,
    ⟨0,5200000,1,51304854,19794043927386078⟩,
    ⟨0,5400000,3,371318969,20649332894929452⟩,
    ⟨0,5400000,4,81632504,20649332894929452⟩,
    ⟨0,5400000,8,553284935,20649332894929452⟩,
    ⟨0,5600000,1,149519605,21551661574623124⟩,
    ⟨0,5600000,2,763869246,21551661574623124⟩,
    ⟨0,5600000,4,2166625123,21551661574623124⟩,
    ⟨0,5600000,6,341354471,21551661574623124⟩,
    ⟨0,5600000,8,354735539,21551661574623124⟩]⟩
def a0_29 : Scheme := ⟨411015910,[
    ⟨0,5600000,0,953174761,21483328985930104⟩,
    ⟨1,5300000,0,1898800298,16353423990077695⟩,
    ⟨2,5300000,0,368252355,46560182265928946⟩,
    ⟨3,5200000,0,187796906,44756563551578333⟩,
    ⟨0,5000000,8,83855155,18926235426780000⟩,
    ⟨0,5200000,1,35781314,19728930819935874⟩,
    ⟨0,5200000,3,108287215,19728930819935874⟩,
    ⟨0,5200000,6,137136666,19728930819935874⟩,
    ⟨0,5400000,1,157860692,20582221919184744⟩,
    ⟨0,5400000,8,417124573,20582221919184744⟩,
    ⟨0,5600000,2,821525874,21483328985930104⟩,
    ⟨0,5600000,3,341686716,21483328985930104⟩,
    ⟨0,5600000,4,2231911760,21483328985930104⟩,
    ⟨0,5600000,6,318259640,21483328985930104⟩,
    ⟨0,5600000,8,320123904,21483328985930104⟩]⟩
def a0_30 : Scheme := ⟨410804610,[
    ⟨0,5600000,0,917256393,21384116848991599⟩,
    ⟨1,5300000,0,1896192333,16303347479676473⟩,
    ⟨2,5300000,0,368141898,46558336686119182⟩,
    ⟨3,5200000,0,187934242,44755159311532488⟩,
    ⟨0,5400000,1,88674535,20485463330490660⟩,
    ⟨0,5400000,3,463283218,20485463330490660⟩,
    ⟨0,5400000,8,283581365,20485463330490660⟩,
    ⟨0,5600000,2,946295642,21384116848991599⟩,
    ⟨0,5600000,3,314947405,21384116848991599⟩,
    ⟨0,5600000,4,1856900716,21384116848991599⟩,
    ⟨0,5600000,6,230682105,21384116848991599⟩,
    ⟨0,5600000,8,856052027,21384116848991599⟩]⟩
def a0_31 : Scheme := ⟨408934795,[
    ⟨0,5600000,0,888610220,21277134143689581⟩,
    ⟨1,5300000,0,1895166831,16252953154322780⟩,
    ⟨2,5400000,0,359637799,48417887912318847⟩,
    ⟨3,5200000,0,188345177,44653571023179429⟩,
    ⟨0,5200000,3,278719089,19533492140240449⟩,
    ⟨0,5400000,2,71935997,20382234796048092⟩,
    ⟨0,5400000,3,287860994,20382234796048092⟩,
    ⟨0,5400000,6,190042978,20382234796048092⟩,
    ⟨0,5600000,1,166707765,21277134143689581⟩,
    ⟨0,5600000,2,828127415,21277134143689581⟩,
    ⟨0,5600000,4,2210227142,21277134143689581⟩,
    ⟨0,5600000,6,528982967,21277134143689581⟩,
    ⟨0,5600000,8,534017754,21277134143689581⟩]⟩
def a0_32 : Scheme := ⟨408796485,[
    ⟨0,5600000,0,833782981,21167043063486662⟩,
    ⟨1,5300000,0,1889526447,16201748514633590⟩,
    ⟨2,5400000,0,359448926,48287775095739471⟩,
    ⟨3,5200000,0,188585345,44554127661531157⟩,
    ⟨0,5400000,2,36770838,20276581236641376⟩,
    ⟨0,5400000,4,510900990,20276581236641376⟩,
    ⟨0,5400000,6,316699153,20276581236641376⟩,
    ⟨0,5600000,1,162774909,21167043063486662⟩,
    ⟨0,5600000,2,898817856,21167043063486662⟩,
    ⟨0,5600000,3,630320332,21167043063486662⟩,
    ⟨0,5600000,4,1716283838,21167043063486662⟩,
    ⟨0,5600000,6,414926249,21167043063486662⟩,
    ⟨0,5600000,8,507800472,21167043063486662⟩]⟩
def a0_33 : Scheme := ⟨408599384,[
    ⟨0,5700000,0,697264269,21666980475019407⟩,
    ⟨1,5300000,0,1885765192,16149855385523074⟩,
    ⟨2,5400000,0,359265535,48284502624091188⟩,
    ⟨3,5200000,0,188818544,44552681044084357⟩,
    ⟨0,5000000,3,139035554,18536972805780000⟩,
    ⟨0,5200000,3,237080213,19331509526347110⟩,
    ⟨0,5200000,6,149576767,19331509526347110⟩,
    ⟨0,5200000,8,125242567,19331509526347110⟩,
    ⟨0,5400000,1,136073536,20173800812358528⟩,
    ⟨0,5400000,2,4773092,20173800812358528⟩,
    ⟨0,5400000,3,76929380,20173800812358528⟩,
    ⟨0,5400000,8,135987386,20173800812358528⟩,
    ⟨0,5600000,2,910304813,21059744163893175⟩,
    ⟨0,5600000,3,337855652,21059744163893175⟩,
    ⟨0,5600000,4,2227536060,21059744163893175⟩,
    ⟨0,5600000,6,533232137,21059744163893175⟩,
    ⟨0,5600000,8,407967649,21059744163893175⟩]⟩
def a0_34 : Scheme := ⟨408500313,[
    ⟨0,5700000,0,622554106,21477229656496335⟩,
    ⟨1,5300000,0,1881737356,16114312876788311⟩,
    ⟨2,5400000,0,359093389,48150438354693045⟩,
    ⟨3,5200000,0,189037444,44447839877404229⟩,
    ⟨0,5200000,6,154610703,19257234670335461⟩,
    ⟨0,5400000,1,37741850,20100027075873921⟩,
    ⟨0,5400000,4,710570023,20100027075873921⟩,
    ⟨0,5600000,2,807424671,20979568292562269⟩,
    ⟨0,5600000,3,1145622022,20979568292562269⟩,
    ⟨0,5600000,4,1486858964,20979568292562269⟩,
    ⟨0,5600000,6,609753794,20979568292562269⟩,
    ⟨0,5600000,8,611089807,20979568292562269⟩]⟩
def a0_35 : Scheme := ⟨408339455,[
    ⟨0,5700000,0,588120577,21362239739567727⟩,
    ⟨1,5300000,0,1880708389,16079839397941905⟩,
    ⟨2,5400000,0,359000579,48148351698930984⟩,
    ⟨3,5200000,0,189155460,44446932259489331⟩,
    ⟨0,4200000,2,57729425,15324516893460000⟩,
    ⟨0,4600000,4,47004559,16862736907860000⟩,
    ⟨0,5000000,4,135652056,18400956922260000⟩,
    ⟨0,5400000,3,902985915,20030841455175246⟩,
    ⟨0,5600000,2,1152631162,20904717790630100⟩,
    ⟨0,5600000,3,384248069,20904717790630100⟩,
    ⟨0,5600000,4,1565398343,20904717790630100⟩,
    ⟨0,5600000,6,809346771,20904717790630100⟩,
    ⟨0,5600000,8,573317144,20904717790630100⟩]⟩
def a0_36 : Scheme := ⟨408239811,[
    ⟨0,5700000,0,567091761,21288140076086217⟩,
    ⟨1,5300000,0,1876472556,16043675344897328⟩,
    ⟨2,5400000,0,358892964,48146443053243174⟩,
    ⟨3,5200000,0,189292300,44446615694399698⟩,
    ⟨0,4800000,4,258137719,17565284214240000⟩,
    ⟨0,5200000,3,323307443,19122024531452073⟩,
    ⟨0,5400000,1,128859291,19956653335796115⟩,
    ⟨0,5400000,3,214023905,19956653335796115⟩,
    ⟨0,5600000,2,1011145024,20831510592476238⟩,
    ⟨0,5600000,3,387204105,20831510592476238⟩,
    ⟨0,5600000,4,1998102717,20831510592476238⟩,
    ⟨0,5600000,6,811837717,20831510592476238⟩,
    ⟨0,5600000,8,531726500,20831510592476238⟩]⟩
def a0_37 : Scheme := ⟨408141648,[
    ⟨0,5700000,0,483012042,21203633288497869⟩,
    ⟨1,5300000,0,1872130994,16006370928945362⟩,
    ⟨2,5400000,0,358719646,48008438921507409⟩,
    ⟨3,5200000,0,189512691,44339014389111190⟩,
    ⟨0,5200000,3,557989370,19039144355187616⟩,
    ⟨0,5200000,8,517989597,19039144355187616⟩,
    ⟨0,5400000,1,103298675,19875738805499616⟩,
    ⟨0,5400000,3,108825535,19875738805499616⟩,
    ⟨0,5400000,4,104388712,19875738805499616⟩,
    ⟨0,5600000,2,893682844,20749124320828528⟩,
    ⟨0,5600000,3,397084865,20749124320828528⟩,
    ⟨0,5600000,4,2123715127,20749124320828528⟩,
    ⟨0,5600000,6,412090298,20749124320828528⟩,
    ⟨0,5600000,8,605202069,20749124320828528⟩]⟩
def a0_38 : Scheme := ⟨407975421,[
    ⟨0,5700000,0,427756977,21135484410385683⟩,
    ⟨1,5300000,0,1871012690,15970960315862208⟩,
    ⟨2,5400000,0,358625280,48005952200436468⟩,
    ⟨3,5200000,0,189632685,44338273665076237⟩,
    ⟨0,5600000,2,293073309,20672031928692821⟩,
    ⟨0,5600000,4,1882056165,20672031928692821⟩,
    ⟨0,5600000,5,2315210227,20672031928692821⟩,
    ⟨0,5600000,6,813589067,20672031928692821⟩,
    ⟨0,5600000,8,623646651,20672031928692821⟩]⟩
def a0_39 : Scheme := ⟨407814421,[
    ⟨0,5700000,0,354083546,21059672440720977⟩,
    ⟨1,5300000,0,1866376052,15933287999867392⟩,
    ⟨2,5400000,0,358832570,47868177498038712⟩,
    ⟨3,5200000,0,162386666,44230090152860308⟩,
    ⟨3,5300000,0,26369195,45963834928659626⟩,
    ⟨0,4800000,4,258491754,17347812166825000⟩,
    ⟨0,5200000,1,74141536,18890205989897522⟩,
    ⟨0,5400000,4,405737500,19717464910423446⟩,
    ⟨0,5600000,2,154317820,20586039901486243⟩,
    ⟨0,5600000,4,1540458902,20586039901486243⟩,
    ⟨0,5600000,5,2076684844,20586039901486243⟩,
    ⟨0,5600000,6,609525120,20586039901486243⟩,
    ⟨0,5600000,8,949408713,20586039901486243⟩]⟩
def a0_40 : Scheme := ⟨407781259,[
    ⟨0,5700000,0,276272688,20986397267201604⟩,
    ⟨1,5300000,0,1861852060,15895909220007641⟩,
    ⟨2,5400000,0,358244667,47866174744789935⟩,
    ⟨3,5200000,0,190116668,44229838429174941⟩,
    ⟨0,4200000,2,13418421,15015824570995000⟩,
    ⟨0,5200000,8,660495147,18813517669308630⟩,
    ⟨0,5400000,4,862494391,19641535270046844⟩,
    ⟨0,5600000,4,1157200111,20507093882075493⟩,
    ⟨0,5600000,5,2472793577,20507093882075493⟩,
    ⟨0,5600000,6,366042076,20507093882075493⟩,
    ⟨0,5600000,8,687114633,20507093882075493⟩]⟩
def a0_41 : Scheme := ⟨407615978,[
    ⟨0,5700000,0,124146085,20915515897637064⟩,
    ⟨1,5300000,0,1860871056,15859479487144424⟩,
    ⟨2,5400000,0,357677551,47864186749524996⟩,
    ⟨3,5200000,0,190837808,44228895970249249⟩,
    ⟨0,5600000,2,88549208,20427679808502071⟩,
    ⟨0,5600000,4,2142683121,20427679808502071⟩,
    ⟨0,5600000,5,2568677125,20427679808502071⟩,
    ⟨0,5600000,6,913651979,20427679808502071⟩,
    ⟨0,5600000,8,798982034,20427679808502071⟩]⟩
def a0_42 : Scheme := ⟨406477726,[
    ⟨0,5700000,0,112616874,20835256388891295⟩,
    ⟨1,5300000,0,1857435061,15819505289245438⟩,
    ⟨2,5400000,0,124702050,47719046881515372⟩,
    ⟨2,5500000,0,227280511,49805897292476417⟩,
    ⟨3,5200000,0,191657108,44114660335959246⟩,
    ⟨0,4800000,4,246543601,17129832005125000⟩,
    ⟨0,5000000,3,131000224,17877885528811831⟩,
    ⟨0,5400000,3,975563767,19478388829269933⟩,
    ⟨0,5400000,4,801918370,19478388829269933⟩,
    ⟨0,5400000,8,118082356,19478388829269933⟩,
    ⟨0,5600000,2,1100507023,20336245534803132⟩,
    ⟨0,5600000,3,437394976,20336245534803132⟩,
    ⟨0,5600000,4,1147927650,20336245534803132⟩,
    ⟨0,5600000,6,914975172,20336245534803132⟩,
    ⟨0,5600000,8,659389381,20336245534803132⟩]⟩
def a0_43 : Scheme := ⟨405173589,[
    ⟨0,5700000,0,24105996,20758846164622707⟩,
    ⟨1,5300000,0,1879323649,15782258902037365⟩,
    ⟨2,5500000,0,350052320,49802534729337723⟩,
    ⟨3,5200000,0,190642350,44113839583615109⟩,
    ⟨0,5200000,4,724544916,18578508140832520⟩,
    ⟨0,5600000,2,7163641,20253492000433969⟩,
    ⟨0,5600000,4,1500021077,20253492000433969⟩,
    ⟨0,5600000,5,2661017887,20253492000433969⟩,
    ⟨0,5600000,6,894109336,20253492000433969⟩,
    ⟨0,5600000,8,896331882,20253492000433969⟩]⟩
def a0_44 : Scheme := ⟨406863305,[
    ⟨0,5700000,0,226599099,20675003677378245⟩,
    ⟨1,5300000,0,1844839815,15738781476069897⟩,
    ⟨2,5400000,0,360553800,47568331090272069⟩,
    ⟨3,5300000,0,182926299,45700784159533206⟩,
    ⟨0,5000000,4,114973313,17709261899456787⟩,
    ⟨0,5000000,5,230886711,17709261899456787⟩,
    ⟨0,5200000,5,801636389,18483870425184453⟩,
    ⟨0,5400000,3,455495355,19305847113875802⟩,
    ⟨0,5600000,2,828343933,20157479968567326⟩,
    ⟨0,5600000,3,430464786,20157479968567326⟩,
    ⟨0,5600000,4,1287541291,20157479968567326⟩,
    ⟨0,5600000,6,1135248606,20157479968567326⟩,
    ⟨0,5600000,8,923670655,20157479968567326⟩]⟩
def a0_45 : Scheme := ⟨406673449,[
    ⟨0,5700000,0,82254059,20599559419863996⟩,
    ⟨1,5300000,0,1844067069,15704119328785693⟩,
    ⟨2,5400000,0,360436580,47566515940157907⟩,
    ⟨3,5300000,0,183071967,45699846508758762⟩,
    ⟨0,4800000,4,60211357,16895846319100000⟩,
    ⟨0,5000000,5,247669264,17634447753312474⟩,
    ⟨0,5200000,5,824219681,18407474075164649⟩,
    ⟨0,5400000,1,154581200,19225097492078142⟩,
    ⟨0,5400000,3,8442062,19225097492078142⟩,
    ⟨0,5400000,6,1052684764,19225097492078142⟩,
    ⟨0,5400000,8,124000383,19225097492078142⟩,
    ⟨0,5600000,2,842720223,20074749197892516⟩,
    ⟨0,5600000,3,445546003,20074749197892516⟩,
    ⟨0,5600000,4,475640662,20074749197892516⟩,
    ⟨0,5600000,6,1332841969,20074749197892516⟩,
    ⟨0,5600000,8,909878904,20074749197892516⟩]⟩
def a0_46 : Scheme := ⟨398244293,[
    ⟨0,5700000,0,276825248,20500383680366382⟩,
    ⟨1,5400000,0,1804783357,16953341609326044⟩,
    ⟨2,5400000,0,359392643,47563919345579490⟩,
    ⟨3,5300000,0,184369256,45699046399146071⟩,
    ⟨0,5200000,5,723424281,18306620111688846⟩,
    ⟨0,5400000,1,3808351,19116391808016090⟩,
    ⟨0,5600000,2,65942041,19967391574221811⟩,
    ⟨0,5600000,4,1448303233,19967391574221811⟩,
    ⟨0,5600000,5,1733616507,19967391574221811⟩,
    ⟨0,5600000,6,1122373576,19967391574221811⟩,
    ⟨0,5600000,8,1034689220,19967391574221811⟩]⟩
def a0_47 : Scheme := ⟨396534788,[
    ⟨0,5700000,0,240628573,20386934949202194⟩,
    ⟨1,5400000,0,1802679382,16722963977421858⟩,
    ⟨2,5400000,0,14120887,47409253080934482⟩,
    ⟨2,5500000,0,337453049,49448065644284219⟩,
    ⟨3,5300000,0,184766604,45562420296480327⟩,
    ⟨0,4400000,2,95841884,15233307524055000⟩,
    ⟨0,5000000,2,54764266,17420673163713144⟩,
    ⟨0,5400000,1,9635085,18991928293032033⟩,
    ⟨0,5400000,4,265394712,18991928293032033⟩,
    ⟨0,5400000,6,685130288,18991928293032033⟩,
    ⟨0,5400000,8,179459786,18991928293032033⟩,
    ⟨0,5600000,4,900367814,19840210053363772⟩,
    ⟨0,5600000,5,2454336609,19840210053363772⟩,
    ⟨0,5600000,6,749110517,19840210053363772⟩,
    ⟨0,5600000,8,796702770,19840210053363772⟩]⟩
def a0_48 : Scheme := ⟨396807303,[
    ⟨1,5400000,0,1790658418,16596592469238968⟩,
    ⟨2,5500000,0,352502946,49317380023736160⟩,
    ⟨3,5300000,0,183196525,45464269177714555⟩,
    ⟨0,5200000,3,219224892,18043211146514314⟩,
    ⟨0,5200000,5,676952023,18043211146514314⟩,
    ⟨0,5400000,1,71503367,18843426347269625⟩,
    ⟨0,5400000,5,274908157,18843426347269625⟩,
    ⟨0,5400000,6,1342019826,18843426347269625⟩,
    ⟨0,5400000,7,231043570,18843426347269625⟩,
    ⟨0,5600000,1,92543570,19692079002826476⟩,
    ⟨0,5600000,2,428612954,19692079002826476⟩,
    ⟨0,5600000,4,1228868982,19692079002826476⟩,
    ⟨0,5600000,6,562778476,19692079002826476⟩,
    ⟨0,5600000,7,372455217,19692079002826476⟩,
    ⟨0,5600000,8,1148268436,19692079002826476⟩]⟩
def a0_49 : Scheme := ⟨396643576,[
    ⟨1,5400000,0,1782931721,16374818577638884⟩,
    ⟨2,5500000,0,353731911,49312984297401510⟩,
    ⟨3,5300000,0,181635364,45462523605737078⟩,
    ⟨0,5000000,1,48632470,17155765034177522⟩,
    ⟨0,5000000,3,60055844,17155765034177522⟩,
    ⟨0,5200000,3,237697927,17916992495972482⟩,
    ⟨0,5200000,5,378357133,17916992495972482⟩,
    ⟨0,5400000,4,680620858,18712920239101634⟩,
    ⟨0,5400000,5,435008316,18712920239101634⟩,
    ⟨0,5400000,6,484284605,18712920239101634⟩,
    ⟨0,5400000,7,597633028,18712920239101634⟩,
    ⟨0,5600000,1,38101464,19557752049135938⟩,
    ⟨0,5600000,2,429876816,19557752049135938⟩,
    ⟨0,5600000,4,893022775,19557752049135938⟩,
    ⟨0,5600000,6,633352250,19557752049135938⟩,
    ⟨0,5600000,7,800252145,19557752049135938⟩,
    ⟨0,5600000,8,909256376,19557752049135938⟩]⟩
def a0_50 : Scheme := ⟨395919626,[
    ⟨0,5700000,0,46593205,19987982741356265⟩,
    ⟨1,5400000,0,1794543220,16062882192042542⟩,
    ⟨2,5500000,0,352734138,49123679924101429⟩,
    ⟨3,5300000,0,182902841,45316702261487800⟩,
    ⟨0,5200000,7,396328275,17753485148205950⟩,
    ⟨0,5400000,1,149020804,18541753610319688⟩,
    ⟨0,5400000,5,631089033,18541753610319688⟩,
    ⟨0,5400000,6,1487162575,18541753610319688⟩,
    ⟨0,5400000,7,231554677,18541753610319688⟩,
    ⟨0,5400000,8,131343096,18541753610319688⟩,
    ⟨0,5600000,2,317573621,19387760381010900⟩,
    ⟨0,5600000,4,714560461,19387760381010900⟩,
    ⟨0,5600000,5,729379649,19387760381010900⟩,
    ⟨0,5600000,6,698614646,19387760381010900⟩,
    ⟨0,5600000,8,933147573,19387760381010900⟩]⟩
def a0_51 : Scheme := ⟨393778691,[
    ⟨1,5400000,0,1808907416,16070507790403488⟩,
    ⟨2,5600000,0,363248894,51242823240202524⟩,
    ⟨3,5400000,0,155969876,47060698275882328⟩,
    ⟨0,5200000,3,277232275,17560425495170663⟩,
    ⟨0,5200000,8,1163943840,17560425495170663⟩,
    ⟨0,5400000,1,94251795,18343832194645542⟩,
    ⟨0,5400000,7,89511937,18343832194645542⟩,
    ⟨0,5400000,8,207308377,18343832194645542⟩,
    ⟨0,5600000,4,1465631632,19189508443914096⟩,
    ⟨0,5600000,5,1527589507,19189508443914096⟩,
    ⟨0,5600000,6,612667463,19189508443914096⟩,
    ⟨0,5600000,8,1054651575,19189508443914096⟩]⟩
def a0_52 : Scheme := ⟨391531825,[
    ⟨1,5400000,0,1882553957,15885045483645792⟩,
    ⟨2,5600000,0,369626740,51231429545371383⟩,
    ⟨3,5300000,0,151236708,45255438703913396⟩,
    ⟨0,5000000,6,181025880,16531980856990882⟩,
    ⟨0,5000000,7,130870561,16531980856990882⟩,
    ⟨0,5200000,6,620811694,17268559419456289⟩,
    ⟨0,5400000,1,83565354,18048150635368809⟩,
    ⟨0,5400000,6,758194219,18048150635368809⟩,
    ⟨0,5400000,8,210646906,18048150635368809⟩,
    ⟨0,5600000,6,623016479,18893290896137630⟩,
    ⟨0,5600000,7,3636619893,18893290896137630⟩,
    ⟨0,5600000,8,185564230,18893290896137630⟩]⟩
def a0_53 : Scheme := ⟨389018691,[
    ⟨1,5400000,0,1891532608,15729458367063541⟩,
    ⟨2,5700000,0,361926182,53183938409390801⟩,
    ⟨3,5300000,0,151236707,44972812411399215⟩,
    ⟨0,5000000,2,145675957,16165985737406904⟩,
    ⟨0,5000000,3,610988555,16165985737406904⟩,
    ⟨0,5200000,2,208709158,16900087999081260⟩,
    ⟨0,5200000,3,290305225,16900087999081260⟩,
    ⟨0,5400000,1,92361579,17660551336734999⟩,
    ⟨0,5400000,4,282697250,17660551336734999⟩,
    ⟨0,5400000,5,829753472,17660551336734999⟩,
    ⟨0,5600000,4,401413904,18510214444953629⟩,
    ⟨0,5600000,5,567835367,18510214444953629⟩,
    ⟨0,5600000,6,2265076585,18510214444953629⟩,
    ⟨0,5800000,1,13294257,21863870758910130⟩,
    ⟨0,5800000,4,714465095,21863870758910130⟩]⟩
def a0_54 : Scheme := ⟨388843200,[
    ⟨1,5400000,0,1859278568,15587457798353341⟩,
    ⟨2,5700000,0,361926180,53158792342818093⟩,
    ⟨3,5300000,0,151236709,44968908341403218⟩,
    ⟨0,5200000,6,246236692,16577711311691034⟩,
    ⟨0,5400000,5,866285625,17332358776090917⟩,
    ⟨0,5400000,7,3724993978,17332358776090917⟩,
    ⟨0,5400000,8,1070402915,17332358776090917⟩,
    ⟨0,5600000,1,146393004,18180209560363899⟩,
    ⟨0,5600000,4,59949847,18180209560363899⟩,
    ⟨0,5600000,7,336114519,18180209560363899⟩]⟩
def a0_55 : Scheme := ⟨387373015,[
    ⟨1,5400000,0,1880303191,15462307103191335⟩,
    ⟨2,5700000,0,361926181,52677343587624471⟩,
    ⟨3,5400000,0,147875892,46411016330334702⟩,
    ⟨0,4200000,4,389239776,12940515792795000⟩,
    ⟨0,5000000,6,151435607,15559790166359307⟩,
    ⟨0,5000000,7,909360956,15559790166359307⟩,
    ⟨0,5400000,7,1064257147,17014491903082986⟩,
    ⟨0,5600000,6,1057787238,17864393572957145⟩,
    ⟨0,5600000,7,2860174456,17864393572957145⟩]⟩
def a0_56 : Scheme := ⟨386723839,[
    ⟨1,5400000,0,1884112515,15359991811348502⟩,
    ⟨2,5700000,0,361926181,52660805458325112⟩,
    ⟨3,5400000,0,147875891,46407483110468637⟩,
    ⟨0,4800000,8,143820752,14666582552167847⟩,
    ⟨0,5000000,5,817942877,15327715973547638⟩,
    ⟨0,5000000,7,535108172,15327715973547638⟩,
    ⟨0,5200000,4,299473286,16032150418969958⟩,
    ⟨0,5400000,2,189043922,16777150515752543⟩,
    ⟨0,5400000,7,867716254,16777150515752543⟩,
    ⟨0,5400000,8,709554790,16777150515752543⟩,
    ⟨0,5600000,2,312706913,17624969720646273⟩,
    ⟨0,5600000,3,1059208803,17624969720646273⟩,
    ⟨0,5600000,5,247422753,17624969720646273⟩,
    ⟨0,5600000,6,195841705,17624969720646273⟩,
    ⟨0,5800000,2,451506573,19944773826889654⟩,
    ⟨0,5800000,3,483415294,19944773826889654⟩,
    ⟨0,6000000,1,116209788,29710443084523292⟩]⟩
def a0_57 : Scheme := ⟨386991774,[
    ⟨1,5400000,0,2010921635,15332515569774711⟩,
    ⟨2,5600000,0,368388163,50546489410609205⟩,
    ⟨3,5300000,0,152844284,44822413675562410⟩,
    ⟨0,5200000,2,19501018,15821136518478223⟩,
    ⟨0,5400000,1,269841680,16562223806500125⟩,
    ⟨0,5400000,2,188982857,16562223806500125⟩,
    ⟨0,5400000,4,321938312,16562223806500125⟩,
    ⟨0,5600000,1,52909685,17412090822022820⟩,
    ⟨0,5600000,4,493226184,17412090822022820⟩,
    ⟨0,5600000,6,1534398663,17412090822022820⟩,
    ⟨0,5600000,7,1370279066,17412090822022820⟩,
    ⟨0,5600000,8,952199023,17412090822022820⟩,
    ⟨0,5800000,4,304210837,19844455667430573⟩]⟩
def a0_58 : Scheme := ⟨386864508,[
    ⟨1,5400000,0,2126323139,15243660643454793⟩,
    ⟨2,5600000,0,370730971,50407993563982376⟩,
    ⟨3,5400000,0,146474538,46485716737145220⟩,
    ⟨0,5200000,1,18701760,15076826155487886⟩,
    ⟨0,5200000,4,324117260,15076826155487886⟩,
    ⟨0,5400000,2,223340204,15823613234954088⟩,
    ⟨0,5400000,6,519420713,15823613234954088⟩,
    ⟨0,5400000,8,588092356,15823613234954088⟩,
    ⟨0,5600000,1,222302769,16681136752600856⟩,
    ⟨0,5600000,4,1021487338,16681136752600856⟩,
    ⟨0,5600000,6,268377225,16681136752600856⟩,
    ⟨0,5600000,7,1090339270,16681136752600856⟩,
    ⟨0,5600000,8,617620317,16681136752600856⟩,
    ⟨0,5800000,1,235655646,19375491405479391⟩,
    ⟨1,5400000,3,20528074,15243660643454793⟩]⟩
def a0_59 : Scheme := ⟨385199526,[
    ⟨1,5400000,0,2000699472,14624782819747440⟩,
    ⟨2,5700000,0,339444871,51490284549445287⟩,
    ⟨3,5400000,0,177013464,45711076698694926⟩,
    ⟨0,5400000,1,49044035,14567811947605000⟩,
    ⟨0,5400000,4,490852863,14567811947605000⟩,
    ⟨0,5400000,6,634102713,14567811947605000⟩,
    ⟨0,5400000,7,306691170,14567811947605000⟩,
    ⟨0,5600000,1,171938937,15139049584417000⟩,
    ⟨0,5600000,2,479026852,15139049584417000⟩,
    ⟨0,5600000,3,201349633,15139049584417000⟩,
    ⟨0,5600000,4,412593242,15139049584417000⟩,
    ⟨0,5600000,6,931789223,15139049584417000⟩,
    ⟨0,5600000,8,701010975,15139049584417000⟩,
    ⟨0,5800000,4,318406424,17479961244743749⟩]⟩
def a0_60 : Scheme := ⟨372802354,[
    ⟨1,5400000,0,1266014144,13155703601796294⟩,
    ⟨1,5500000,0,714435876,14641419867439566⟩,
    ⟨2,5800000,0,386397812,51680734864381712⟩,
    ⟨3,5600000,0,101226373,47840638429861044⟩,
    ⟨0,5200000,2,299860075,12209172908080000⟩,
    ⟨0,5400000,1,119471537,12699009333680000⟩,
    ⟨0,5400000,2,66661275,12699009333680000⟩,
    ⟨0,5600000,1,151782916,13188845759280000⟩,
    ⟨0,5600000,2,729285779,13188845759280000⟩,
    ⟨0,5800000,1,243607664,13678682184880000⟩,
    ⟨0,5800000,2,429667431,13678682184880000⟩,
    ⟨0,5800000,4,1513578407,13678682184880000⟩,
    ⟨0,5800000,6,142883623,13678682184880000⟩,
    ⟨0,6000000,2,213391325,17127187737346557⟩]⟩
def a0_61 : Scheme := ⟨361650972,[
    ⟨1,5400000,0,127030621,6926612464609188⟩,
    ⟨1,5500000,0,596642808,7862562314143386⟩,
    ⟨2,3000000,0,528317842,14046348981480018⟩,
    ⟨2,6300000,0,156475133,56386773540264804⟩,
    ⟨3,6200000,0,75762788,54408676832167334⟩]⟩
def fees0 (b : Bin) : Scheme :=
  if b.lo = 0 then a0_0 else
  if b.lo = 1900 then a0_1 else
  if b.lo = 3000 then a0_2 else
  if b.lo = 3900 then a0_3 else
  if b.lo = 4500 then a0_4 else
  if b.lo = 4830 then a0_5 else
  if b.lo = 5080 then a0_6 else
  if b.lo = 5250 then a0_7 else
  if b.lo = 5380 then a0_8 else
  if b.lo = 5480 then a0_9 else
  if b.lo = 5570 then a0_10 else
  if b.lo = 5650 then a0_11 else
  if b.lo = 5720 then a0_12 else
  if b.lo = 5780 then a0_13 else
  if b.lo = 5830 then a0_14 else
  if b.lo = 5870 then a0_15 else
  if b.lo = 5910 then a0_16 else
  if b.lo = 5940 then a0_17 else
  if b.lo = 5970 then a0_18 else
  if b.lo = 5987 then a0_19 else
  if b.lo = 6004 then a0_20 else
  if b.lo = 6021 then a0_21 else
  if b.lo = 6038 then a0_22 else
  if b.lo = 6055 then a0_23 else
  if b.lo = 6072 then a0_24 else
  if b.lo = 6089 then a0_25 else
  if b.lo = 6106 then a0_26 else
  if b.lo = 6123 then a0_27 else
  if b.lo = 6140 then a0_28 else
  if b.lo = 6160 then a0_29 else
  if b.lo = 6190 then a0_30 else
  if b.lo = 6220 then a0_31 else
  if b.lo = 6250 then a0_32 else
  if b.lo = 6280 then a0_33 else
  if b.lo = 6300 then a0_34 else
  if b.lo = 6320 then a0_35 else
  if b.lo = 6340 then a0_36 else
  if b.lo = 6360 then a0_37 else
  if b.lo = 6380 then a0_38 else
  if b.lo = 6400 then a0_39 else
  if b.lo = 6420 then a0_40 else
  if b.lo = 6440 then a0_41 else
  if b.lo = 6460 then a0_42 else
  if b.lo = 6480 then a0_43 else
  if b.lo = 6500 then a0_44 else
  if b.lo = 6520 then a0_45 else
  if b.lo = 6545 then a0_46 else
  if b.lo = 6570 then a0_47 else
  if b.lo = 6600 then a0_48 else
  if b.lo = 6630 then a0_49 else
  if b.lo = 6660 then a0_50 else
  if b.lo = 6700 then a0_51 else
  if b.lo = 6760 then a0_52 else
  if b.lo = 6820 then a0_53 else
  if b.lo = 6880 then a0_54 else
  if b.lo = 6920 then a0_55 else
  if b.lo = 6960 then a0_56 else
  if b.lo = 7000 then a0_57 else
  if b.lo = 7100 then a0_58 else
  if b.lo = 7250 then a0_59 else
  if b.lo = 7500 then a0_60 else
  if b.lo = 7800 then a0_61 else
  ⟨0,[]⟩
def a1_0 : Scheme := ⟨455352840,[
    ⟨0,5500000,0,454378775,23941116834110000⟩,
    ⟨1,5300000,0,1796876445,17223189589305000⟩,
    ⟨2,5200000,0,376063285,48694823836807122⟩,
    ⟨3,5000000,0,159003254,44618918514874938⟩,
    ⟨3,5100000,0,21233801,46536171472579327⟩,
    ⟨0,4400000,1,16989420,18958102923510000⟩,
    ⟨0,5000000,3,457612463,21676110511110000⟩,
    ⟨0,5000000,4,500905950,21676110511110000⟩,
    ⟨0,5000000,5,584158074,21676110511110000⟩,
    ⟨0,5200000,2,1309087267,22582113040310000⟩,
    ⟨0,5200000,3,143179073,22582113040310000⟩,
    ⟨0,5200000,6,1583172149,22582113040310000⟩,
    ⟨0,5400000,2,383314110,23488115569510000⟩,
    ⟨0,5400000,3,286359279,23488115569510000⟩,
    ⟨0,5400000,6,603277158,23488115569510000⟩,
    ⟨0,5600000,2,195396102,25469423147134140⟩,
    ⟨0,5600000,4,513610751,25469423147134140⟩]⟩
def a1_1 : Scheme := ⟨428008107,[
    ⟨0,5600000,0,750624421,24402480818267545⟩,
    ⟨1,5400000,0,2003132657,17772164126003457⟩,
    ⟨2,5300000,0,10652268,49213044962989799⟩,
    ⟨2,5400000,0,327948265,51673997819104878⟩,
    ⟨3,5100000,0,120888877,45126941231579102⟩,
    ⟨3,5200000,0,80955238,47051246596735134⟩,
    ⟨0,4600000,1,34765751,19864105452710000⟩,
    ⟨0,5200000,1,88762819,22582113040310000⟩,
    ⟨0,5400000,2,1107797760,23488115569510000⟩,
    ⟨0,5400000,4,846715905,23488115569510000⟩,
    ⟨0,5600000,3,151428683,24402480818267545⟩,
    ⟨0,5600000,5,868267042,24402480818267545⟩,
    ⟨0,5600000,6,2479329773,24402480818267545⟩]⟩
def a1_2 : Scheme := ⟨417603470,[
    ⟨0,5700000,0,1107045385,24919601197575776⟩,
    ⟨1,5400000,0,2102711114,17685296823036654⟩,
    ⟨2,5400000,0,82575864,50207860449903906⟩,
    ⟨2,5500000,0,241463588,52748322204914634⟩,
    ⟨3,5200000,0,195226137,45993535316940174⟩,
    ⟨3,5300000,0,14852740,47980334781186428⟩,
    ⟨0,5200000,2,154156937,22582113040310000⟩,
    ⟨0,5400000,4,718556309,23488115569510000⟩,
    ⟨0,5600000,1,75332824,24402480818267545⟩,
    ⟨0,5600000,2,1086287854,24402480818267545⟩,
    ⟨0,5600000,4,257181527,24402480818267545⟩,
    ⟨0,5600000,6,2013171044,24402480818267545⟩,
    ⟨0,5800000,1,175776124,27004680168267403⟩,
    ⟨1,5400000,3,91794170,17685296823036654⟩]⟩
def a1_3 : Scheme := ⟨409093335,[
    ⟨0,5800000,0,1189704315,25017709074881474⟩,
    ⟨1,5500000,0,1892065143,18114468981365216⟩,
    ⟨2,5500000,0,330061619,51379970445735756⟩,
    ⟨3,5200000,0,27537636,45141140243202061⟩,
    ⟨3,5300000,0,168799786,46998611965830573⟩,
    ⟨0,5200000,2,449978656,22155027108445000⟩,
    ⟨0,5400000,2,85613692,23045796848761148⟩,
    ⟨0,5600000,1,220438011,23993492546365653⟩,
    ⟨0,5600000,2,208026403,23993492546365653⟩,
    ⟨0,5800000,1,24493075,25017709074881474⟩,
    ⟨0,5800000,2,477275172,25017709074881474⟩,
    ⟨0,5800000,4,688667345,25017709074881474⟩,
    ⟨0,5800000,6,2321845262,25017709074881474⟩]⟩
def a1_4 : Scheme := ⟨409922072,[
    ⟨0,5800000,0,832382982,24099820003801437⟩,
    ⟨1,5500000,0,1730080010,17711742718784592⟩,
    ⟨2,5500000,0,179809252,50402223559707633⟩,
    ⟨2,5600000,0,123240776,52861781011452600⟩,
    ⟨3,5300000,0,226621199,46277638085231673⟩,
    ⟨0,5200000,2,219580993,21391247766170000⟩,
    ⟨0,5600000,3,276867352,23148656957295489⟩,
    ⟨0,5800000,2,894578889,24099820003801437⟩,
    ⟨0,5800000,3,753196159,24099820003801437⟩,
    ⟨0,5800000,4,558092747,24099820003801437⟩,
    ⟨0,5800000,6,2590918391,24099820003801437⟩,
    ⟨1,5400000,3,1542152,17292408752025174⟩]⟩
def a1_5 : Scheme := ⟨407824972,[
    ⟨0,5900000,0,969532352,23515700636702447⟩,
    ⟨1,5600000,0,1647001042,17889503802010242⟩,
    ⟨2,5500000,0,189654362,49228276485418573⟩,
    ⟨2,5600000,0,106598213,51489431664396555⟩,
    ⟨3,5300000,0,235715632,45378051002096748⟩,
    ⟨0,5600000,1,3883348,22133942303210654⟩,
    ⟨0,5600000,3,774454975,22133942303210654⟩,
    ⟨0,5600000,6,441299714,22133942303210654⟩,
    ⟨0,5800000,2,316476828,23043787858125972⟩,
    ⟨0,5800000,3,181255188,23043787858125972⟩,
    ⟨0,5800000,4,1735898990,23043787858125972⟩,
    ⟨0,5800000,6,290415099,23043787858125972⟩,
    ⟨0,5800000,7,196331025,23043787858125972⟩,
    ⟨0,6000000,2,683257706,26433314552601477⟩]⟩
def a1_6 : Scheme := ⟨389373364,[
    ⟨0,5900000,0,587721446,22551957799498009⟩,
    ⟨1,5600000,0,1738760745,17041392119527497⟩,
    ⟨2,5600000,0,34962767,50653501665855725⟩,
    ⟨2,5700000,0,251484690,53063551190918909⟩,
    ⟨3,5400000,0,231009475,46583812093111293⟩,
    ⟨0,5600000,3,486140709,21225771076728888⟩,
    ⟨0,5800000,1,25711071,22101944309040435⟩,
    ⟨0,5800000,2,944743555,22101944309040435⟩,
    ⟨0,5800000,3,368169644,22101944309040435⟩,
    ⟨0,5800000,4,647123496,22101944309040435⟩,
    ⟨0,5800000,6,566033585,22101944309040435⟩,
    ⟨0,6000000,2,218804857,24323000798451870⟩,
    ⟨0,6000000,3,508088751,24323000798451870⟩,
    ⟨0,6000000,6,1699887551,24323000798451870⟩,
    ⟨1,5600000,3,36676961,17041392119527497⟩]⟩
def a1_7 : Scheme := ⟨381602254,[
    ⟨0,5900000,0,784450554,21351143386124803⟩,
    ⟨1,5600000,0,1904886531,16459228618438804⟩,
    ⟨2,5700000,0,236107713,51984159014446049⟩,
    ⟨2,5800000,0,52212364,54539998256279914⟩,
    ⟨3,5500000,0,221310524,47716690728941753⟩,
    ⟨0,5400000,1,85723680,19279114805804391⟩,
    ⟨0,5400000,5,51059872,19279114805804391⟩,
    ⟨0,5600000,7,534565560,20085134997475323⟩,
    ⟨0,5800000,2,617790322,20919355280776281⟩,
    ⟨0,5800000,3,980921238,20919355280776281⟩,
    ⟨0,6000000,2,541635151,22112272029360969⟩,
    ⟨0,6000000,5,246102103,22112272029360969⟩,
    ⟨0,6000000,6,1528320358,22112272029360969⟩]⟩
def a1_8 : Scheme := ⟨379617524,[
    ⟨1,5700000,0,1530997651,16975454836304811⟩,
    ⟨2,5600000,0,73205902,48697289955348068⟩,
    ⟨2,5700000,0,249300484,50782232637058819⟩,
    ⟨3,4700000,0,10260135,36058689033966774⟩,
    ⟨3,5300000,0,54957440,43502430514952889⟩,
    ⟨3,5400000,0,65171511,45089393555418424⟩,
    ⟨3,5500000,0,56479960,46813944810660855⟩,
    ⟨0,5200000,4,389958427,17121438261587834⟩,
    ⟨0,5400000,4,612631425,17840162563541514⟩,
    ⟨0,5600000,4,232296686,18599571478615734⟩,
    ⟨0,5600000,5,1251798834,18599571478615734⟩,
    ⟨0,5600000,6,329673726,18599571478615734⟩,
    ⟨0,5800000,2,158231765,19396627750510395⟩,
    ⟨0,5800000,4,487055500,19396627750510395⟩,
    ⟨0,5800000,5,657351552,19396627750510395⟩,
    ⟨0,5800000,6,658057218,19396627750510395⟩,
    ⟨0,6000000,4,316600033,20390685286380420⟩,
    ⟨0,6000000,5,465576917,20390685286380420⟩,
    ⟨0,6000000,6,704285295,20390685286380420⟩,
    ⟨1,5000000,1,62078210,13687416816498463⟩,
    ⟨1,5400000,1,66516956,14949571394430801⟩]⟩
def a1_9 : Scheme := ⟨379617524,[
    ⟨0,6000000,0,1237869506,18368160698100693⟩,
    ⟨1,5700000,0,1337684804,15543674352424994⟩,
    ⟨2,5600000,0,272642942,47520613750934241⟩,
    ⟨2,5700000,0,66299758,49431493134471472⟩,
    ⟨3,5400000,0,114032568,44163413956057194⟩,
    ⟨3,5500000,0,54153243,45775440970443063⟩,
    ⟨0,5600000,1,35701067,16573155207411933⟩,
    ⟨0,5600000,2,89643491,16573155207411933⟩,
    ⟨0,5800000,6,511909086,17362131866351454⟩,
    ⟨0,5800000,7,427122877,17362131866351454⟩,
    ⟨0,6000000,1,287215943,18368160698100693⟩,
    ⟨0,6000000,2,257561134,18368160698100693⟩,
    ⟨0,6000000,4,920977269,18368160698100693⟩,
    ⟨0,6000000,6,381869703,18368160698100693⟩,
    ⟨1,5400000,2,253768459,13862312438297672⟩,
    ⟨1,5600000,3,133569201,14816569494223302⟩,
    ⟨1,5600000,4,73895861,14816569494223302⟩]⟩
def a1_10 : Scheme := ⟨379617524,[
    ⟨1,5600000,0,27207373,13406720960010906⟩,
    ⟨1,5700000,0,1162543627,14168693486961036⟩,
    ⟨2,5600000,0,340570422,46028634806592361⟩,
    ⟨3,5400000,0,113742966,42962447088172417⟩,
    ⟨3,5500000,0,54167034,44443062541458024⟩,
    ⟨0,5200000,2,266595392,13485970639130000⟩,
    ⟨0,5400000,2,11268365,14027032650730000⟩,
    ⟨0,5600000,1,11904816,14568094662330000⟩,
    ⟨0,5600000,2,314640279,14568094662330000⟩,
    ⟨0,5600000,3,159578118,14568094662330000⟩,
    ⟨0,5800000,1,271347566,15109156673930000⟩,
    ⟨0,5800000,2,366450392,15109156673930000⟩,
    ⟨0,5800000,4,407633512,15109156673930000⟩,
    ⟨0,5800000,6,162844789,15109156673930000⟩,
    ⟨0,6000000,1,288878340,15650218685530000⟩,
    ⟨0,6000000,2,289094170,15650218685530000⟩,
    ⟨0,6000000,4,605768421,15650218685530000⟩,
    ⟨0,6000000,6,1131691418,15650218685530000⟩,
    ⟨1,5400000,1,63494128,12305138103975000⟩,
    ⟨1,5600000,1,104718732,13406720960010906⟩,
    ⟨1,5600000,2,258422133,13406720960010906⟩,
    ⟨1,5800000,2,89086478,15448144735571562⟩]⟩
def a1_11 : Scheme := ⟨379617524,[
    ⟨1,5600000,0,787351826,10473230700630000⟩,
    ⟨2,5500000,0,403108585,42601557473918685⟩,
    ⟨3,5800000,0,92417605,47030048565656520⟩,
    ⟨0,6800000,3,30454000,14093282586600000⟩,
    ⟨0,8000000,1,1819894708,24025880466084255⟩,
    ⟨1,5400000,6,489887223,10084252773030000⟩,
    ⟨1,5600000,7,20375933,10473230700630000⟩,
    ⟨1,5800000,4,302841100,12416811629887098⟩,
    ⟨1,5800000,6,21940712,12416811629887098⟩,
    ⟨1,5800000,7,199044249,12416811629887098⟩]⟩
def a1_12 : Scheme := ⟨379617524,[
    ⟨2,8600000,0,87879570,838523184525000⟩,
    ⟨3,8600000,0,44379183,838523184525000⟩]⟩
def fees1 (b : Bin) : Scheme :=
  if b.lo = 0 then a1_0 else
  if b.lo = 2500 then a1_1 else
  if b.lo = 3700 then a1_2 else
  if b.lo = 4500 then a1_3 else
  if b.lo = 5000 then a1_4 else
  if b.lo = 5400 then a1_5 else
  if b.lo = 5700 then a1_6 else
  if b.lo = 6000 then a1_7 else
  if b.lo = 6300 then a1_8 else
  if b.lo = 6600 then a1_9 else
  if b.lo = 6900 then a1_10 else
  if b.lo = 7200 then a1_11 else
  if b.lo = 7500 then a1_12 else
  ⟨0,[]⟩
def a2_0 : Scheme := ⟨445063348,[
    ⟨0,5900000,0,290686677,25738554086464617⟩,
    ⟨1,5700000,0,1627911947,18550571719150088⟩,
    ⟨2,5600000,0,355890759,55329505594365058⟩,
    ⟨3,5500000,0,109071169,52584913069933794⟩,
    ⟨0,4200000,2,95918810,18039345293980000⟩,
    ⟨0,4400000,2,275250829,18944707667580000⟩,
    ⟨0,4600000,2,200757839,19850070041180000⟩,
    ⟨0,5400000,4,448657867,23471519535580000⟩,
    ⟨0,5400000,6,578987170,23471519535580000⟩,
    ⟨0,5600000,2,1034318875,24376881909180000⟩,
    ⟨0,5800000,2,20773214,25282244282780000⟩,
    ⟨0,5800000,3,840074767,25282244282780000⟩,
    ⟨0,5800000,6,554492365,25282244282780000⟩,
    ⟨0,6000000,4,1087900483,27192205671418260⟩,
    ⟨0,6000000,6,488200557,27192205671418260⟩,
    ⟨0,6000000,7,952438681,27192205671418260⟩]⟩
def a2_1 : Scheme := ⟨431197566,[
    ⟨0,6100000,0,118789976,26802680607260309⟩,
    ⟨1,5800000,0,1487090483,19065517674748615⟩,
    ⟨2,5700000,0,345696432,55318827788119572⟩,
    ⟨3,5500000,0,87473353,50369245087277534⟩,
    ⟨3,5600000,0,24587986,52683513831962554⟩,
    ⟨0,4600000,2,281740151,19850070041180000⟩,
    ⟨0,5200000,3,90932639,22566157161980000⟩,
    ⟨0,5200000,6,461001312,22566157161980000⟩,
    ⟨0,5400000,2,72659224,23471519535580000⟩,
    ⟨0,5600000,2,275931413,24376881909180000⟩,
    ⟨0,5800000,2,307902295,25282244972462247⟩,
    ⟨0,5800000,4,1472851369,25282244972462247⟩,
    ⟨0,5800000,7,773208276,25282244972462247⟩,
    ⟨0,6000000,2,273670888,26237121577159051⟩,
    ⟨0,6000000,3,1088673810,26237121577159051⟩,
    ⟨0,6000000,4,194632740,26237121577159051⟩,
    ⟨0,6000000,6,1167794288,26237121577159051⟩,
    ⟨0,6200000,2,160402496,29478250498017015⟩,
    ⟨0,6200000,6,572700102,29478250498017015⟩]⟩
def a2_2 : Scheme := ⟨431197566,[
    ⟨1,5700000,0,1669780991,18521244605546496⟩,
    ⟨2,5600000,0,222303675,51007452583075512⟩,
    ⟨2,5700000,0,135549290,53332750595800682⟩,
    ⟨3,5700000,0,98760678,53332750595800682⟩,
    ⟨0,4200000,4,220617005,17991784737405000⟩,
    ⟨0,4600000,2,492166490,19797735526605000⟩,
    ⟨0,4800000,2,265593047,20700710921205000⟩,
    ⟨0,5400000,2,139834089,23409637105005000⟩,
    ⟨0,5400000,3,338590653,23409637105005000⟩,
    ⟨0,5600000,3,178463574,24312612499605000⟩,
    ⟨0,5800000,3,369845625,25221782440723869⟩,
    ⟨0,6000000,4,1141965867,26233230977526875⟩,
    ⟨0,6000000,6,1819343589,26233230977526875⟩,
    ⟨0,6000000,7,935986854,26233230977526875⟩,
    ⟨0,6200000,2,1017208196,27370443070171747⟩,
    ⟨0,6200000,3,238066244,27370443070171747⟩,
    ⟨0,6200000,6,172836465,27370443070171747⟩]⟩
def a2_3 : Scheme := ⟨431197566,[
    ⟨1,5900000,0,1534048015,18995418652147449⟩,
    ⟨2,5600000,0,271256666,49648875110533306⟩,
    ⟨2,5700000,0,87616153,51750244043569152⟩,
    ⟨3,5700000,0,98760678,51750244043569152⟩,
    ⟨0,4200000,5,22649071,17164805367215000⟩,
    ⟨0,4400000,3,41208089,18026276151015000⟩,
    ⟨0,4600000,6,69190819,18887746934815000⟩,
    ⟨0,5200000,2,791193639,21472159286215000⟩,
    ⟨0,5200000,4,266665827,21472159286215000⟩,
    ⟨0,5400000,4,508038426,22333630070015000⟩,
    ⟨0,5400000,7,109453893,22333630070015000⟩,
    ⟨0,5600000,1,211125573,23195101134440949⟩,
    ⟨0,5600000,2,157274841,23195101134440949⟩,
    ⟨0,5600000,4,348199659,23195101134440949⟩,
    ⟨0,5800000,2,9469145,24077224918185978⟩,
    ⟨0,6000000,2,330817155,24997650833149247⟩,
    ⟨0,6000000,4,280145514,24997650833149247⟩,
    ⟨0,6000000,7,535410912,24997650833149247⟩,
    ⟨0,6200000,3,253627458,25959433130545215⟩,
    ⟨0,6200000,4,479678315,25959433130545215⟩,
    ⟨0,6200000,6,414923268,25959433130545215⟩,
    ⟨0,6400000,1,85329102,28141621010156696⟩,
    ⟨0,6400000,2,120116288,28141621010156696⟩,
    ⟨0,6400000,6,611077034,28141621010156696⟩,
    ⟨0,6400000,7,1020663254,28141621010156696⟩,
    ⟨0,6600000,2,197128565,33553470585287706⟩,
    ⟨0,6800000,2,53207241,38965329974674217⟩,
    ⟨1,4200000,1,11508990,13165132864210000⟩,
    ⟨1,4600000,1,67502054,14486601909649254⟩]⟩
def a2_4 : Scheme := ⟨431197566,[
    ⟨0,6300000,0,84773684,24920538325217626⟩,
    ⟨1,6000000,0,1219501561,18640657207767966⟩,
    ⟨2,5700000,0,219198106,50578976831327956⟩,
    ⟨2,5800000,0,82939701,52732106398213704⟩,
    ⟨3,5400000,0,95041976,45218839192717077⟩,
    ⟨3,5500000,0,72657350,46852593953004421⟩,
    ⟨0,5000000,2,293203161,19433568353430000⟩,
    ⟨0,5200000,2,84757007,20245838713030000⟩,
    ⟨0,5400000,4,557777148,21058109072630000⟩,
    ⟨0,5600000,4,5776807,21870379432230000⟩,
    ⟨0,5800000,1,277044593,22688820626134803⟩,
    ⟨0,5800000,7,240697933,22688820626134803⟩,
    ⟨0,6000000,1,91958375,23549993505395256⟩,
    ⟨0,6000000,6,303180807,23549993505395256⟩,
    ⟨0,6000000,7,508359238,23549993505395256⟩,
    ⟨0,6200000,1,56613924,24457500125321616⟩,
    ⟨0,6200000,6,312090222,24457500125321616⟩,
    ⟨0,6200000,7,538207321,24457500125321616⟩,
    ⟨0,6400000,2,949427854,25585119502846904⟩,
    ⟨0,6400000,4,805085020,25585119502846904⟩,
    ⟨0,6400000,6,384184034,25585119502846904⟩,
    ⟨0,6600000,2,679327497,30505337016861921⟩,
    ⟨0,6800000,2,131973991,35425556632661921⟩,
    ⟨1,5400000,1,130233167,16672125528781008⟩,
    ⟨1,5600000,1,8320255,17321351727181008⟩]⟩
def a2_5 : Scheme := ⟨431197566,[
    ⟨0,6200000,0,257006453,22740814869981816⟩,
    ⟨1,6100000,0,757359939,18307514830388823⟩,
    ⟨2,5600000,0,32120830,47430495563048698⟩,
    ⟨2,5700000,0,269151599,49224282396067608⟩,
    ⟨3,5300000,0,44703585,42833516773058901⟩,
    ⟨3,5400000,0,68812773,44252284808395890⟩,
    ⟨3,5500000,0,59692904,45779193133896068⟩,
    ⟨0,5200000,2,319084613,18797232726578480⟩,
    ⟨0,5200000,7,226820343,18797232726578480⟩,
    ⟨0,5800000,4,339298199,21079343993919666⟩,
    ⟨0,5800000,5,2401281890,21079343993919666⟩,
    ⟨0,5800000,6,813781228,21079343993919666⟩,
    ⟨0,6000000,4,240198323,21897724745258095⟩,
    ⟨0,6000000,5,357181423,21897724745258095⟩,
    ⟨0,6200000,2,48785454,22740814869981816⟩,
    ⟨0,6200000,3,182199061,22740814869981816⟩,
    ⟨0,6200000,4,114898472,22740814869981816⟩,
    ⟨0,6400000,1,54574158,23634512030492230⟩,
    ⟨0,6400000,5,439538001,23634512030492230⟩,
    ⟨0,6400000,6,173423571,23634512030492230⟩,
    ⟨0,6400000,7,97285645,23634512030492230⟩,
    ⟨0,6600000,4,146989004,27353651583263997⟩,
    ⟨1,4600000,1,41407636,13546469958535000⟩,
    ⟨1,5400000,1,352365575,16017890754631278⟩,
    ⟨1,6200000,1,109882313,20781505694642816⟩]⟩
def a2_6 : Scheme := ⟨431197566,[
    ⟨0,6100000,0,242773865,20687844010550733⟩,
    ⟨1,6100000,0,706182685,17477412692245000⟩,
    ⟨2,5600000,0,147550073,46588202197567683⟩,
    ⟨2,5700000,0,166415338,48279560637181509⟩,
    ⟨3,5300000,0,31066198,42212717999237565⟩,
    ⟨3,5400000,0,68812773,43568745589310697⟩,
    ⟨3,5500000,0,59692904,45021926626528794⟩,
    ⟨0,4400000,2,18868205,14594836349205000⟩,
    ⟨0,4400000,7,11131473,14594836349205000⟩,
    ⟨0,4800000,1,51051735,15989802786405000⟩,
    ⟨0,5000000,1,12488540,16687286005005000⟩,
    ⟨0,5400000,3,176574392,18082252674782294⟩,
    ⟨0,5600000,3,35017567,18789300538616103⟩,
    ⟨0,5800000,2,150475639,19528668862075737⟩,
    ⟨0,6000000,2,26987199,20295580359143913⟩,
    ⟨0,6000000,3,190802880,20295580359143913⟩,
    ⟨0,6000000,6,389181627,20295580359143913⟩,
    ⟨0,6200000,3,312218058,21099028886720721⟩,
    ⟨0,6200000,4,1334613073,21099028886720721⟩,
    ⟨0,6200000,6,648242849,21099028886720721⟩,
    ⟨0,6200000,7,222566884,21099028886720721⟩,
    ⟨0,6400000,5,1060151770,22006320168394767⟩,
    ⟨0,6600000,5,264048679,24969091380642410⟩,
    ⟨0,6600000,6,303606466,24969091380642410⟩,
    ⟨0,6600000,7,94352436,24969091380642410⟩,
    ⟨1,4800000,1,146856843,13616641834145000⟩,
    ⟨1,5000000,1,242409725,14210606581545000⟩,
    ⟨1,5400000,1,18403470,15398536076345000⟩]⟩
def a2_7 : Scheme := ⟨431197566,[
    ⟨0,6200000,0,208004302,18947990458829671⟩,
    ⟨1,6100000,0,645679359,16572302872617456⟩,
    ⟨2,5600000,0,170360432,45633488975333977⟩,
    ⟨2,5700000,0,126431288,47216223451657104⟩,
    ⟨3,5400000,0,124787704,42788304153780390⟩,
    ⟨3,5500000,0,57027432,44161496396727164⟩,
    ⟨0,5400000,7,2577053,16415258879075000⟩,
    ⟨0,5800000,2,19172162,17681624077075000⟩,
    ⟨0,5800000,4,456593133,17681624077075000⟩,
    ⟨0,6000000,1,145483423,18314806676075000⟩,
    ⟨0,6000000,2,247280182,18314806676075000⟩,
    ⟨0,6000000,3,114148284,18314806676075000⟩,
    ⟨0,6000000,4,302922821,18314806676075000⟩,
    ⟨0,6000000,5,190247139,18314806676075000⟩,
    ⟨0,6000000,6,534166849,18314806676075000⟩,
    ⟨0,6200000,1,157321323,18947990458829671⟩,
    ⟨0,6200000,2,247797840,18947990458829671⟩,
    ⟨0,6200000,3,228103763,18947990458829671⟩,
    ⟨0,6200000,4,304396854,18947990458829671⟩,
    ⟨0,6200000,6,611183579,18947990458829671⟩,
    ⟨0,6200000,7,275559263,18947990458829671⟩,
    ⟨0,6400000,1,162206753,19855004808030861⟩,
    ⟨0,6400000,6,256330551,19855004808030861⟩,
    ⟨0,6600000,3,114148284,22084214510247450⟩,
    ⟨0,6800000,2,152197712,25646187633882678⟩,
    ⟨1,5000000,1,42670148,13474675854420000⟩,
    ⟨1,5200000,1,178906516,14037880696820000⟩,
    ⟨1,5600000,1,189966498,15164290381620000⟩]⟩
def a2_8 : Scheme := ⟨431197566,[
    ⟨0,6600000,0,192930308,18130768696025902⟩,
    ⟨1,6200000,0,495010957,15685124543341534⟩,
    ⟨2,5700000,0,270873145,45876454679485118⟩,
    ⟨3,5500000,0,207464610,43057824219552110⟩,
    ⟨0,5600000,2,112928363,15259880572080000⟩,
    ⟨0,5800000,2,348166809,15826635653680000⟩,
    ⟨0,6000000,1,50852671,16393390735280000⟩,
    ⟨0,6000000,2,307631809,16393390735280000⟩,
    ⟨0,6200000,1,210168048,16960146098448256⟩,
    ⟨0,6600000,4,338276800,18130768696025902⟩,
    ⟨0,6600000,5,510916220,18130768696025902⟩,
    ⟨0,6600000,6,756114535,18130768696025902⟩,
    ⟨0,6600000,7,190570411,18130768696025902⟩,
    ⟨0,6800000,2,123748899,21038290792145693⟩,
    ⟨0,6800000,3,307624903,21038290792145693⟩,
    ⟨0,7000000,2,266459530,23960277653545693⟩,
    ⟨0,7000000,3,232984743,23960277653545693⟩,
    ⟨0,7200000,2,185036888,26882264514945693⟩,
    ⟨1,5800000,1,38830792,14515822727340000⟩,
    ⟨1,6000000,1,116492730,15035637582891017⟩,
    ⟨1,6200000,1,38830792,15685124543341534⟩]⟩
def a2_9 : Scheme := ⟨431197566,[
    ⟨0,7500000,0,131221653,16949971127595887⟩,
    ⟨1,6300000,0,411135019,13620059092134081⟩,
    ⟨2,5500000,0,300832305,41399697737734395⟩,
    ⟨3,5800000,0,174022731,45273555408010720⟩,
    ⟨0,7000000,2,531021666,15580845311575000⟩,
    ⟨0,7200000,2,675510103,16040118570575000⟩,
    ⟨0,7400000,3,124032296,16499392197007200⟩,
    ⟨0,7400000,5,296589449,16499392197007200⟩]⟩
def a2_10 : Scheme := ⟨431197566,[
    ⟨2,8600000,0,87883033,841928299485000⟩,
    ⟨3,8600000,0,44380932,841928299485000⟩]⟩
def fees2 (b : Bin) : Scheme :=
  if b.lo = 0 then a2_0 else
  if b.lo = 2500 then a2_1 else
  if b.lo = 3700 then a2_2 else
  if b.lo = 4500 then a2_3 else
  if b.lo = 5000 then a2_4 else
  if b.lo = 5400 then a2_5 else
  if b.lo = 5700 then a2_6 else
  if b.lo = 6000 then a2_7 else
  if b.lo = 6300 then a2_8 else
  if b.lo = 6600 then a2_9 else
  if b.lo = 6900 then a2_10 else
  ⟨0,[]⟩
def a3_0 : Scheme := ⟨451049527,[
    ⟨0,5400000,0,2278989854,23479677873830000⟩,
    ⟨1,5200000,0,2028612188,16890350423165000⟩,
    ⟨2,5100000,0,256279760,46192290215293145⟩,
    ⟨2,5200000,0,114195875,48343855083753185⟩,
    ⟨3,5000000,0,206911302,44282409224482884⟩,
    ⟨0,4200000,1,109454673,18045615492230000⟩,
    ⟨0,4200000,2,211134169,18045615492230000⟩,
    ⟨0,4400000,2,177848646,18951292555830000⟩,
    ⟨0,4800000,2,205870284,20762646683030000⟩,
    ⟨0,5000000,1,20524005,21668323746630000⟩,
    ⟨0,5200000,2,336034297,22574000810230000⟩,
    ⟨0,5200000,5,162443946,22574000810230000⟩,
    ⟨0,5400000,1,426455585,23479677873830000⟩,
    ⟨0,5400000,2,715949691,23479677873830000⟩]⟩
def a3_1 : Scheme := ⟨426634109,[
    ⟨0,5500000,0,2066042716,23934691347407139⟩,
    ⟨1,5300000,0,2081104487,17405489825104212⟩,
    ⟨2,5200000,0,67930995,46682572508348256⟩,
    ⟨2,5300000,0,289844085,48830666267950008⟩,
    ⟨3,5000000,0,71194258,43043938844855724⟩,
    ⟨3,5100000,0,132485683,44768745545300322⟩,
    ⟨0,5000000,1,20478849,21668323746630000⟩,
    ⟨0,5400000,1,225143053,23479677873830000⟩,
    ⟨0,5400000,2,727709833,23479677873830000⟩,
    ⟨0,5600000,2,1127746065,24723702778309948⟩,
    ⟨0,5600000,3,263965077,24723702778309948⟩,
    ⟨0,5600000,4,133212277,24723702778309948⟩,
    ⟨1,5200000,4,304595654,16890350423165000⟩]⟩
def a3_2 : Scheme := ⟨422186154,[
    ⟨0,5600000,0,1377782167,24435403629036027⟩,
    ⟨1,5300000,0,2172066623,17337893641782912⟩,
    ⟨2,5300000,0,356231210,47605066935499926⟩,
    ⟨3,5000000,0,52491063,42236953614967485⟩,
    ⟨3,5100000,0,126192428,43853098073470602⟩,
    ⟨3,5200000,0,23980156,45630193585431093⟩,
    ⟨0,5200000,1,97981075,22574000810230000⟩,
    ⟨0,5600000,2,1653737517,24435403629036027⟩,
    ⟨0,5600000,3,312624790,24435403629036027⟩,
    ⟨0,5600000,6,1943038564,24435403629036027⟩]⟩
def a3_3 : Scheme := ⟨410801863,[
    ⟨0,5700000,0,1169310500,24675760284314295⟩,
    ⟨1,5400000,0,1997647404,17786272363142631⟩,
    ⟨2,5300000,0,115743119,46627185751269096⟩,
    ⟨2,5400000,0,235143920,48677780657312265⟩,
    ⟨3,5100000,0,89592409,43108075362211251⟩,
    ⟨3,5200000,0,109778618,44783325190122039⟩,
    ⟨0,5400000,7,293057388,23153367644482095⟩,
    ⟨0,5600000,1,90847846,24148404631893586⟩,
    ⟨0,5600000,2,946710433,24148404631893586⟩,
    ⟨0,5600000,4,207721635,24148404631893586⟩,
    ⟨0,5600000,5,504706906,24148404631893586⟩,
    ⟨0,5600000,6,2523234173,24148404631893586⟩,
    ⟨0,5800000,4,134801550,29652651298217521⟩]⟩
def a3_4 : Scheme := ⟨405870220,[
    ⟨0,5700000,0,939988847,23854209816560034⟩,
    ⟨1,5400000,0,2044827100,17498951886396024⟩,
    ⟨2,5400000,0,343416456,47854518202543688⟩,
    ⟨2,5500000,0,4792029,50018407233512425⟩,
    ⟨3,5100000,0,18074652,42556277062012266⟩,
    ⟨3,5200000,0,179633163,44157944595499004⟩,
    ⟨0,5000000,2,178181869,20690016806745000⟩,
    ⟨0,5600000,1,169079456,23367499528202943⟩,
    ⟨0,5600000,2,527888308,23367499528202943⟩,
    ⟨0,5600000,6,3403115798,23367499528202943⟩,
    ⟨0,5600000,7,634776199,23367499528202943⟩,
    ⟨0,5800000,4,286046399,26052089017732211⟩]⟩
def a3_5 : Scheme := ⟨403853423,[
    ⟨0,5800000,0,876091176,23359689524527762⟩,
    ⟨1,5400000,0,1278692330,16992241476050971⟩,
    ⟨1,5500000,0,472341052,18195333470672307⟩,
    ⟨2,5400000,0,155135435,46850047564834797⟩,
    ⟨2,5500000,0,152053657,48862555533369400⟩,
    ⟨3,5200000,0,245286064,43366549223150657⟩,
    ⟨0,5400000,3,59555510,21528108529827399⟩,
    ⟨0,5600000,6,1722339994,22416973124653564⟩,
    ⟨0,5800000,2,1427950597,23359689524527762⟩,
    ⟨0,5800000,3,920413223,23359689524527762⟩,
    ⟨0,5800000,6,943822328,23359689524527762⟩,
    ⟨1,5400000,3,107094169,16992241476050971⟩]⟩
def a3_6 : Scheme := ⟨393566929,[
    ⟨0,5800000,0,857267293,22484454104709891⟩,
    ⟨1,5500000,0,1783786447,16940516629499947⟩,
    ⟨2,5500000,0,266092564,48156204358852188⟩,
    ⟨2,5600000,0,35802831,50290595614154870⟩,
    ⟨3,5300000,0,241163166,44489020291629343⟩,
    ⟨0,5400000,3,440532189,20711432436921492⟩,
    ⟨0,5600000,1,72447067,21575517648412163⟩,
    ⟨0,5600000,4,302859746,21575517648412163⟩,
    ⟨0,5800000,2,1145751612,22484454104709891⟩,
    ⟨0,5800000,3,607038552,22484454104709891⟩,
    ⟨0,5800000,4,466625381,22484454104709891⟩,
    ⟨0,5800000,6,1975464715,22484454104709891⟩]⟩
def a3_7 : Scheme := ⟨386924022,[
    ⟨0,5800000,0,736697666,21380926286073263⟩,
    ⟨1,5500000,0,1900778318,16403688346108444⟩,
    ⟨2,5500000,0,93429104,47378371451084289⟩,
    ⟨2,5600000,0,204683800,49388665573783641⟩,
    ⟨3,5300000,0,235209678,43887715141519869⟩,
    ⟨3,5400000,0,5959265,45556358613534055⟩,
    ⟨0,5800000,2,94208251,21380926286073263⟩,
    ⟨0,5800000,4,1221102377,21380926286073263⟩,
    ⟨0,5800000,5,2593459367,21380926286073263⟩,
    ⟨0,5800000,6,1066414966,21380926286073263⟩]⟩
def a3_8 : Scheme := ⟨379447852,[
    ⟨0,5800000,0,111643417,19981943702816627⟩,
    ⟨1,5500000,0,2058229847,15761421088763735⟩,
    ⟨2,5600000,0,301885631,48365280391171136⟩,
    ⟨3,5400000,0,228631430,44765853751837991⟩,
    ⟨0,5400000,5,1068734922,18351332633207121⟩,
    ⟨0,5400000,6,412669134,18351332633207121⟩,
    ⟨0,5600000,4,623307595,19142384773536666⟩,
    ⟨0,5600000,5,560681708,19142384773536666⟩,
    ⟨0,5800000,1,74850727,19981943702816627⟩,
    ⟨0,5800000,2,234765082,19981943702816627⟩,
    ⟨0,5800000,6,1245316399,19981943702816627⟩,
    ⟨0,5800000,7,1578376292,19981943702816627⟩]⟩
def a3_9 : Scheme := ⟨367490515,[
    ⟨0,5900000,0,405463755,18822142549334570⟩,
    ⟨1,5600000,0,1903227322,15683106112088955⟩,
    ⟨2,5700000,0,292093807,49167527085085887⟩,
    ⟨3,5400000,0,166282934,43894280827781872⟩,
    ⟨3,5500000,0,65433978,45507112748471825⟩,
    ⟨0,5400000,2,63538726,16550905176622848⟩,
    ⟨0,5600000,2,41036108,17293401077077884⟩,
    ⟨0,5600000,4,445238642,17293401077077884⟩,
    ⟨0,5800000,1,44604508,18138737816042858⟩,
    ⟨0,5800000,2,172564525,18138737816042858⟩,
    ⟨0,5800000,4,607129423,18138737816042858⟩,
    ⟨0,5800000,6,1263860103,18138737816042858⟩,
    ⟨0,5800000,7,1301633041,18138737816042858⟩,
    ⟨0,6000000,1,276321874,20691550102682448⟩,
    ⟨0,6000000,6,131117017,20691550102682448⟩,
    ⟨1,5600000,3,383587805,15683106112088955⟩]⟩
def a3_10 : Scheme := ⟨367490515,[
    ⟨0,5900000,0,181129734,16114256724502275⟩,
    ⟨1,5600000,0,1694588222,14547591394752318⟩,
    ⟨2,5600000,0,211947844,46033449544807890⟩,
    ⟨2,5700000,0,105563489,47781986480503023⟩,
    ⟨3,5400000,0,152465021,42919242711104727⟩,
    ⟨3,5500000,0,52323053,44418490345558703⟩,
    ⟨0,5000000,2,97421775,13379834288205000⟩,
    ⟨0,5400000,1,46451473,14498315733405000⟩,
    ⟨0,5400000,4,45970150,14498315733405000⟩,
    ⟨0,5600000,1,128613689,15057556456005000⟩,
    ⟨0,5600000,2,333129217,15057556456005000⟩,
    ⟨0,5600000,3,204830878,15057556456005000⟩,
    ⟨0,5800000,1,103635279,15616797178605000⟩,
    ⟨0,5800000,2,333976516,15616797178605000⟩,
    ⟨0,5800000,4,509383443,15616797178605000⟩,
    ⟨0,5800000,6,1493168831,15616797178605000⟩,
    ⟨0,6000000,3,167138272,17330517097156890⟩,
    ⟨0,6000000,4,659588267,17330517097156890⟩,
    ⟨1,5200000,2,205861045,12282239949084381⟩,
    ⟨1,5400000,2,129894517,13160342439551898⟩,
    ⟨1,5400000,3,38302916,13160342439551898⟩,
    ⟨1,5600000,3,53269909,14547591394752318⟩]⟩
def a3_11 : Scheme := ⟨367490515,[
    ⟨1,5400000,0,404045672,11084599097357853⟩,
    ⟨1,5500000,0,1823477061,11793697712882613⟩,
    ⟨2,5500000,0,363009765,43145502894744339⟩,
    ⟨2,5600000,0,40732127,44613650157527843⟩,
    ⟨3,5600000,0,104524233,44613650157527843⟩,
    ⟨0,5600000,2,182002765,12648234026145000⟩,
    ⟨0,5800000,2,554910917,13117992021545000⟩,
    ⟨0,5800000,3,528030183,13117992021545000⟩,
    ⟨0,6000000,1,98983432,13587750016945000⟩,
    ⟨0,6000000,2,165141925,13587750016945000⟩,
    ⟨0,6000000,3,538637751,13587750016945000⟩,
    ⟨0,6000000,4,688657520,13587750016945000⟩,
    ⟨0,6200000,1,149707073,14580693013091463⟩,
    ⟨0,6400000,1,212547214,18052290720491463⟩]⟩
def a3_12 : Scheme := ⟨367490515,[
    ⟨2,8600000,0,87855682,838523184525000⟩,
    ⟨3,8600000,0,44367120,838523184525000⟩]⟩
def fees3 (b : Bin) : Scheme :=
  if b.lo = 0 then a3_0 else
  if b.lo = 2500 then a3_1 else
  if b.lo = 3700 then a3_2 else
  if b.lo = 4500 then a3_3 else
  if b.lo = 5000 then a3_4 else
  if b.lo = 5400 then a3_5 else
  if b.lo = 5700 then a3_6 else
  if b.lo = 6000 then a3_7 else
  if b.lo = 6300 then a3_8 else
  if b.lo = 6600 then a3_9 else
  if b.lo = 6900 then a3_10 else
  if b.lo = 7200 then a3_11 else
  if b.lo = 7500 then a3_12 else
  ⟨0,[]⟩
def a4_0 : Scheme := ⟨331010659,[
    ⟨0,7000000,0,173814174,17679265561265000⟩,
    ⟨2,5500000,0,927009886,24730066475170000⟩,
    ⟨2,5600000,0,164685487,25197995831370000⟩,
    ⟨3,5900000,0,143930938,26601783899970000⟩,
    ⟨0,4200000,1,1452701852,10383474320065000⟩,
    ⟨0,4400000,1,317209328,10904602265865000⟩,
    ⟨0,4800000,1,916412574,11946858157465000⟩,
    ⟨0,5400000,1,1084736233,13510241994865000⟩,
    ⟨0,5800000,1,509457235,14552497886465000⟩,
    ⟨0,6200000,7,497865043,15594753778065000⟩,
    ⟨0,6600000,4,375396534,16637009669665000⟩,
    ⟨0,6600000,5,355617890,16637009669665000⟩,
    ⟨0,6600000,7,497865043,16637009669665000⟩,
    ⟨0,6800000,5,356900463,17158137615465000⟩,
    ⟨0,6800000,7,497863232,17158137615465000⟩,
    ⟨0,7000000,5,439385068,17679265561265000⟩,
    ⟨0,7200000,5,454122154,18200393507065000⟩,
    ⟨0,7200000,6,1280224396,18200393507065000⟩,
    ⟨0,7800000,5,1291287476,21618792351394728⟩,
    ⟨1,6600000,1,1627554428,12346161669570000⟩,
    ⟨1,6600000,2,3559469,12346161669570000⟩,
    ⟨1,6800000,2,11069701,12732885605970000⟩,
    ⟨1,7000000,1,27459426,13119609542370000⟩,
    ⟨1,7000000,2,16988677,13119609542370000⟩]⟩
def fees4 (_ : Bin) : Scheme := a4_0

def fees (k : ℕ) :=
  match k with
  | 0 => fees0
  | 1 => fees1
  | 2 => fees2
  | 3 => fees3
  | _ => fees4
def ready (k : ℕ) := (lane k).all fun b => (fees k b).valid b.hi (price k b)
theorem verified (k : ℕ) (hk : k ≤ 4) (i : Bin) (hi : i ∈ lane k) :
    (fees k i).valid i.hi (price k i) = true := by
  have h : ready k = true := by interval_cases k <;> decide +kernel
  exact List.all_eq_true.mp h i hi
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual

/-- Each motion grid bounds *all* moments in the corresponding direction. -/
theorem Lot.of_grid {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot} {T₀ TE : ℚ}
    {n : ℕ} {w ℓ : ℕ → ℚ}
    (grid : Grid I (fun i => coord a.slot (r i)) (fun i => (r i).t) T₀ TE n w ℓ)
    (times : Mass I (fun i => coord a.slot (r i)) (fun i => (r i).t) T₀ TE)
    (cap : ∀ j ≤ n, w j * max 0 (value a.stop-ℓ j) ≤ budget a.denom) :
    a.Full I r := by
  refine ⟨fun i hi => mul_nonneg (times.nonneg i hi) (le_max_left ..),?_⟩
  exact grid.moment times (by unfold budget;positivity) cap

structure Quote where
  time : ℕ
  q : ℕ
  rate : ℕ → ℕ
  one : ℕ → ℕ
  size : ℕ
namespace Quote
structure Applies (x : Quote) (r : Entry) : Prop where
  nonneg : 0 ≤ r.N
  late : r.t ≤ value x.time
  child : value x.q * r.N ≤ r.Q
  slope : ∀ j, value (x.rate j) * r.N ≤ coord j r
  base : ∀ j, value (x.one j) ≤ coord j r
  count : value x.size * r.N ≤ 1
def steps (x : Quote) (a : Lot) : ℕ :=
  min a.steps ((x.one a.slot*((a.steps+1)*(a.stop-x.time))-1)/a.denom)
def earned (x : Quote) (a : Lot) : ℕ :=
  if a.steps = 0 then (a.weight*(a.stop-x.time)/100000000)*x.rate a.slot
  else x.size*a.weight*x.steps a/a.steps
def score (x : Quote) (s : Scheme) : ℕ :=
  s.main*x.q + (s.lots.map x.earned).sum
variable {x : Quote} {r : Entry} {a : Lot}
theorem time_pay (u : x.Applies r) : value (a.stop-x.time) ≤ max 0 (value a.stop-r.t) := by
  rcases le_total x.time a.stop with h|h
  · rw [value,rat_sub h]
    exact (sub_le_sub_left u.late _).trans (le_max_right ..)
  rw [Nat.sub_eq_zero_of_le h]
  simpa [value,rat] using (le_max_left (0:ℚ) (value a.stop-r.t))

theorem earns (u : x.Applies r) (hd : 0 < a.denom) : x.steps a ≤ a.units r := by
  by_cases hn : x.steps a = 0
  · rw [hn];exact Nat.zero_le _
  have ht : x.steps a*a.denom < x.one a.slot*((a.steps+1)*(a.stop-x.time)) := by
    have hm := Nat.mul_le_mul_right a.denom (min_le_right a.steps
      ((x.one a.slot*((a.steps+1)*(a.stop-x.time))-1)/a.denom))
    have hl := hm.trans (Nat.div_mul_le_self _ _)
    change x.steps a*a.denom ≤ _ at hl
    have hp : 0 < x.steps a*a.denom := Nat.mul_pos (Nat.pos_of_ne_zero hn) hd
    omega
  apply Lot.earns (n:=x.steps a) hd (min_le_left ..)
  have hh : value (x.one a.slot)*value (a.stop-x.time) ≤ a.pay r :=
    mul_le_mul (u.base _) (time_pay u) (Dual.val_nn _) ((Dual.val_nn _).trans (u.base _))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (a.steps:ℚ)+1))
  have hq := (Nat.cast_lt (α:=ℚ)).mpr ht
  unfold budget value rat
  push_cast [Nat.cast_sub] at hq ⊢
  linarith only [hq]

theorem ordinary (u : x.Applies r) :
    budget (a.weight*(a.stop-x.time)/100000000*x.rate a.slot)*r.N ≤
      value a.weight*a.pay r := by
  have hw := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (a.weight*(a.stop-x.time)) 100000000)
  have hb : budget (a.weight*(a.stop-x.time)/100000000*x.rate a.slot) ≤
      value a.weight*(value (x.rate a.slot)*value (a.stop-x.time)) := by
    have ha := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℚ) (x.rate a.slot))
    unfold value rat budget
    push_cast at ha ⊢
    linarith only [ha]
  have hx : 0 ≤ coord a.slot r := (Dual.val_nn _).trans (u.base _)
  apply le_trans (mul_le_mul_of_nonneg_right hb u.nonneg)
  rw [mul_assoc,mul_right_comm _ (value (a.stop-x.time))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (u.slope _) (time_pay u) (Dual.val_nn _) hx) (Dual.val_nn _)
end Quote
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Iris71.Certificate.Corridor.Auction
open Finset Iris71.Dual
namespace Quote
variable {x : Quote} {r : Entry} {a : Lot} {s : Scheme}

theorem lower (u : x.Applies r) (hd : 0 < a.denom) :
    budget (x.earned a)*r.N ≤ a.collect r := by
  unfold earned Lot.collect
  by_cases h : a.steps = 0
  · simp only [h,ite_true]
    exact ordinary u
  simp only [h,ite_false]
  apply (le_div_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hw := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self (x.size*a.weight*x.steps a) a.steps)
  have hl : budget (x.size*a.weight*x.steps a/a.steps)*r.N*a.steps ≤
      (value x.size*r.N)*(value a.weight*x.steps a) := by
    have hy := mul_le_mul_of_nonneg_right hw u.nonneg
    unfold value rat budget
    push_cast at hy ⊢
    linarith only [hy]
  apply hl.trans
  apply le_trans (mul_le_mul_of_nonneg_right u.count (mul_nonneg (Dual.val_nn _) (Nat.cast_nonneg _)))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (earns u hd)) (Dual.val_nn _)

theorem all (u : x.Applies r) {l : List Lot} (hd : ∀ a ∈ l, 0 < a.denom) :
    budget (l.map x.earned).sum*r.N ≤ (l.map (fun a => a.collect r)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    rw [show budget (x.earned a+(l.map x.earned).sum) =
      budget (x.earned a)+budget (l.map x.earned).sum by unfold budget;push_cast;ring,add_mul]
    exact add_le_add (lower u (hd a (by simp))) (ih (fun i hi => hd i (List.mem_cons_of_mem _ hi)))

theorem charge (u : x.Applies r) {upper limit : ℕ} (hs : s.valid upper limit = true)
    (hc : 10000000000000000 ≤ x.score s) : r.N ≤ s.charge r := by
  simp only [Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  have hb : 1 ≤ budget (x.score s) := by
    unfold budget
    exact (one_le_div (by norm_num : (0:ℚ) < 10000000000000000)).mpr (by exact_mod_cast hc)
  have hp : budget (x.score s) = value s.main*value x.q + budget (s.lots.map x.earned).sum := by
    unfold score budget value rat;push_cast;ring
  rw [hp] at hb
  apply le_trans (le_mul_of_one_le_left u.nonneg hb)
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left u.child (Dual.val_nn _)) (all u hs.2)
end Quote
theorem complete {ι : Type*} {I : Finset ι} {r : ι → Entry}
    {i j : Bin} {k M E card : ℕ} (hk : k ≤ 4) (hi : i ∈ Settlement.lane k)
    (hf : (Settlement.mkFrame M E i j).safe (Settlement.price k i))
    (hq : (∑ a ∈ I, (r a).Q) ≤ rat 200 i.hi)
    (hgrid : ∀ a ∈ (fees k i).lots, a.Full I r)
    (hrow : ∀ a ∈ I, ∃ x : Quote, x.Applies (r a) ∧ 10000000000000000 ≤ x.score (fees k i))
    (he : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ I, (r a).N)+(Settlement.mkFrame M E i j).bill) :
    card < 264940000000000000 := by
  have hv := verified k hk i hi
  refine Scheme.below hv ⟨hgrid,?_⟩ hq hf he
  intro a ha
  obtain ⟨_,u,c⟩ := hrow a ha
  exact Quote.charge u hv c
end Iris71.Certificate.Corridor.Auction
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {M C G : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {L : Layers (value M)}
variable {k f : ℕ} {i j : Bin}

/-- A family of child components at the divisor cutoff. The upper time
    limit still belongs to the original motion window. -/
structure Children (N : Net Ω (Fin 5)) (C : ℕ) (i j : Bin) where
  nodes : Finset (Ideal R)
  dim : Ideal R → ℕ
  hours : Ideal R → ℚ
  separate : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≤ b → a = b
  valid : ∀ a ∈ nodes, Child a (dim a)
  later : ∀ a ∈ nodes, Later N C a (dim a) (value 215000) (value j.gap) (value 170000) (hours a)
  nonneg : ∀ a ∈ nodes, 0 ≤ hours a
  stop : ∀ a ∈ nodes, hours a ≤ value (i.stop-215000)

def Children.due (c : Children N C i j) (p : Projection) (E : ℚ) :=
  ∑ a ∈ c.nodes, p.payment E (value 170000) (c.hours a) a (c.dim a)

theorem Children.both (c : Children N C i j)
    (s : Selection N G C E L f (Settlement.lane k) i j) :
    max (c.due firstProjection E) (c.due secondProjection E) < rat 200 i.hi := by
  apply max_lt
  · exact s.located.payment (Or.inl rfl) s.survey.left s.survey.weights s.survey.scale
      c.separate c.valid c.later c.nonneg c.stop
  exact s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop

def GridBound {ι : Type} (I : Finset ι) (r : ι → Entry) (a : Lot) :=
  ∃ (n : ℕ) (w ℓ : ℕ → ℚ) (lo hi : ℚ),
    Grid I (fun b => coord a.slot (r b)) (fun b => (r b).t) lo hi n w ℓ ∧
    Mass I (fun b => coord a.slot (r b)) (fun b => (r b).t) lo hi ∧
    ∀ b ≤ n, w b * max 0 (value a.stop-ℓ b) ≤ budget a.denom

/-- The remaining geometric and numerical input for the selected pair of windows. -/
structure Ledger (N : Net Ω (Fin 5)) (C M slope k : ℕ) (E : ℚ) (i j : Bin) (card : ℕ) where
  children : Children N C i j
  roots : Finset (Ideal R)
  row : Ideal R → Entry
  credit : (∑ a ∈ roots, (row a).Q) ≤ children.due firstProjection E
  grid : ∀ a ∈ (fees k i).lots, GridBound roots row a
  quotes : ∀ a ∈ roots, ∃ x : Quote, x.Applies (row a) ∧ 10000000000000000 ≤ x.score (fees k i)
  loss : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+(Settlement.mkFrame M slope i j).bill

theorem Ledger.bound {slope card : ℕ} (a : Ledger N C M slope k E i j card) (hk : k ≤ 4)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (hf : (Settlement.mkFrame M slope i j).safe (Settlement.price k i)) :
    card < 264940000000000000 := by
  have hq := (max_lt_iff.mp (a.children.both s)).1
  refine complete hk s.located.row hf (a.credit.trans hq.le) ?_ a.quotes a.loss
  intro b hb
  obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := a.grid b hb
  exact Lot.of_grid hg hm hc
end Iris71.Certificate.Corridor.Auction
end
end
end UnitQuinticBase

section UnitQuinticRows
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate
open Finset
variable {ι : Type} {I : Finset ι} {weight t N : ι → ℚ}
variable {S T₀ TE n : ℕ}
def MoveRows.tight (J : MoveRows) (n S M T₀ TE d : ℕ) (C : DualRate)
    (R P «X» : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    moveCheck n S M d (J.z (i+1)) (J.a i) (J.T i) (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»
theorem MoveRows.readyTight {J : MoveRows} {M : ℕ} {L : Layers (rat S M)}
    {F : Motion} {C : DualRate} {R P «X» : ℕ → ℕ}
    {cut x y z b Q : ℚ} {mode : ℕ}
    (H : F.Timed cut mode L I weight t N x y z b Q) (hX : PayTable L n S «X»)
    (hR : Roots n S F.dim R P) (hC : C.Valid F S cut)
    (h : J.tight n S M T₀ TE F.dim C R P «X» = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  have hr := DualRate.check.sound hR.scale hC hj.1
  intro K hK hp hm
  have hv : Moving L F.dim (mean K weight t) (rat S (J.a j)) (rat S (J.T j)) := by
    intro i hi hiR
    obtain ⟨_,U,_,_,h⟩ := H.layer K hK hp i hi hiR
    have p := h.1
    have hcost := h.moving hr (fun k hk => H.nonneg k (hK hk)) hm (fun k hk => H.price k (hK hk))
    refine ⟨U.r₁,U.r₂/U.r₁,p.pos,p.unit,div_nonneg p.nonneg p.pos.le,p.rank,?_⟩
    apply hcost.trans_eq
    have ht := p.pos
    field_simp
  exact (moveCheck.sound hR hX F.good hr.scale hv hj.2).le
end Iris71.Certificate
end

section
set_option maxHeartbeats 1900000
set_option autoImplicit false
namespace Iris71.Certificate
open Finset
-- [ag1 esp_quinticrows_nat: outerRate]
private theorem or_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem or_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem or_sub (a b : ℕ) : Nat.sub a b = a - b := rfl

def outerRate (C : DualRate) (S T₀ s W z T k : ℕ) : Bool :=
  let v := Nat.sub z T₀
  let t2 := Nat.mul T T
  Nat.ble T₀ z && Nat.ble (Nat.add v 1) s && Nat.ble 1 T &&
  Nat.ble (Nat.add t2 (Nat.mul k v)) (Nat.mul k s) &&
  Nat.ble (Nat.mul C.second (Nat.mul (Nat.mul S S) S)) (Nat.mul (Nat.mul t2 W) C.d)
variable {n S T₀ s W z T k : ℕ} {C : DualRate} {F : Motion}
theorem outerRate.sound (hS : 0 < S) {cut : ℚ} (HC : C.Valid F S cut)
    (h : outerRate C S T₀ s W z T k = true) :
    T₀ ≤ z ∧ CoarseFit (rat S s) (rat S (z-T₀)) (rat S T) (rat S k) ∧
    F.E*F.V ≤ rat S T ^ 2 * rat S W := by
  unfold outerRate at h; dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, or_add, or_mul, or_sub] at h
  obtain ⟨⟨⟨⟨hz, hv0⟩, hT0⟩, hb0⟩, hs0⟩ := h
  have hv : z - T₀ < s := by omega
  have hT : 0 < T := by omega
  have hb : T ^ 2 + k * (z - T₀) ≤ k * s := by simpa only [sq] using hb0
  have hs : C.second * S ^ 3 ≤ T ^ 2 * W * C.d := by
    have h1 : S * S * S = S ^ 3 := by ring
    have h2 : T * T * W * C.d = T ^ 2 * W * C.d := by ring
    rw [h1, h2] at hs0; exact hs0
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  refine ⟨hz,⟨rat_nonneg _ _,rat_lt hS hv,rat_pos hS hT,rat_nonneg _ _,?_⟩,
    HC.volume.trans ?_⟩
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hb
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hh
    unfold rat
    field_simp
    linarith only [hh]
  · have hh := Nat.cast_le (α := ℚ) |>.mpr hs
    push_cast at hh
    unfold rat
    field_simp
    linarith only [hh]
def CoarseRows.tight (J : CoarseRows) (n S M T₀ TE s : ℕ) (C : DualRate)
    (R P «X» U V : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    outerRate C S T₀ s (J.w i) (J.z (i+1)) (J.T i) (J.k i) &&
    coarseCheck n S M T₀ s (J.z (i+1)-T₀) (J.T i) (J.k i) (J.plan i) R P «X» U V
theorem CoarseRows.readyTight {ι : Type*} {I : Finset ι} {weight t : ι → ℚ}
    {J : CoarseRows} {M TE : ℕ} {L : Layers (rat S M)} {R P «X» U V : ℕ → ℕ}
    (H : CoarseSource L (rat S T₀) (rat S s) (F.E*F.V) I weight t)
    (hX : PayTable L n S «X») (hR : Quad n S R P U V) {cut : ℚ} (hC : C.Valid F S cut)
    (h : J.tight n S M T₀ TE s C R P «X» U V = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.roots.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  obtain ⟨hz,hF,hT⟩ := outerRate.sound hR.roots.scale hC hj.1
  intro K hK hp hm
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have Hc := coarse_of_debit H.gap (fun i hi => H.nonneg i (hK hi)) hp hT'
    (H.layer K hK hp)
  have hb := coarseCheck.sound hR hX hF Hc hj.2
  rw [rat_sub hz,add_sub_cancel] at hb
  exact hb.le
end Iris71.Certificate
end
section
set_option maxHeartbeats 1900000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo
open scoped Classical
variable {N : Net Ω (Fin 5)} {C M : ℕ} {E : ℚ} {L : Layers (value M)} {i : Bin}
variable {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {tariff : Interval.Terms E} {J : Rows} {a : Lot}

-- [ag1 esp_quinticrows_nat: lotAffords]
def Lot.affords (a : Lot) (J : Rows) : Bool :=
  allN (Nat.add J.last 1) fun j =>
    let zj := J.z j
    match Nat.ble a.stop zj with
    | true => true
    | false => Nat.ble (Nat.mul (J.w j) (Nat.sub a.stop zj)) a.denom

theorem Lot.cost (ok : a.affords J = true) (j : ℕ) (hj : j ≤ J.last) :
    value (J.w j)*max 0 (value a.stop-value (J.z j)) ≤ budget a.denom := by
  have check := allN_eq.mp ok j (Nat.lt_succ_of_le hj)
  have hx : J.w j * (a.stop - J.z j) ≤ a.denom := by
    dsimp only at check
    cases hle : Nat.ble a.stop (J.z j)
    · rw [hle] at check; exact Nat.ble_eq.mp check
    · have h1 : a.stop ≤ J.z j := Nat.ble_eq.mp hle
      have h2 : a.stop - J.z j = 0 := Nat.sub_eq_zero_of_le h1
      rw [h2, mul_zero]; exact Nat.zero_le _
  unfold value
  rcases le_total a.stop (J.z j) with h|h
  · rw [max_eq_left (sub_nonpos.mpr ((rat_le (by decide : 0 < 100000000)).mpr h)),mul_zero]
    unfold budget
    positivity
  rw [max_eq_right (sub_nonneg.mpr ((rat_le (by decide : 0 < 100000000)).mpr h))]
  rw [← rat_sub h]
  have hr := (Nat.cast_le (α:=ℚ)).mpr hx
  rw [Nat.cast_mul] at hr
  unfold rat budget
  linarith only [hr]

open Iris71.Certificate.Data
structure WindowRows where
  jet : MoveRows
  front : MoveRows
  side : CoarseRows
  widths : ℕ → ℕ

namespace WindowRows
def cap (p : WindowRows) (i : Bin) : ℕ → ℕ :=
  if i.lo = 0 then unbounded 1024 100000000 else p.widths

def clock (p : WindowRows) (i : Bin) (M : ℕ) :=
  if i.lo = 0 then decide (M ≤ 100000000) else
  clockTable 1024 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200 fourthR twoThirds p.widths

def pick (p : WindowRows) : ℕ → Rows
  | 0 => p.jet.toRows
  | 1 => p.front.toRows
  | _ => p.side.toRows

def test (p : WindowRows) (tariff : Interval.Terms E) (i : Bin) (M slot : ℕ) : Bool :=
  match slot with
  | 0 => p.jet.tight 1024 100000000 M 215000 i.stop 3 tariff.gl thirdR thirdP (p.cap i)
  | 1 => p.front.tight 1024 100000000 M 215000 i.stop 4 tariff.hl fourthR fourthP (p.cap i)
  | _ => p.side.tight 1024 100000000 M 215000 i.stop i.gap tariff.gl
      fourthR fourthP (p.cap i) cumU cumV

def threshold (k : ℕ) (first : Bool) : ℕ :=
  match k with
  | 0 => if first then 4500 else 4830
  | 1 => if first then 3700 else 4500
  | 2 => 3700
  | 3 => if first then 3700 else 4500
  | _ => 2000
def serves (k : ℕ) (i : Bin) : ℕ → Bool
  | 0 => decide (i.lo ≤ threshold k true)
  | 1 => decide (i.lo ≤ threshold k false)
  | _ => true

def valid (p : WindowRows) (tariff : Interval.Terms E) (i : Bin) (M k : ℕ) : Bool :=
  p.clock i M &&
  (if serves k i 0 then p.test tariff i M 0 else true) &&
  (if serves k i 1 then p.test tariff i M 1 else true) &&
  p.test tariff i M 2 &&
  (fees k i).lots.all fun a => if serves k i a.slot then a.affords (p.pick a.slot) else true

def Booked (k M : ℕ) (tariff : Interval.Terms E) (i : Bin) : Prop :=
  ∃ p : WindowRows, p.valid tariff i M k = true
def Scheduled (k M : ℕ) (tariff : Interval.Terms E) (l : List Bin) : Prop :=
  ∀ i ∈ l, Booked k M tariff i
theorem cons {k M : ℕ} {tariff : Interval.Terms E} {l : List Bin}
    (h : Booked k M tariff i) (hs : Scheduled k M tariff l) : Scheduled k M tariff (i::l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h'
  · exact h
  exact hs a h'
theorem empty {k M : ℕ} {tariff : Interval.Terms E} : Scheduled k M tariff [] := by
  intro a ha
  simp at ha

variable {p : WindowRows} {j : Bin} {l : List Bin} {cost : ℕ → ℕ → Prop} {G : ℕ}

theorem pay (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (hc : p.clock i M = true) : PayTable L 1024 100000000 (p.cap i) := by
  have hq : ClockPressure L (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo) :=
    fun a ha hr hz => EitherPane.row loc.lower sv.left sv.right a ha hr hz
  obtain ⟨hs,hδ,ht,hu⟩ := clock_range loc.valid
  unfold clock at hc
  unfold cap
  split
  next hlo =>
    rw [ite_eq_left hlo] at hc
    have ha : M ≤ 100000000 := of_decide_eq_true hc
    apply PayTable.free (by decide) (by decide)
    exact (Dual.val_le.mpr ha).trans (by norm_num [Dual.val,Dual.unit,rat])
  next hlo =>
    rw [ite_eq_right hlo] at hc
    have hδ' : 0 < i.stop - 215000 := by
      by_contra! h
      rw [show i.stop - 215000 = 0 by omega] at hδ
      norm_num [value,rat] at hδ
    have hs' : 0 < i.gap := by
      by_contra! h
      rw [show i.gap = 0 by omega] at hs
      norm_num [value,rat] at hs
    exact clockTable.pay fourthRoots twoThirdsValid hs' hδ'
      (Dual.val_le.mp (ht.trans hu)) (by decide) (by decide) (Nat.pos_of_ne_zero hlo) hc hq le_rfl

theorem ready (src : FourSources tariff N C L i pool row)
    (hd : i.check = true) (hx : PayTable L 1024 100000000 (p.cap i)) (slot : ℕ)
    (ok : p.test tariff i M slot = true) :
    (p.pick slot).Ready 100000000 215000 i.stop pool (fun P => coord slot (row P)) (fun P => (row P).t) := by
  have he : tariff.g.E*tariff.g.V = E*Dual.V := by rw [tariff.gc.heavy,tariff.gc.volume]
  have hb := src.B
  have hj := src.J
  rw [← he] at hb hj
  have hg : tariff.g.dim = 3 := tariff.gc.size
  have hh : tariff.h.dim = 4 := tariff.hc.size
  match slot with
  | 0 =>
    have roots : Roots 1024 100000000 tariff.g.dim thirdR thirdP := by rw [hg]; exact thirdRoots
    refine MoveRows.readyTight (J:=p.jet) src.jet hx roots tariff.gv
      ?_
    rw [hg];exact ok
  | 1 =>
    have roots : Roots 1024 100000000 tariff.h.dim fourthR fourthP := by rw [hh]; exact fourthRoots
    refine MoveRows.readyTight (J:=p.front) src.plane hx roots tariff.hv
      ?_
    rw [hh];exact ok
  | 2 => exact CoarseRows.readyTight (J:=p.side) hb hx commonQuad tariff.gv ok
  | _+3 => exact CoarseRows.readyTight (J:=p.side) hj hx commonQuad tariff.gv ok

theorem receipt {k : ℕ} (good : Booked k M tariff i)
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (src : FourSources tariff N C L i pool row) (reg : Register N C E i pool b row)
    (a : Lot) (ha : a ∈ (fees k i).lots) (hs : serves k i a.slot = true) : GridBound pool row a := by
  obtain ⟨p,check⟩ := good
  simp only [valid,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨hc,hg⟩,hh⟩,hb⟩,ht⟩ := check
  have claim (s : ℕ) (h : serves k i s = true) : p.test tariff i M s = true := by
    match s with
    | 0 => rwa [if_pos h] at hg
    | 1 => rwa [if_pos h] at hh
    | _+2 => exact hb
  have enough : a.affords (p.pick a.slot) = true := by
    have hz := List.all_eq_true.mp ht a ha
    rwa [if_pos hs] at hz
  refine ⟨(p.pick a.slot).last,(fun j => value ((p.pick a.slot).w j)),
    (fun j => value ((p.pick a.slot).z j)),value 215000,value i.stop,
    ready (p:=p) src loc.valid (pay (p:=p) sv loc hc) _ (claim _ hs),?_,Lot.cost enough⟩
  refine ⟨?_,reg.time,reg.stop⟩
  match a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | _+3 => exact src.J.nonneg

end WindowRows
end Iris71.Certificate.Corridor.Auction
end
end UnitQuinticRows

section UnitQuinticSpectrum
section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Motion Finset

/-- The candidate cut positions and the two rates at each cut. -/
structure Sequence72 extends Rows where
  a : ℕ → ℕ
  T : ℕ → ℕ

namespace Sequence72
def checked (r : Sequence72) (i : Bin) (C : DualRate) : Bool :=
  r.toRows.check 215000 i.stop fun j => C.check 100000000 (r.w j) (r.a j) (r.T j)

def packed (last W «Z» A T : ℕ) : Sequence72 :=
  ⟨⟨last, entry 54 W, fun j => if j = 0 then 215000 else entry 23 «Z» (j-1)⟩,
    entry 26 A, entry 26 T⟩
end Sequence72

structure Docket where
  parcel : WindowRows
  jet : Sequence72
  front : Sequence72

namespace Docket
def get (d : Docket) (s : ℕ) := if s=0 then d.jet else d.front
def needed (k : ℕ) (i : Bin) (s : ℕ) :=
  !(WindowRows.serves k i s) && (fees k i).lots.any fun a => a.slot == s
def ok {E : ℚ} (d : Docket) (k M : ℕ) (i : Bin) (D : Interval.Terms E) :=
  d.parcel.clock i M &&
  (if needed k i 0 then d.jet.checked i D.gl else true) &&
  (if needed k i 1 then d.front.checked i D.hl else true) &&
  (fees k i).lots.all fun a => if WindowRows.serves k i a.slot then true else a.affords (d.get a.slot).toRows

variable {E : ℚ} {D : Interval.Terms E} {k M : ℕ} {i : Bin}
theorem push {y : Bin → Docket} {l : List Bin} (head : (y i).ok k M i D = true)
    (tail : ∀ a ∈ l, (y a).ok k M a D = true) : ∀ a ∈ i::l, (y a).ok k M a D = true := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact head
  exact tail a ha
end Docket
end Iris71.Certificate.Corridor.Auction
end
end UnitQuinticSpectrum

section UnitQuinticPanel3N4
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def parcel3_12 : WindowRows :=
  ⟨⟨⟨0,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩,
⟨⟨0,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩,
⟨⟨0,entry 27 0x5f5ebcd,entry 23 0x29485c8347d8⟩,entry 28 0x8ca2397,entry 34 0x2e9f7a891,entry 15 0x4001⟩,
(fun i : ℕ => Nat.land (Nat.shiftRight 0x2ddd5d447b770dcf5addad3a90b76513bdedd793df2b7571740add3de68eb747815e2dcfcdaceb736a03e2dcb70da3b724a4bdadc6d206cb711b0d96dc1f8796b6fdddd4edbce9bd3b6e93f56adb7aa361b6d3e52c6db23d77eb6bddc5eadaca67e3b6a72fe52da6e7d0fb68fe921eda1039e6b67810366d9afbcd2b65fac442d94d20a1b646c39aad8e87d26b62d5bdbad881e7b9b6137a17ed819739cb5f922e46d7af3248b5de5a6cad74333adb5c32480ad6d58667b5a784a0ed66637eab58b7e08ad5f554a3b56f13b5ed582e81bb55248702d50efd0bb5351ecded4999d75b517993b2d422d2b9b4f9b9fc6d3aaa5a0b4db8332ed3311e6eb4bcf6dfed2b644ecb49e16e76d23a2074b47ee5132d1bcb7fbb45f63146d13e1219b43f92866d0be3512b41f74efed03d26d8b3ff0bc42cfbaed16b3de58656cf378d33b3bd5c252ceb30c57b39c18462ce2d6f70b37a8dfd6cda6bb38b358be726cd1ef433b336aac02cc961eb7b31453f6ecc0c3eeeb2f1bb1bacb8158d8b2cee1296caf5704db2abc711aca688903b2886dbd6c9daa68bb264d60cac94bcc56b24100d82c8bbfdb7b21ceef06c82b3de2b1f8a11f2c7998ff0b1d418276c706f6e1b1af54c5ec673759ab18a57b12c5df0eecb165219a2c549c58eb13fb32c6c4b39c23b11a0d0dac41c953ab0f42fdfac384b34fb0ce1c3eac2ebf8cab0a7d2c2ac2526803b08153ff6c1b8033fb05aa0842c11cccb5b033b8dcac080c68bb00c9d90ebfe3f2dbafe54f252bf4653aeafbdce1a2bea7eb00af961aed2be08bac0af6e36186bd68c4d1af462012ebcc80b09af1dd9512bc268f35aef56244ebb845314aeccbb5c2bae1585caea3e5036ba3da0b7ae7adfa3ab9992dc6ae51aba46b8f3f2dcae283c8aeb84dacb4adfe88aaeb7a65445add4906dab6fdeb31adaa543a2b654730ead7fd4756b5a9ed6ead5511826b4fe5bd7ad2a0bc1eb451bfc9acfec3932b3a41abeacd339536b2f56e27aca76d5e6b245bb6fac7b600dab19503faac4f11b96b0e34924ac2282b86b0308c46abf5b35f6af7cceafabc8a401aaec811aaab9b54f12ae12567cab6dc67eaad5b9e65ab3ff8f92aca3ea9eab11ecae6abeb3c5baae3a1eaaab3194cbaab518f8eaa76f518aa8652236a9bb5e67aa574db26a8fed1d8aa280bedaa8415086a9f88d1aea782db88a9c8d17fea6c373f1a998d9602a6031acea968a4feea541d128a938349daa47f9805a907887d6a3bc7066a8d6a0ddea2f85b48a8a57dfe2a23359a6a874201c2a16d6c74a84287746a0a694a4a810b44329fded325a7dea6c369f1628e1a7ac5f2fa9e4c96c0a779ddc129d821da5a74722b029cb6be71a7142e34e9bea7a01a6e10085e9b1d5130a6ad99d9a9a4f44d4a679fa652998055c1a646225d298b084c8a61211f5a97dfd2b7a5ddc9616970e4059a5a948d32963bce77a574907ca95687dd6a53fa08ee94944f3aa50a793aa93bf4363a4d51aaf692e95b0fa49f851c2921296f8a469b8afa9139c62fa4331b882905eda99a3fc42e928f830148a3c52ee3a8ea63a7da38ddf87a8dc88679a35654e5a8ce9e57ca31e8f0ce8c0a57c2a2e68e0c28b29dd85a2ae51f228a4876ffa275dacc689662466a23d28a8e8882e5efa2043b946879ebbcea1cb139b286b9a632a191b0c9685d3a54ba158132a684ecb945a11e3ac968404e24da0e427b12831c208da0a9d9eba8232742ca06f5182e8147dd4fa0348e7fa805c5c1b9ff990eb27f6ff0b49fbe58cde7e829b399f82e62fa7d945bca9f47391827ca532849f0b518ea7bb51f849ecf2f99a7ac422e49e92d340279d23cbd9e563c87a78df6d259e196b75a77ebb4339ddc600fa76f711fa9d9f1a5a67601868d9d619a5a2750b11fc9d23e01327413b4589ce5eb88e731b6dae9ca7bcbee72223e0b9c6953b827128257a9c2ab076e702d24049bebd2fda6f3139b29bacbb4e66e34668b9b6d696a66d36aa939b2ddd52a6c3805cf9aee1708a6b3878429aae168c26a3801ec9a6ddbdda6936a2cd9a2d66fca68345ae499ecb7e8e67312a2e99abcea16662d10a7996aab24e65280e4999294d71e6422230d98e7b5866631b4eeb98a5e3606621391da9863d6fd6610aebd09821905a660015cbf97df0f7425ef6e49a979c544725deb835397595ecfa5cdf38da97162f0965bd2051d96d2c4f025ac3e80b968f207f259b4e190964b41b1658a4f1979607288125794180a95c2d4e96568254d2957e46e3a556fa7d695397e69a545c10fc94f47b74e5347902994af3dfea523225419469c5ff2511bd0269424136f2500490ba93de264724eec66de9397fe7ee4dd3526f93519c0da4cb9534c930afeeb24b9e695192c4270de4a82945a927d146d24965d4419235c6ff2484828e091ee3eb9e4729920d91a67b936460a0fa1915e7d80e44e9a16f91164477e43c8474d90cdd06ce42a6010d9085215524182ce82903c37246405eaf7c8ff311cf23f39a3cb8fa9b148e3e13ab3e8f60158563cecc5a28f163e77a3bc4f2c38ecc2c12a3a9c326c8e81de48a397284668e37550c23847e87a8dec904f6371c5e718da19003e35efe60f8d56541ae34c27f1a8d0adc85a339429578cbf293563264e4888c733a1a23134b06e8c270f24630038cc98bdaa843e2ed1795a8b8e056862d9e75dd8b41268162c6a82118af40b7de2b359db08aa6b44ca29ffc8758a5920dc228c9021a8a0b511aa27914a5789bd44f5e2658a0e2896efc5ba251f057189207738e23e477b988d1b57aa22a8f76c8882b70da216c843e88337bdea202f1ddf87e403d921ef0c3fe87944ee921db1764b87445cfa21c71347186f42df721b2ffe1e86a3c1cb219edd2fc86531860a18aab2b4860231a1e17669cef85b10d78a16219154855fabcea14db8f89850e0c8d61394973284bc2f9d6124ca7f2846a14e761103c16b8417bc53e0fb9e33e83c525cae0e6f0d0a83725133e0d233e6e831f3e7660bd6770582cbed7960a88b66c82785e23a0939fc3d8224905b607ea481181d08406e0699997f817c390be0547f01e8127af4fa03f54b8280d2e6b7202a1ab3e807ddf26e014d0ee5802898839fff776087fd312b15fea0e0367f7d4d935fd494cfc7f27490d5fbf0bbe87ed10501dfa972c847e7a81541f93c9e5b7e23bde5df7e110f57dccba995f68483d87d75774fdf526f68a7d1df3ea9f3c8688f7cc6304a9f268d96a7c6e2c501f108489b7c15e7db1efa6b5a37bbd62cbdee441fff7b649d011ece0872c7b0b9659deb7beaa47ab24eb4dea1649e27a58c5f01e8afa45d79fefbe9de747f98c79a4f07ede5df48e2794aa38c1e47591d378f014ee9e30ad3d2789544825e19f0e4d783a32231e03240b477deddac9dec46a73778346f95dd558af577276de41dbe5a1a376cb5246dda74ade5766ef3fb5d902af20761252da9d78fa4b875b56ebd9d61b8e117558477d1d4a66a8b74fadcf09d3303985749d2eefdd1b8fa5b743f3d515d040ac6973e107ec5cec74f0873828e969cd4ce1917323d1261cbd1635972c4cf6fdca54d3b4726589489c8d731f37205fe845c7587d6671a62ef71c5d8b55c71461a741c457d92070e5c0cddc2d5e7fd708521d6dc152e13a70243d60dbfcec41e6fc3133d1be498fec6f61a33c1bcc343e76effed2e5bb3bdf4d6e9df0e31b9b3615d6e3bae29db829c9516dd924d0db69f16646d7654a69b51347cc6d133d785b3865cbe6cafdf129b1f8546c6c4c39425b0692e076be84bd31aed8e8bd6b84168fdad4783b86b1f99435abb4fe236abad3b79aa2157236a55c5b5da88c8dde69f06f071a6f6a175698acf735a55f91076924e6c1da3c75bb168beb4ba1a22e008e68583921da0937eb567f173bed9ef7d53b678a6455d9d5b033267230aab59bbd07aa66bb668299a1de1af6653779e9987d904c65eb3dc1996dc12886582b8acd953967676519e821193958dea64b0cbde591f08510644763a3d904a4bd563ddaf3058ea2e1316373ae4118cfa44196309609398b507381629ec5e3d89a56e566233dded187f9338561c8a869d864bc1f6615d2513d849d188e60f153a4182ed3630608533d29813c19ba6018c556d7f89c2075fac07e697dd62dee5f3efb3797c215c445ed19efe57a6b4bd85e63f2ee978b3fb785df5f6bad76fb69ec5d87aa14d754195f95d190cad573867e605caa1e34571ca21df5c3ade585700c7f2e5bcb4cc756e4d95035b5b692dd6c8d620f5aeb333816acbe4ff5a7aaa90569091c7b5a09cee056745072759989fd05657fa3a359271d07d63b8f08958b5462d161f0ec7258431ae55602795ee57d09ad415e5ceb8b575dc59c15c90ebd056ea9aded5ac3954156771a3c958f4e65d5603435455724dd9d558f15c3d55537975551a912755380b85454a5b519d51ac98a35430813514fd718c653baf51154e00371b5345104514c27f1fa52ced265d4a4e47b652583b07d4873369c51e149bd54696bcf25169fe17144b8d8f950f257a4542d988eb507a55f3140f8cafb5001f88f13f169d554f893f02d3d32fe224f1028d753b4deb804e96b5935396763874e1ce4bc1377f64494da2b5d4d3595ebcf4d28285f533aaf81d4cad3bdb931be872e4c31efc6d2fd096f34bb6439cd2de125584b3a36d792bf030414abdc8ef129fdb5894a40f95892809b30149c3c787926142672494632ed5241d0d9e48c83af8d2224663b4849df16d202a2df847cb1eb191e2e6279474bf93111c31015946cc6dfa91a320828464c7c7111831746d45cc23f4d162f43a4454b63e39142b733e44ca3b981122600a04448aa6a5101ee92543c6afaf90e162a1d43444aba50c0bc0ca42c17ad9909ffaa63423e3f59907f1e41341ba9783505e26af74136829c903d13c1f40b1ffe7901be548d402d0ea2cffa9b1353fa7ae0a0fd934eff3f21dd550fb7b2ac03e9b9bb74f96141413e14e8610f7458f3b3d8dc27e8f52811553d0629378f308c4273c7e1bb00f0e7a4383bf599074eec4adfc3b6ca0584ec9fddd73ae330b9cea7930193a59493d0e850a0fe39cee8eece6262caf39440ed6ce3f9cf4138b8b9f7ce1cb84b4382ce94ecdf9b48f037a09bd34dd6917c93713d0770db34ecfb368686264d8fec42835f8bbc64d6c698db356a7036cd48c668434dba2504d250287a344c50e54d011d9f633bc7ac04cdd17617332c1ea58cb8ef7db329b3b508c94a5a243209cf760c70397b33177d9c20c4baab2730e558d80c26f8efe30524b530c0223d912fbeafc4cbdd2b1142f2a84b54bb80e3942e95c8a30b92ccef62e007a020b6d66cf62d6a973bcb47db7212cd41eae0b222a6da2c3d0eab4afc535522ba56579cad655b882b0d21530ab0312482a7440634a89e522829dac0c88a63713822940a0928a3cd4e7828a5ddc18a160faeb280a764609ef2107b276e67ff49c80868326d1b0bb49a0c541626344e35497956ffb25963e150951bd0a724f77ded8929f6c3c24580b3c09020388223b7e36708d9e2ae3231703bd08b193866227569724889155a621d311a00860676d1212ff943083788f9c208c1d39080e7933f1fe77a3fc7e53746c1f420cf1c7bbc25451e9bd1c50792197551df4c50807683bb811d4ce2de873e282011ca427400713dda531bfa8df2c6e95b32a1b50128906be9fa5f1aa4b05c8693a9ce419f8628ac668786ac194b23eec63d0a298189cef1c46115da6017edbe5a05e571678173d8b9985b943df1168c506fc58cd365a15da060c45601e3961526a52f0533227b51472261c4505de2bc13bc808f44d84f2721305ababc4aa7321a124d9dea847c47a2511944d06444dc9fdb10d9ade1041ef74eb101db46883efcc6f00f60537303c045ed70ea17c954390600260de11fef83601681b0d1f2bef032f64c950c5b8d0042fe45ab60b962d2c82ccb35280acef39b429aa71dc0a05c3eec26819719093a7d69423501780086cf9c1820154c8a079d0b8141cd06eb306ca7ba58198089dc05f50606416246b44051c5399012ba83c3043ff09b40f40b296035f3a0e40bb3daa3027935930080ee300018c23a7404476808009388d8800000000 (Nat.mul 34 i)) 17179869183)⟩

theorem spot3_12 : WindowRows.Booked 3 12096628 Interval.bill3 b3_12 :=
  ⟨parcel3_12,by decide +kernel⟩

end Iris71.Certificate.Corridor.Auction
end UnitQuinticPanel3N4

section UnitQuinticCut3N2
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 26000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def record3_12 : Docket :=
  ⟨parcel3_12, Sequence72.packed 0 0 0 0 0, Sequence72.packed 0 0 0 0 0⟩
theorem aligned3_12 : record3_12.ok 3 12096628 b3_12 Interval.bill3 = true := by decide +kernel
end Iris71.Certificate.Corridor.Auction
end UnitQuinticCut3N2
