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
structure SharpRate (P : Motion) (cut : ℚ) (W a T : ℚ) : Prop where
  heavy : 3 ≤ P.E
  weight : 0 < W
  coefficient : 0 < a
  scale : 0 < T
  second : P.E*P.V ≤ T^2*W
  moving : Gap.Rate P.E (W/(P.V*P.Y^2)) (a*P.Y) cut
  fixed : StaticRate P.C P.L P.A P.f W a
namespace Motion
variable {ι κ : Type*}
def SharpFactor (P : Motion) (cut : ℚ) (I : Finset ι) (weight N order : ι → ℚ) (y : ℚ) : Prop :=
  (0 ≤ y ∧ ∀ i ∈ I, order i ≤ 0) ∨
  (∃ cost, Gap.Bill I weight order cost P.E P.V y P.Y cut) ∨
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
variable {cut r₁ r₂ : ℚ} {P : Motion} {I : Finset ι} {weight t N order : ι → ℚ} {y W a T : ℚ}
theorem SharpFactor.bound (F : P.SharpFactor cut I weight N order y) (H : SharpRate P cut W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (∑ i ∈ I, weight i * order i) ≤ (∑ i ∈ I, weight i) * (a*y) := by
  rcases F with ⟨hy,ho⟩|⟨cost,hc⟩|⟨J,hJ,D,hD,hc,hd,ho⟩
  · exact (sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ho i hi)).trans
      (mul_nonneg (H.weight.le.trans hm) (mul_nonneg H.coefficient.le hy))
  · exact hc.bound H.heavy P.volume P.degree H.weight hw hm H.moving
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
    (q : Stage D (enlarge (liftSystem F π (N.V t))) ⊥ (n+2) d) (hi : IndexTwo D n)
    (hd : Fintype.card σ = n + 2 + r)
    (hc : ∀ i ∈ U, dim ((J' i).comap π) = n+r)
    {j : σ} (hf : f ≠ 0) (hf' : pderiv j f ≠ 0) (hw : N.w j = C)
    (hy : NZ (Ideal.span {π f}) (π (pderiv j f)))
    (hx : π (pderiv j f) ∈ envelope E (π f))
    (hz : P.Y ≤ rate E D n (d 0) (π f))
    (low : rate E D n (d 0) (π f) / P.Y < cut → ∀ i ∈ U, orders N π J' C f i ≤ 1)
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
    h.weight (fun i _ => copies_nonneg _ _) h₁ hz ?_ low ?_⟩)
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
  rcases ha with ⟨hy,hm⟩|⟨f,hf⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
  · left
    refine ⟨hy,?_⟩
    intro i hi
    unfold liftZero
    split
    next hj => exact hm ⟨i,hj⟩ (mem_attach ..)
    exact le_rfl
  · right;left
    refine ⟨liftZero J f,hf.degree,?_,?_,?_,?_⟩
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
    rw [sum_lift h hw]
    simp only [liftZero_eq];exact hf.bezout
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
    (hc : Invoices Q U₀ M count) (hf : Prime F)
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
      (generic_deriv l₀.e l₀.u j F) ?_ ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    · intro hsml k hk
      rw [he,cutoff] at hsml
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
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.SharpLayer ℕ (l₀.cutoff Q) (ratio d₀ 1) (ratio d₀ 2) U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_sharp p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_sharp hthin hY q hs hm p hbox hp hl h.some hc)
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
structure TightSource (l₀ : Lens τ ι ν) (N : Net Ω (Fin 5)) (C : ℕ) (Q : Motion)
    {μ : ℚ} (rows : Layers μ) {κ : Type} (U₀ : Finset κ) (w t count : κ → ℚ) : Prop where
  nonneg : ∀ i ∈ U₀, 0 ≤ w i
  time : ∀ i ∈ U₀, 0 ≤ t i
  price : ∀ i ∈ U₀, Q.f*w i ≤ count i
  layer : ∀ I ⊆ U₀, 0 < (∑ i ∈ I, w i) → ∀ i < rows.n, 0 < rows.R i →
    ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T → (j:ℚ)/unitC C = rows.level i →
      LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
        Q.SharpLayer ℕ (l₀.cutoff Q) (ratio d 1) (ratio d 2) I w t count (rows.R i) (rows.level i)

theorem source_tight (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ Q.Y) (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) : l₀.TightSource N C Q rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_⟩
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
    (hc.lift hU) (fun k _ => (hp' k).2.2.2)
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
  Nat.ble (Nat.mul S C.d) ay &&
  Nat.ble (Nat.mul C.quad s3) (Nat.mul wcd a2) &&
  ((Nat.ble (Nat.add (Nat.mul C.u W) C.v) aw &&
    Nat.ble (Nat.add (Nat.mul C.m W) C.b) aw) ||
   Nat.ble (Nat.mul C.cross S) ay) &&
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
theorem DualRate.check.sound (hS : 0 < S) (HC : C.Valid P S cut)
    (h : C.check S W a T = true) : SharpRate P cut (rat S W) (rat S a) (rat S T) := by
  have hS' : 0 < (S : ℚ) := by exact_mod_cast hS
  have hd : 0 < (C.d : ℚ) := by exact_mod_cast HC.den
  have he := sub_pos.mpr P.heavy
  have hy := P.degree
  have hv := P.volume
  unfold DualRate.check at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, dr_add, dr_mul] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hW1, ha1⟩, hT1⟩, hq0⟩, hy'⟩, hq'0⟩, hl⟩, hb⟩, hc0⟩ := h
  have hW : 0 < W := by omega
  have ha : 0 < a := by omega
  have hT : 0 < T := by omega
  have hq : C.second * S ^ 3 ≤ T ^ 2 * W * C.d := by
    rw [show C.second * S ^ 3 = C.second * (S * S * S) by ring,
        show T ^ 2 * W * C.d = T * T * (W * C.d) by ring]; exact hq0
  have hq' : C.quad * S ^ 3 ≤ W * a ^ 2 * C.d := by
    rw [show C.quad * S ^ 3 = C.quad * (S * S * S) by ring,
        show W * a ^ 2 * C.d = W * C.d * (a * a) by ring]; exact hq'0
  have hc : C.static * S ^ 4 ≤ a ^ 3 * W * C.d := by
    rw [show C.static * S ^ 4 = C.static * (S * S * S * S) by ring,
        show a ^ 3 * W * C.d = a * a * a * (W * C.d) by ring]; exact hc0
  have hA := rat_pos hS ha
  have hW' := rat_pos hS hW
  have hy₀ := mul_le_mul_of_nonneg_left HC.degree hA.le
  refine ⟨HC.heavy,hW',hA,rat_pos hS hT, HC.volume.trans ?_, ⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · unfold rat
    field_simp
    have hh := Nat.cast_le (α := ℚ) |>.mpr hq
    push_cast at hh
    linarith only [hh]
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
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dg0 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2156280545857391139494,2300426581411732414946,24599787,9727676534956444,22587668,5981749139843208,1069589422407794015310,196025504168853739954,424589783367142790636⟩
theorem okg0 : dg0.Valid mg0 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg0,mg0,rat]

def mh0 : Motion :=
  ⟨4,(15959/1000),(179983597752/1332089297027),(3389035031273/1149396914400),(478726372754028/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dh0 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2156280545857391139494,2300426581411732414946,31915335,7497924297152249,30116891,4486311854882406,1069589422407794015310,261367338891804986606,996470338668761958221⟩
theorem okh0 : dh0.Valid mh0 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh0,mh0,rat]

def mg1 : Motion :=
  ⟨3,(8187/500),(179983597752/1332089297027),(95307986/24914673),(368381428698906/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dg1 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2212352757558050160917,2356254979332347686669,24636606,9742236211465211,22587668,5981749139843208,1065044880967867828802,201122977959822741902,458581862446623207292⟩
theorem okg1 : dg1.Valid mg1 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg1,mg1,rat]

def mh1 : Motion :=
  ⟨4,(8187/500),(179983597752/1332089297027),(3389035031273/1149396914400),(491175238265208/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dh1 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2212352757558050160917,2356254979332347686669,31963104,7509146643193616,30116891,4486311854882406,1065044880967867828802,268163970613096989202,1076246395180927219166⟩
theorem okh1 : dh1.Valid mh1 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh1,mh1,rat]

def mg2 : Motion :=
  ⟨3,(4371/250),(179983597752/1332089297027),(95307986/24914673),(393354152886996/166511162128375),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dg2 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2362329034636921278458,2505639458965780856137,24726961,9777966036392601,22587668,5981749139843208,1060664887163309876244,214757184966992843497,558309360331308065293⟩
theorem okg2 : dg2.Valid mg2 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg2,mg2,rat]

def mh2 : Motion :=
  ⟨4,(4371/250),(179983597752/1332089297027),(3389035031273/1149396914400),(524472203849328/166511162128375),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dh2 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2362329034636921278458,2505639458965780856137,32080329,7536686572332231,30116891,4486311854882406,1060664887163309876244,286342913289323791329,1310296995276997292949⟩
theorem okh2 : dh2.Valid mh2 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh2,mh2,rat]

def mg3 : Motion :=
  ⟨3,(3219/200),(179983597752/1332089297027),(95307986/24914673),(72420900145461/33302232425675),11,(1270500968659183/1000000000000000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dg3 : DualRate := ⟨1000000000000000000000,3825375753476676173915,2174656017643631204346,2318720675983719392775,24612050,9732525770162146,22587668,5981749139843208,1066247101689301093078,197696001603966473123,435537404482674506908⟩
theorem okg3 : dg3.Valid mg3 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg3,mg3,rat]

def mh3 : Motion :=
  ⟨4,(3219/200),(179983597752/1332089297027),(3389035031273/1149396914400),(96561200193948/33302232425675),11,(1270500968659183/1000000000000000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dh3 : DualRate := ⟨1000000000000000000000,2948533260194212332748,2174656017643631204346,2318720675983719392775,31931245,7501662003514172,30116891,4486311854882406,1066247101689301093078,263594668805288630830,1022163325518561365680⟩
theorem okh3 : dh3.Valid mh3 100000000 (346855658/308010091) := by
  constructor <;> norm_num [dh3,mh3,rat]

def mg4 : Motion :=
  ⟨3,(1107/100),(179983597752/1332089297027),(95307986/24914673),(49810460677866/33302232425675),11,(154705/100000000),(3/100),Or.inl rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dg4 : DualRate := ⟨1000000000000000000000,3825375753476676173915,1495709357894687631694,1644240575163276274364,23975422,9480779307271759,22587668,5981749139843208,1099304865938430983119,135973577990426148336,172553879494133597662⟩
theorem okg4 : dg4.Valid mg4 100000000 (1002473/866200) := by
  constructor <;> norm_num [dg4,mg4,rat]

def mh4 : Motion :=
  ⟨4,(1107/100),(179983597752/1332089297027),(3389035031273/1149396914400),(66413947570488/33302232425675),11,(154705/100000000),(303/10000),Or.inr rfl,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
def dh4 : DualRate := ⟨1000000000000000000000,2948533260194212332748,1495709357894687631694,1644240575163276274364,31105295,7307620197740208,30116891,4486311854882406,1099304865938430983119,181298103987234864448,404966933906290804925⟩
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
    (ha : ∀ P ∈ pool, w (r P) ≠ 0 → P ≠ ⊥ ∧ w (r P) = l₀.bill E (b P) P ∧
      l₀.Screen F P ∧ F.f * w (r P) ≤ (r P).N) :
    l₀.TightSource N C F rows pool (fun P => w (r P)) (fun P => (r P).t) (fun P => (r P).N) := by
  apply l₀.source_tight (M:=id) (ax:=b) thin minY ss.weights ss.scale hc ss.inside _ _ _ _ _ hz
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

theorem WindowSurvey.tightBase (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : baseProjection.TightSource N C F tab I w t n) :
    F.Timed (baseProjection.cutoff F) 3 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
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
  refine ⟨h.nonneg,h.time,h.price,?_⟩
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

def bill2 : Terms (17484/1000) where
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

def bill4 : Terms (11070/1000) where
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
    (loc : Located N C rows fees l i j) (bill : Screening a pool r) :
    FourSources a N C rows i pool r := by
  have hg := reg.tight ss Lens.flight_thin a.gm a.gc bill.invoices Entry.g (by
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
  have hh := reg.tight ss (Lens.project_thin firstProjection) a.hm a.hc inv Entry.h (by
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
    (hpre : x < s → preUpper (b/(x+b)) z ρ ≤ q*x^2*min x D/D) :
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
  have hub : 0 < u+b := by positivity
  have hy : 0 ≤ b/(u+b) := by positivity
  have hy' : b/(u+b) ≤ 1 := (div_le_one hub).mpr (by linarith)
  have hyy : b/(u+b) ≤ b/(x+b) := by gcongr
  have hP' := (hd'.trans (P.pre_le hρ hR hz hz₁ hy hy')).trans
      ((preUpper_mono hz₂ hyy).trans (hpre (hu.trans_le hh)))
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
      preUpper (value 170000 / (value (w.x-215000)+value 170000)) (value (root i)) (strip r.n i) ≤
      rat 200 r.q * value (w.x-215000)^2 * min (value (w.x-215000)) (value (r.top-215000)) /
        value (r.top-215000)) := by
  have hS : 0 < (100000000:ℕ) := by decide
  have hv := h.low
  have hd : 0 < r.top-215000 := by omega
  have hg := (rat_le hS).mpr h.good
  obtain ⟨hz,hz₁,hz₂⟩ := rankTest.sound h.count hS hZ hi
  have pre : value (w.x-215000) < s →
      preUpper (value 170000 / (value (w.x-215000)+value 170000)) (value (root i)) (strip r.n i) ≤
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
def bill := d.j*d.blend 0+d.reserve*d.blend d.stop+d.trim+d.irregular+973/1000
def safe (cost : ℕ) : Prop :=
  0 < d.slope ∧ d.slope ≤ 20 ∧ mid < d.stop ∧ d.stop < d.cut ∧ d.gate < d.mass ∧
  95/100 ≤ d.pay ∧ d.left ≤ 2813875 ∧ d.right ≤ 31717083 ∧
  d.surfaces ≤ 11*p ∧ 61/10*d.lines ≤ 28/1000*scale ∧
  (cost:ℚ)/10000000000000000 + d.bill < 25022/100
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
  | 0 => b0_0::lane0
  | 1 => b1_0::lane1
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
  if i.lo = 0 then 1806159226435476537 else
  if i.lo = 2500 then 2039775743562224740 else
  if i.lo = 3700 then 2185734007607926252 else
  if i.lo = 4500 then 2244173450008501269 else
  if i.lo = 5000 then 2274311684844131290 else
  if i.lo = 5400 then 2272918301028491428 else
  if i.lo = 5700 then 2276139479254041119 else
  if i.lo = 6000 then 2269153273726108115 else
  if i.lo = 6300 then 2268236487777414093 else
  if i.lo = 6600 then 2194689892405652533 else
  if i.lo = 6900 then 2123963875175845939 else
  if i.lo = 7200 then 1901291637265151996 else
  if i.lo = 7500 then 1401719359967257280 else
  0
theorem audited1 : audit 12176043 16374 price1 (lane 1) = true := by decide +kernel
def price2 (i : Bin) : ℕ :=
  if i.lo = 0 then 1743261209704147399 else
  if i.lo = 2500 then 1966372008862068381 else
  if i.lo = 3700 then 2127389876727761653 else
  if i.lo = 4500 then 2174045602863129826 else
  if i.lo = 5000 then 2155331652215080040 else
  if i.lo = 5400 then 2171102412026357117 else
  if i.lo = 5700 then 2133130935265905428 else
  if i.lo = 6000 then 2092447480226909963 else
  if i.lo = 6300 then 2044376315576775224 else
  if i.lo = 6600 then 1826231569660409532 else
  if i.lo = 6900 then 1469650237606451040 else
  0
theorem audited2 : audit 12559854 17484 price2 (lane 2) = true := by decide +kernel
def price3 (i : Bin) : ℕ :=
  if i.lo = 0 then 1838539367360186319 else
  if i.lo = 2500 then 2071416542957323967 else
  if i.lo = 3700 then 2196736508295232311 else
  if i.lo = 4500 then 2267900277676305566 else
  if i.lo = 5000 then 2319356684759974412 else
  if i.lo = 5400 then 2299266758816845627 else
  if i.lo = 5700 then 2299095448410905414 else
  if i.lo = 6000 then 2305523617302904787 else
  if i.lo = 6300 then 2296234186954761615 else
  if i.lo = 6600 then 2234710210301004574 else
  if i.lo = 6900 then 2166910242943280210 else
  if i.lo = 7200 then 2054134413349357084 else
  if i.lo = 7500 then 1356974195360361264 else
  0
theorem audited3 : audit 12087628 16095 price3 (lane 3) = true := by decide +kernel
def price4 (_ : Bin) : ℕ := 2248239419901270561
theorem audited4 : audit 13747660 11070 price4 (lane 4) = true := by decide +kernel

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
    card < 250220000000000000 := by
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
def a0_0 : Scheme := ⟨447785031,[
    ⟨1,5000000,0,2263949055,16651941234060000⟩,
    ⟨2,4900000,0,259647984,45141062143419083⟩,
    ⟨2,5000000,0,183248517,47197159817011832⟩,
    ⟨3,4900000,0,29025445,45141062143419083⟩,
    ⟨3,5000000,0,81861226,47197159817011832⟩,
    ⟨0,4200000,4,178003684,18505479590680000⟩,
    ⟨0,4400000,1,28898577,19434236408280000⟩,
    ⟨0,4600000,2,734351965,20362993225880000⟩,
    ⟨0,4600000,4,540190797,20362993225880000⟩,
    ⟨0,4600000,5,578939479,20362993225880000⟩,
    ⟨0,4800000,6,200545459,21291750043480000⟩,
    ⟨0,5000000,4,435452843,22220506861080000⟩,
    ⟨0,5000000,5,625586014,22220506861080000⟩,
    ⟨0,5000000,7,36138721,22220506861080000⟩,
    ⟨0,5000000,8,1195520239,22220506861080000⟩,
    ⟨0,5200000,2,954770529,23149263678680000⟩,
    ⟨0,5200000,4,217727174,23149263678680000⟩,
    ⟨0,5200000,6,535761393,23149263678680000⟩,
    ⟨0,5200000,7,993145729,23149263678680000⟩,
    ⟨0,5200000,8,148865248,23149263678680000⟩]⟩
def a0_1 : Scheme := ⟨431926554,[
    ⟨0,5300000,0,1724050976,23613642087480000⟩,
    ⟨1,5100000,0,2210194977,17145909888064902⟩,
    ⟨2,5000000,0,47887076,46188798725857469⟩,
    ⟨2,5100000,0,344577688,48344428846897692⟩,
    ⟨3,4900000,0,157389002,44272157556493426⟩,
    ⟨0,4600000,2,719464367,20362993225880000⟩,
    ⟨0,4600000,3,156724514,20362993225880000⟩,
    ⟨0,4800000,2,225574984,21291750043480000⟩,
    ⟨0,5000000,2,85438288,22220506861080000⟩,
    ⟨0,5000000,3,579659187,22220506861080000⟩,
    ⟨0,5200000,2,429823367,23149263678680000⟩,
    ⟨0,5200000,5,999685694,23149263678680000⟩,
    ⟨0,5200000,8,279356238,23149263678680000⟩,
    ⟨0,5400000,7,111832716,24947000348508192⟩]⟩
def a0_2 : Scheme := ⟨429324667,[
    ⟨0,5400000,0,1072893616,24095347748147286⟩,
    ⟨1,5100000,0,2210195002,17093714262914751⟩,
    ⟨2,5000000,0,289222468,45462882901756598⟩,
    ⟨2,5100000,0,108988327,47495071160716158⟩,
    ⟨3,4900000,0,139932111,43644981546151948⟩,
    ⟨3,5000000,0,17031177,45462882901756598⟩,
    ⟨0,4200000,1,102454207,18505479590680000⟩,
    ⟨0,4400000,4,696660920,19434236408280000⟩,
    ⟨0,4600000,8,515033228,20362993225880000⟩,
    ⟨0,5200000,3,587177225,23149263678680000⟩,
    ⟨0,5400000,2,1450166570,24095347748147286⟩,
    ⟨0,5400000,4,1120538440,24095347748147286⟩,
    ⟨0,5400000,8,486876843,24095347748147286⟩]⟩
def a0_3 : Scheme := ⟨425414186,[
    ⟨0,5400000,0,1265785414,24095347748147286⟩,
    ⟨1,5100000,0,2210194994,17071240477066182⟩,
    ⟨2,5000000,0,269691446,44767984414574048⟩,
    ⟨2,5100000,0,128054341,46685880889139289⟩,
    ⟨3,5000000,0,153550288,44767984414574048⟩,
    ⟨0,4800000,7,327455051,21291750043480000⟩,
    ⟨0,4800000,8,380455586,21291750043480000⟩,
    ⟨0,5200000,1,358826850,23149263678680000⟩,
    ⟨0,5200000,4,503887954,23149263678680000⟩,
    ⟨0,5400000,2,1235837628,24095347748147286⟩,
    ⟨0,5400000,3,80222036,24095347748147286⟩,
    ⟨0,5400000,4,118573928,24095347748147286⟩,
    ⟨0,5400000,5,487745991,24095347748147286⟩,
    ⟨0,5400000,6,505680212,24095347748147286⟩,
    ⟨0,5400000,7,527005637,24095347748147286⟩]⟩
def a0_4 : Scheme := ⟨411309410,[
    ⟨0,5500000,0,1411282105,24519414095268010⟩,
    ⟨1,5200000,0,2158795091,17557262509097421⟩,
    ⟨2,5100000,0,328022518,46067766635380443⟩,
    ⟨2,5200000,0,61829915,48112051446269671⟩,
    ⟨3,5100000,0,149894310,46067766635380443⟩,
    ⟨0,5000000,1,230489246,22036671529785000⟩,
    ⟨0,5200000,1,39948487,22958831329136246⟩,
    ⟨0,5200000,2,149333999,22958831329136246⟩,
    ⟨0,5400000,1,20664672,23967750681001512⟩,
    ⟨0,5400000,2,760964696,23967750681001512⟩,
    ⟨0,5400000,4,1773278146,23967750681001512⟩,
    ⟨0,5400000,8,1217106235,23967750681001512⟩]⟩
def a0_5 : Scheme := ⟨404822945,[
    ⟨0,5500000,0,1790553373,24003376889108413⟩,
    ⟨1,5200000,0,2159139624,17409133461354076⟩,
    ⟨2,5100000,0,281013554,45597317162927382⟩,
    ⟨2,5200000,0,107033440,47582344426374289⟩,
    ⟨3,5100000,0,150780301,45597317162927382⟩,
    ⟨0,5200000,2,59151942,22532983358586482⟩,
    ⟨0,5400000,1,372135056,23490426403117206⟩,
    ⟨0,5400000,2,667508100,23490426403117206⟩,
    ⟨0,5400000,4,1273638983,23490426403117206⟩,
    ⟨0,5600000,1,101558499,25920143944193367⟩,
    ⟨0,5600000,2,467442841,25920143944193367⟩,
    ⟨0,5600000,4,235661231,25920143944193367⟩]⟩
def a0_6 : Scheme := ⟨403292178,[
    ⟨0,5500000,0,1095604420,23637844368954454⟩,
    ⟨1,5200000,0,2162080377,17265957091079405⟩,
    ⟨2,5100000,0,154339101,45157759605731025⟩,
    ⟨2,5200000,0,224682928,47073759692298701⟩,
    ⟨3,4900000,0,29805425,41838622950820814⟩,
    ⟨3,5000000,0,89131557,43422184628459078⟩,
    ⟨3,5100000,0,42947172,45157759605731025⟩,
    ⟨0,5000000,2,603887431,21311699557995000⟩,
    ⟨0,5200000,6,724126679,22202470699395000⟩,
    ⟨0,5400000,2,282515671,23144076402642267⟩,
    ⟨0,5400000,6,812206625,23144076402642267⟩,
    ⟨0,5400000,8,105821909,23144076402642267⟩,
    ⟨0,5600000,1,198412013,24692944419673479⟩,
    ⟨0,5600000,2,852378165,24692944419673479⟩,
    ⟨0,5600000,4,260513368,24692944419673479⟩,
    ⟨0,5600000,6,369352228,24692944419673479⟩,
    ⟨0,5600000,8,317457594,24692944419673479⟩]⟩
def a0_7 : Scheme := ⟨401713874,[
    ⟨0,5600000,0,777312862,23849322610369018⟩,
    ⟨1,5200000,0,2175132332,17135020711309424⟩,
    ⟨2,5200000,0,348452086,46663473395185969⟩,
    ⟨3,5000000,0,136439332,43103309390026693⟩,
    ⟨3,5100000,0,58715968,44796063634494372⟩,
    ⟨0,4600000,4,75222303,19294309633620000⟩,
    ⟨0,4800000,1,11971338,20174323756020000⟩,
    ⟨0,4800000,2,432257142,20174323756020000⟩,
    ⟨0,5000000,2,434366833,21054337878420000⟩,
    ⟨0,5000000,4,162296257,21054337878420000⟩,
    ⟨0,5200000,2,346786054,21938401237943813⟩,
    ⟨0,5400000,6,248972731,22862170126297467⟩,
    ⟨0,5600000,1,247489649,23849322610369018⟩,
    ⟨0,5600000,2,464199818,23849322610369018⟩,
    ⟨0,5600000,4,16812022,23849322610369018⟩,
    ⟨0,5600000,6,2067925394,23849322610369018⟩,
    ⟨0,5600000,8,553517115,23849322610369018⟩]⟩
def a0_8 : Scheme := ⟨393675973,[
    ⟨0,5600000,0,894231425,23596314807399761⟩,
    ⟨1,5200000,0,641541627,17017141040412487⟩,
    ⟨1,5300000,0,1498871587,18107775224269654⟩,
    ⟨2,5200000,0,164263211,46656735320216714⟩,
    ⟨2,5300000,0,179723232,48727117636421553⟩,
    ⟨3,5100000,0,192262570,44791446235181247⟩,
    ⟨0,4800000,2,82095222,19971642859000000⟩,
    ⟨0,5200000,1,40127939,21714235177670929⟩,
    ⟨0,5200000,2,800919465,21714235177670929⟩,
    ⟨0,5400000,1,148526220,22622076920353362⟩,
    ⟨0,5400000,8,251538878,22622076920353362⟩,
    ⟨0,5600000,1,45360584,23596314807399761⟩,
    ⟨0,5600000,2,784324475,23596314807399761⟩,
    ⟨0,5600000,4,103433504,23596314807399761⟩,
    ⟨0,5600000,6,2297351897,23596314807399761⟩,
    ⟨0,5600000,8,251538878,23596314807399761⟩]⟩
def a0_9 : Scheme := ⟨388813680,[
    ⟨0,5600000,0,844001526,23346748220921817⟩,
    ⟨1,5300000,0,2122401057,17315825888580476⟩,
    ⟨2,5200000,0,118458050,46198207586257189⟩,
    ⟨2,5300000,0,231581207,48205063416693003⟩,
    ⟨3,5100000,0,174669142,44385537835357247⟩,
    ⟨3,5200000,0,8364277,46198207586257189⟩,
    ⟨0,5000000,2,668935953,20623803842895000⟩,
    ⟨0,5200000,1,53928398,21485822812295000⟩,
    ⟨0,5200000,2,219896747,21485822812295000⟩,
    ⟨0,5400000,6,158298936,22381877417665601⟩,
    ⟨0,5400000,8,245187088,22381877417665601⟩,
    ⟨0,5600000,1,163672749,23346748220921817⟩,
    ⟨0,5600000,2,739360332,23346748220921817⟩,
    ⟨0,5600000,4,434039510,23346748220921817⟩,
    ⟨0,5600000,6,2028915217,23346748220921817⟩,
    ⟨0,5600000,8,245187088,23346748220921817⟩]⟩
def a0_10 : Scheme := ⟨388283488,[
    ⟨0,5600000,0,753324462,23149611545790150⟩,
    ⟨1,5300000,0,2120170738,17218072862841839⟩,
    ⟨2,5200000,0,111369756,45965335453266380⟩,
    ⟨2,5300000,0,243118861,47937617940700811⟩,
    ⟨3,5000000,0,47626564,42553584006438079⟩,
    ⟨3,5100000,0,116752139,44180768979447098⟩,
    ⟨3,5200000,0,13790669,45965335453266380⟩,
    ⟨0,4800000,2,57915915,19589247742610000⟩,
    ⟨0,5200000,1,56697718,21298252242288847⟩,
    ⟨0,5200000,2,894848147,21298252242288847⟩,
    ⟨0,5400000,1,116285512,22190861354161395⟩,
    ⟨0,5400000,2,349876701,22190861354161395⟩,
    ⟨0,5400000,6,227476372,22190861354161395⟩,
    ⟨0,5400000,8,252641733,22190861354161395⟩,
    ⟨0,5600000,1,48294302,23149611545790150⟩,
    ⟨0,5600000,2,244413397,23149611545790150⟩,
    ⟨0,5600000,4,443828832,23149611545790150⟩,
    ⟨0,5600000,6,2242120632,23149611545790150⟩,
    ⟨0,5600000,8,230644742,23149611545790150⟩]⟩
def a0_11 : Scheme := ⟨387350003,[
    ⟨0,5600000,0,626008461,22963988230702299⟩,
    ⟨1,5300000,0,2127690903,17125046580358913⟩,
    ⟨2,5200000,0,24915786,45801256296381444⟩,
    ⟨2,5300000,0,312062480,47750361998603162⟩,
    ⟨3,5100000,0,177310182,44036484133491832⟩,
    ⟨3,5200000,0,19380532,45801256296381444⟩,
    ⟨0,5200000,2,650654329,21123147790522683⟩,
    ⟨0,5400000,2,71590797,22011649082835481⟩,
    ⟨0,5400000,3,248792685,22011649082835481⟩,
    ⟨0,5400000,6,619518609,22011649082835481⟩,
    ⟨0,5600000,2,856979929,22963988230702299⟩,
    ⟨0,5600000,3,501038061,22963988230702299⟩,
    ⟨0,5600000,4,1406221234,22963988230702299⟩,
    ⟨0,5600000,6,509933273,22963988230702299⟩,
    ⟨0,5600000,8,545330771,22963988230702299⟩]⟩
def a0_12 : Scheme := ⟨393394220,[
    ⟨0,5600000,0,521197378,22795551963510377⟩,
    ⟨1,5300000,0,1835824317,17038006934841785⟩,
    ⟨2,5300000,0,336610184,47648799716468915⟩,
    ⟨3,5100000,0,196899877,43959559336880057⟩,
    ⟨0,4200000,2,185724520,16756542344360000⟩,
    ⟨0,5200000,2,802567600,20964763671192183⟩,
    ⟨0,5200000,3,222401684,20964763671192183⟩,
    ⟨0,5400000,3,129766132,21849822791703845⟩,
    ⟨0,5400000,8,316413838,21849822791703845⟩,
    ⟨0,5600000,2,444835046,22795551963510377⟩,
    ⟨0,5600000,3,217415099,22795551963510377⟩,
    ⟨0,5600000,6,2403546216,22795551963510377⟩,
    ⟨0,5600000,7,702787219,22795551963510377⟩,
    ⟨0,5600000,8,421885118,22795551963510377⟩]⟩
def a0_13 : Scheme := ⟨393161654,[
    ⟨0,5600000,0,536431413,22643771734952666⟩,
    ⟨1,5300000,0,1824332635,16959837482569933⟩,
    ⟨2,5300000,0,340657140,47552263835579300⟩,
    ⟨3,5100000,0,191748363,43887276644780449⟩,
    ⟨0,5000000,2,877500085,19984444335075000⟩,
    ⟨0,5400000,2,324647805,21703777113889455⟩,
    ⟨0,5400000,3,626142473,21703777113889455⟩,
    ⟨0,5400000,8,209918870,21703777113889455⟩,
    ⟨0,5600000,2,288302800,22643771734952666⟩,
    ⟨0,5600000,4,33147337,22643771734952666⟩,
    ⟨0,5600000,6,2458615335,22643771734952666⟩,
    ⟨0,5600000,7,563513244,22643771734952666⟩,
    ⟨0,5600000,8,419837740,22643771734952666⟩]⟩
def a0_14 : Scheme := ⟨391857807,[
    ⟨0,5600000,0,530537432,22485162884186537⟩,
    ⟨1,5300000,0,1818249075,16869823188949310⟩,
    ⟨2,5300000,0,346304786,47342602958733686⟩,
    ⟨3,5100000,0,184559274,43718585921712807⟩,
    ⟨0,5200000,2,1024025526,20674686570650517⟩,
    ⟨0,5400000,1,12262012,21550194824723532⟩,
    ⟨0,5400000,6,399654509,21550194824723532⟩,
    ⟨0,5400000,8,270424265,21550194824723532⟩,
    ⟨0,5600000,2,392023890,22485162884186537⟩,
    ⟨0,5600000,3,831947237,22485162884186537⟩,
    ⟨0,5600000,6,2541232079,22485162884186537⟩,
    ⟨0,5600000,8,330663963,22485162884186537⟩]⟩
def a0_15 : Scheme := ⟨391632926,[
    ⟨0,5600000,0,429594470,22377979697340351⟩,
    ⟨1,5300000,0,1815393927,16813977327361628⟩,
    ⟨2,5200000,0,7718469,45359314565682909⟩,
    ⟨2,5300000,0,340032224,47246233931215495⟩,
    ⟨3,5100000,0,182942027,43644226147068537⟩,
    ⟨0,5400000,6,1551725610,21446810777498225⟩,
    ⟨0,5400000,8,211695274,21446810777498225⟩,
    ⟨0,5600000,2,1530793569,22377979697340351⟩,
    ⟨0,5600000,3,710870870,22377979697340351⟩,
    ⟨0,5600000,6,1071673021,22377979697340351⟩,
    ⟨0,5600000,7,520528258,22377979697340351⟩,
    ⟨0,5600000,8,409031545,22377979697340351⟩]⟩
def a0_16 : Scheme := ⟨392198708,[
    ⟨0,5600000,0,464215034,22251716810158640⟩,
    ⟨1,5300000,0,1812502472,16746104311891239⟩,
    ⟨2,5200000,0,280881353,45224987759419699⟩,
    ⟨2,5300000,0,71533246,47094575604857070⟩,
    ⟨3,5100000,0,184907876,43524237913486659⟩,
    ⟨0,5200000,2,392020554,20456039566203982⟩,
    ⟨0,5200000,3,356232211,20456039566203982⟩,
    ⟨0,5400000,2,230351934,21325080316008462⟩,
    ⟨0,5600000,1,114207814,22251716810158640⟩,
    ⟨0,5600000,3,245381432,22251716810158640⟩,
    ⟨0,5600000,6,495965442,22251716810158640⟩,
    ⟨0,5600000,8,4034498954,22251716810158640⟩]⟩
def a0_17 : Scheme := ⟨391961808,[
    ⟨0,5600000,0,395040727,22167105687135733⟩,
    ⟨1,5300000,0,1810957131,16701089666523545⟩,
    ⟨2,5200000,0,270353103,45223986806773775⟩,
    ⟨2,5300000,0,81246763,47092394783925415⟩,
    ⟨3,5100000,0,185640391,43523134397098419⟩,
    ⟨0,5200000,3,424744563,20376305130780934⟩,
    ⟨0,5400000,2,684637983,21243893324636070⟩,
    ⟨0,5400000,3,227235675,21243893324636070⟩,
    ⟨0,5400000,8,994362680,21243893324636070⟩,
    ⟨0,5600000,3,310168217,22167105687135733⟩,
    ⟨0,5600000,4,506651046,22167105687135733⟩,
    ⟨0,5600000,8,2864088403,22167105687135733⟩]⟩
def a0_18 : Scheme := ⟨391770196,[
    ⟨0,5600000,0,336724863,22080004632929284⟩,
    ⟨1,5300000,0,1808310509,16656380064391171⟩,
    ⟨2,5200000,0,262809626,45136311181377868⟩,
    ⟨2,5300000,0,88323329,46993012672733699⟩,
    ⟨3,5100000,0,186016505,43446317252694213⟩,
    ⟨0,5000000,2,598448789,19474514675055000⟩,
    ⟨0,5200000,1,131723332,20292782377000048⟩,
    ⟨0,5400000,3,158898502,21159258671025264⟩,
    ⟨0,5600000,3,475717441,22080004632929284⟩,
    ⟨0,5600000,6,565863070,22080004632929284⟩,
    ⟨0,5600000,8,4194220822,22080004632929284⟩]⟩
def a0_19 : Scheme := ⟨390447361,[
    ⟨0,5600000,0,410793733,22031707637401368⟩,
    ⟨1,5300000,0,1807583917,16630684136611835⟩,
    ⟨2,5300000,0,346990889,46991975176002185⟩,
    ⟨3,5100000,0,183685909,43445307451619562⟩,
    ⟨0,4800000,6,110620400,18618331604285000⟩,
    ⟨0,5200000,2,75128630,20247558031871599⟩,
    ⟨0,5200000,3,317929503,20247558031871599⟩,
    ⟨0,5400000,2,25935435,21112592602592145⟩,
    ⟨0,5400000,3,385256111,21112592602592145⟩,
    ⟨0,5400000,8,2728425830,21112592602592145⟩,
    ⟨0,5600000,1,77149316,22031707637401368⟩,
    ⟨0,5600000,2,517027635,22031707637401368⟩,
    ⟨0,5600000,3,90282798,22031707637401368⟩,
    ⟨0,5600000,6,406874222,22031707637401368⟩,
    ⟨0,5600000,8,1224376662,22031707637401368⟩]⟩
def a0_20 : Scheme := ⟨390203061,[
    ⟨0,5600000,0,374891087,21979216595184695⟩,
    ⟨1,5300000,0,1806556842,16603356094704756⟩,
    ⟨2,5300000,0,347526370,46888010211951821⟩,
    ⟨3,5100000,0,132266583,43364340443362959⟩,
    ⟨3,5200000,0,49557748,45043704368349963⟩,
    ⟨0,5000000,2,617991219,19378640706810000⟩,
    ⟨0,5000000,8,126432119,19378640706810000⟩,
    ⟨0,5200000,3,45990520,20197367234296247⟩,
    ⟨0,5400000,6,1496005812,21060531504516816⟩,
    ⟨0,5400000,8,406545097,21060531504516816⟩,
    ⟨0,5600000,2,560057711,21979216595184695⟩,
    ⟨0,5600000,3,702047915,21979216595184695⟩,
    ⟨0,5600000,7,712250956,21979216595184695⟩,
    ⟨0,5600000,8,1362602972,21979216595184695⟩]⟩
def a0_21 : Scheme := ⟨389638442,[
    ⟨0,5600000,0,384998493,21930334971045865⟩,
    ⟨1,5300000,0,1806382488,16577299728812574⟩,
    ⟨2,5300000,0,218326549,46886605105158646⟩,
    ⟨2,5400000,0,125639913,48927120900888777⟩,
    ⟨3,5100000,0,183901003,43363695199040550⟩,
    ⟨0,5000000,2,634912471,19333400182635000⟩,
    ⟨0,5200000,3,321340980,20151076960074859⟩,
    ⟨0,5400000,3,382178647,21013211880337050⟩,
    ⟨0,5600000,3,324536443,21930334971045865⟩,
    ⟨0,5600000,6,984258915,21930334971045865⟩,
    ⟨0,5600000,8,3361388511,21930334971045865⟩]⟩
def a0_22 : Scheme := ⟨388477429,[
    ⟨0,5600000,0,412121784,21878816778358151⟩,
    ⟨1,5300000,0,1806012368,16549894528089666⟩,
    ⟨2,5300000,0,26487919,46885766593355856⟩,
    ⟨2,5400000,0,313959921,48925328654401578⟩,
    ⟨3,5100000,0,108965282,43363144224120564⟩,
    ⟨3,5200000,0,72246383,45042922181299973⟩,
    ⟨0,5000000,2,476149442,19286362010520000⟩,
    ⟨0,5400000,3,703948108,20964035755266060⟩,
    ⟨0,5400000,6,1576287882,20964035755266060⟩,
    ⟨0,5400000,8,1100129876,20964035755266060⟩,
    ⟨0,5600000,2,658433201,21878816778358151⟩,
    ⟨0,5600000,3,327190509,21878816778358151⟩,
    ⟨0,5600000,6,716134933,21878816778358151⟩,
    ⟨0,5600000,8,387517075,21878816778358151⟩]⟩
def a0_23 : Scheme := ⟨387992256,[
    ⟨0,5600000,0,349730756,21822505661790638⟩,
    ⟨1,5300000,0,1804799473,16522976265400161⟩,
    ⟨2,5400000,0,341096101,48803291075118042⟩,
    ⟨3,5200000,0,177104780,44949293967242765⟩,
    ⟨0,4800000,2,6516446,18430291964840000⟩,
    ⟨0,5000000,2,769468604,19234230545640000⟩,
    ⟨0,5200000,2,159908706,20049482280777012⟩,
    ⟨0,5200000,3,323092368,20049482280777012⟩,
    ⟨0,5400000,3,394916459,20911908704629929⟩,
    ⟨0,5600000,2,81334944,21822505661790638⟩,
    ⟨0,5600000,3,89975331,21822505661790638⟩,
    ⟨0,5600000,6,1108435844,21822505661790638⟩,
    ⟨0,5600000,7,567439385,21822505661790638⟩,
    ⟨0,5600000,8,2573640109,21822505661790638⟩]⟩
def a0_24 : Scheme := ⟨387880370,[
    ⟨0,5600000,0,302434519,21770398782713672⟩,
    ⟨1,5300000,0,1803893335,16496425991582438⟩,
    ⟨2,5400000,0,341012172,48801495049694910⟩,
    ⟨3,5200000,0,177211503,44948609906089596⟩,
    ⟨0,5000000,2,740861369,19187491991085000⟩,
    ⟨0,5200000,3,338124095,20001315308991990⟩,
    ⟨0,5400000,2,171347758,20862679092180354⟩,
    ⟨0,5600000,2,466555181,21770398782713672⟩,
    ⟨0,5600000,3,515472070,21770398782713672⟩,
    ⟨0,5600000,6,2326363079,21770398782713672⟩,
    ⟨0,5600000,7,533968362,21770398782713672⟩,
    ⟨0,5600000,8,1075825271,21770398782713672⟩]⟩
def a0_25 : Scheme := ⟨387768616,[
    ⟨0,5600000,0,275794873,21717894115961162⟩,
    ⟨1,5300000,0,1802968628,16469852984790309⟩,
    ⟨2,5400000,0,340928461,48799608354281502⟩,
    ⟨3,5200000,0,177317950,44948246023026719⟩,
    ⟨0,5200000,3,292856292,19952481355464171⟩,
    ⟨0,5400000,2,789559929,20812664494910718⟩,
    ⟨0,5400000,3,472483374,20812664494910718⟩,
    ⟨0,5600000,3,341084942,21717894115961162⟩,
    ⟨0,5600000,6,1383729679,21717894115961162⟩,
    ⟨0,5600000,8,2934770607,21717894115961162⟩]⟩
def a0_26 : Scheme := ⟨389635857,[
    ⟨0,5600000,0,974629246,21659614537509975⟩,
    ⟨1,5300000,0,1801333912,16442441556696345⟩,
    ⟨2,5300000,0,346352836,46672647490744814⟩,
    ⟨3,5100000,0,184498110,43196071025580834⟩,
    ⟨0,4200000,2,18240462,15896463261310000⟩,
    ⟨0,5000000,2,46291394,19087723138110000⟩,
    ⟨0,5000000,3,29508197,19087723138110000⟩,
    ⟨0,5200000,2,115974938,19895632475125764⟩,
    ⟨0,5200000,3,273129277,19895632475125764⟩,
    ⟨0,5400000,1,94937370,20755023952428231⟩,
    ⟨0,5400000,8,173919034,20755023952428231⟩,
    ⟨0,5600000,1,78992371,21659614537509975⟩,
    ⟨0,5600000,2,603242506,21659614537509975⟩,
    ⟨0,5600000,3,47828854,21659614537509975⟩,
    ⟨0,5600000,4,2124203066,21659614537509975⟩,
    ⟨0,5600000,6,644217431,21659614537509975⟩,
    ⟨0,5600000,8,324806269,21659614537509975⟩]⟩
def a0_27 : Scheme := ⟨389509977,[
    ⟨0,5600000,0,948924224,21605009471396455⟩,
    ⟨1,5300000,0,1800385908,16414171379431420⟩,
    ⟨2,5300000,0,346247731,46671463490199068⟩,
    ⟨3,5100000,0,184631901,43195598691644646⟩,
    ⟨0,4400000,2,9022501,16650779930595000⟩,
    ⟨0,5000000,1,45794916,19037988522795000⟩,
    ⟨0,5200000,3,144259607,19844530617293986⟩,
    ⟨0,5400000,1,45188845,20701482971538954⟩,
    ⟨0,5400000,2,199571864,20701482971538954⟩,
    ⟨0,5400000,3,190966463,20701482971538954⟩,
    ⟨0,5600000,1,95936670,21605009471396455⟩,
    ⟨0,5600000,2,638976311,21605009471396455⟩,
    ⟨0,5600000,4,2112596522,21605009471396455⟩,
    ⟨0,5600000,6,700768944,21605009471396455⟩,
    ⟨0,5600000,8,439628050,21605009471396455⟩]⟩
def a0_28 : Scheme := ⟨389458856,[
    ⟨0,5600000,0,920326682,21551661574623124⟩,
    ⟨1,5300000,0,1797144078,16386982407658322⟩,
    ⟨2,5300000,0,346136082,46670344304131813⟩,
    ⟨3,5100000,0,184774024,43195115259442542⟩,
    ⟨0,5000000,8,104589252,18989452325085000⟩,
    ⟨0,5200000,1,48538177,19794043927386078⟩,
    ⟨0,5400000,3,351295145,20649332894929452⟩,
    ⟨0,5400000,4,77230372,20649332894929452⟩,
    ⟨0,5400000,8,523448377,20649332894929452⟩,
    ⟨0,5600000,1,141456579,21551661574623124⟩,
    ⟨0,5600000,2,722676675,21551661574623124⟩,
    ⟨0,5600000,4,2049787249,21551661574623124⟩,
    ⟨0,5600000,6,322946519,21551661574623124⟩,
    ⟨0,5600000,8,335605997,21551661574623124⟩]⟩
def a0_29 : Scheme := ⟨388851381,[
    ⟨0,5600000,0,901773662,21483328985930104⟩,
    ⟨1,5300000,0,1796405201,16353423990077695⟩,
    ⟨2,5300000,0,348393902,46560182265928946⟩,
    ⟨3,5200000,0,177669731,44756563551578333⟩,
    ⟨0,5000000,8,79333164,18926235426780000⟩,
    ⟨0,5200000,1,33851763,19728930819935874⟩,
    ⟨0,5200000,3,102447696,19728930819935874⟩,
    ⟨0,5200000,6,129741405,19728930819935874⟩,
    ⟨0,5400000,1,149347863,20582221919184744⟩,
    ⟨0,5400000,8,394630627,20582221919184744⟩,
    ⟨0,5600000,2,777224100,21483328985930104⟩,
    ⟨0,5600000,3,323260847,21483328985930104⟩,
    ⟨0,5600000,4,2111553226,21483328985930104⟩,
    ⟨0,5600000,6,301097105,21483328985930104⟩,
    ⟨0,5600000,8,302860836,21483328985930104⟩]⟩
def a0_30 : Scheme := ⟨388651475,[
    ⟨0,5600000,0,867792235,21384116848991599⟩,
    ⟨1,5300000,0,1793937874,16303347479676473⟩,
    ⟨2,5300000,0,348289402,46558336686119182⟩,
    ⟨3,5200000,0,177799661,44755159311532488⟩,
    ⟨0,5400000,1,83892653,20485463330490660⟩,
    ⟨0,5400000,3,438300111,20485463330490660⟩,
    ⟨0,5400000,8,268288897,20485463330490660⟩,
    ⟨0,5600000,2,895265508,21384116848991599⟩,
    ⟨0,5600000,3,297963486,21384116848991599⟩,
    ⟨0,5600000,4,1756765105,21384116848991599⟩,
    ⟨0,5600000,6,218242294,21384116848991599⟩,
    ⟨0,5600000,8,809888388,21384116848991599⟩]⟩
def a0_31 : Scheme := ⟨386882492,[
    ⟨0,5600000,0,840690842,21277134143689581⟩,
    ⟨1,5300000,0,1792967673,16252953154322780⟩,
    ⟨2,5400000,0,340243896,48417887912318847⟩,
    ⟨3,5200000,0,178188436,44653571023179429⟩,
    ⟨0,5200000,3,263688825,19533492140240449⟩,
    ⟨0,5400000,2,68056761,20382234796048092⟩,
    ⟨0,5400000,3,272337742,20382234796048092⟩,
    ⟨0,5400000,6,179794681,20382234796048092⟩,
    ⟨0,5600000,1,157717847,21277134143689581⟩,
    ⟨0,5600000,2,783469645,21277134143689581⟩,
    ⟨0,5600000,4,2091037977,21277134143689581⟩,
    ⟨0,5600000,6,500456922,21277134143689581⟩,
    ⟨0,5600000,8,505220202,21277134143689581⟩]⟩
def a0_32 : Scheme := ⟨386751641,[
    ⟨0,5600000,0,788820228,21167043063486662⟩,
    ⟨1,5300000,0,1787631454,16201748514633590⟩,
    ⟨2,5400000,0,340065209,48287775095739471⟩,
    ⟨3,5200000,0,178415652,44554127661531157⟩,
    ⟨0,5400000,2,34787926,20276581236641376⟩,
    ⟨0,5400000,4,483350037,20276581236641376⟩,
    ⟨0,5400000,6,299620769,20276581236641376⟩,
    ⟨0,5600000,1,153997075,21167043063486662⟩,
    ⟨0,5600000,2,850348018,21167043063486662⟩,
    ⟨0,5600000,3,596329547,21167043063486662⟩,
    ⟨0,5600000,4,1623731161,21167043063486662⟩,
    ⟨0,5600000,6,392550850,21167043063486662⟩,
    ⟨0,5600000,8,480416719,21167043063486662⟩]⟩
def a0_33 : Scheme := ⟨386565169,[
    ⟨0,5700000,0,659663452,21666980475019407⟩,
    ⟨1,5300000,0,1784073029,16149855385523074⟩,
    ⟨2,5400000,0,339891707,48284502624091188⟩,
    ⟨3,5200000,0,178636276,44552681044084357⟩,
    ⟨0,5000000,3,131537894,18536972805780000⟩,
    ⟨0,5200000,3,224295376,19331509526347110⟩,
    ⟨0,5200000,6,141510659,19331509526347110⟩,
    ⟨0,5200000,8,118488710,19331509526347110⟩,
    ⟨0,5400000,1,128735606,20173800812358528⟩,
    ⟨0,5400000,2,4515697,20173800812358528⟩,
    ⟨0,5400000,3,72780870,20173800812358528⟩,
    ⟨0,5400000,8,128654102,20173800812358528⟩,
    ⟨0,5600000,2,861215527,21059744163893175⟩,
    ⟨0,5600000,3,319636378,21059744163893175⟩,
    ⟨0,5600000,4,2107413491,21059744163893175⟩,
    ⟨0,5600000,6,504476950,21059744163893175⟩,
    ⟨0,5600000,8,385967501,21059744163893175⟩]⟩
def a0_34 : Scheme := ⟨386471440,[
    ⟨0,5700000,0,588982124,21477229656496335⟩,
    ⟨1,5300000,0,1780262399,16114312876788311⟩,
    ⟨2,5400000,0,339728844,48150438354693045⟩,
    ⟨3,5200000,0,178843371,44447839877404229⟩,
    ⟨0,5200000,6,146273134,19257234670335461⟩,
    ⟨0,5400000,1,35706575,20100027075873921⟩,
    ⟨0,5400000,4,672251677,20100027075873921⟩,
    ⟨0,5600000,2,763883321,20979568292562269⟩,
    ⟨0,5600000,3,1083842972,20979568292562269⟩,
    ⟨0,5600000,4,1406678300,20979568292562269⟩,
    ⟨0,5600000,6,576872085,20979568292562269⟩,
    ⟨0,5600000,8,578136052,20979568292562269⟩]⟩
def a0_35 : Scheme := ⟨386319257,[
    ⟨0,5700000,0,556405465,21362239739567727⟩,
    ⟨1,5300000,0,1779288920,16079839397941905⟩,
    ⟨2,5400000,0,339641039,48148351698930984⟩,
    ⟨3,5200000,0,178955023,44446932259489331⟩,
    ⟨0,4200000,2,54616296,15324516893460000⟩,
    ⟨0,4600000,4,44469781,16862736907860000⟩,
    ⟨0,5000000,4,128336855,18400956922260000⟩,
    ⟨0,5400000,3,854291310,20030841455175246⟩,
    ⟨0,5600000,2,1090474136,20904717790630100⟩,
    ⟨0,5600000,3,363527028,20904717790630100⟩,
    ⟨0,5600000,4,1480982349,20904717790630100⟩,
    ⟨0,5600000,6,765701770,20904717790630100⟩,
    ⟨0,5600000,8,542400325,20904717790630100⟩]⟩
def a0_36 : Scheme := ⟨386224986,[
    ⟨0,5700000,0,536510653,21288140076086217⟩,
    ⟨1,5300000,0,1775281509,16043675344897328⟩,
    ⟨2,5400000,0,339539228,48146443053243174⟩,
    ⟨3,5200000,0,179084484,44446615694399698⟩,
    ⟨0,4800000,4,244217331,17565284214240000⟩,
    ⟨0,5200000,3,305872699,19122024531452073⟩,
    ⟨0,5400000,1,121910398,19956653335796115⟩,
    ⟨0,5400000,3,202482407,19956653335796115⟩,
    ⟨0,5600000,2,956617808,20831510592476238⟩,
    ⟨0,5600000,3,366323656,20831510592476238⟩,
    ⟨0,5600000,4,1890352617,20831510592476238⟩,
    ⟨0,5600000,6,768058388,20831510592476238⟩,
    ⟨0,5600000,8,503052507,20831510592476238⟩]⟩
def a0_37 : Scheme := ⟨386132117,[
    ⟨0,5700000,0,456965035,21203633288497869⟩,
    ⟨1,5300000,0,1771174071,16006370928945362⟩,
    ⟨2,5400000,0,339375256,48008438921507409⟩,
    ⟨3,5200000,0,179292990,44339014389111190⟩,
    ⟨0,5200000,3,527899120,19039144355187616⟩,
    ⟨0,5200000,8,490056383,19039144355187616⟩,
    ⟨0,5400000,1,97728169,19875738805499616⟩,
    ⟨0,5400000,3,102956986,19875738805499616⟩,
    ⟨0,5400000,4,98759424,19875738805499616⟩,
    ⟨0,5600000,2,845489918,20749124320828528⟩,
    ⟨0,5600000,3,375671584,20749124320828528⟩,
    ⟨0,5600000,4,2009191227,20749124320828528⟩,
    ⟨0,5600000,6,389867831,20749124320828528⟩,
    ⟨0,5600000,8,572565817,20749124320828528⟩]⟩
def a0_38 : Scheme := ⟨385974854,[
    ⟨0,5700000,0,404689666,21135484410385683⟩,
    ⟨1,5300000,0,1770116073,15970960315862208⟩,
    ⟨2,5400000,0,339285979,48005952200436468⟩,
    ⟨3,5200000,0,179406513,44338273665076237⟩,
    ⟨0,5600000,2,277268977,20672031928692821⟩,
    ⟨0,5600000,4,1780564016,20672031928692821⟩,
    ⟨0,5600000,5,2190359722,20672031928692821⟩,
    ⟨0,5600000,6,769715295,20672031928692821⟩,
    ⟨0,5600000,8,590015753,20672031928692821⟩]⟩
def a0_39 : Scheme := ⟨385822536,[
    ⟨0,5700000,0,334989163,21059672440720977⟩,
    ⟨1,5300000,0,1765729472,15933287999867392⟩,
    ⟨2,5400000,0,339482090,47868177498038712⟩,
    ⟨3,5200000,0,153629769,44230090152860308⟩,
    ⟨3,5300000,0,24947204,45963834928659626⟩,
    ⟨0,4800000,4,244552274,17347812166825000⟩,
    ⟨0,5200000,1,70143364,18890205989897522⟩,
    ⟨0,5400000,4,383857615,19717464910423446⟩,
    ⟨0,5600000,2,145996045,20586039901486243⟩,
    ⟨0,5600000,4,1457387797,20586039901486243⟩,
    ⟨0,5600000,5,1964697108,20586039901486243⟩,
    ⟨0,5600000,6,576655742,20586039901486243⟩,
    ⟨0,5600000,8,898210702,20586039901486243⟩]⟩
def a0_40 : Scheme := ⟨385791162,[
    ⟨0,5700000,0,261374350,20986397267201604⟩,
    ⟨1,5300000,0,1761449441,15895909220007641⟩,
    ⟨2,5400000,0,338925891,47866174744789935⟩,
    ⟨3,5200000,0,179864397,44229838429174941⟩,
    ⟨0,4200000,2,12694816,15015824570995000⟩,
    ⟨0,5200000,8,624877149,18813517669308630⟩,
    ⟨0,5400000,4,815983340,19641535270046844⟩,
    ⟨0,5600000,4,1094796699,20507093882075493⟩,
    ⟨0,5600000,5,2339445200,20507093882075493⟩,
    ⟨0,5600000,6,346302815,20507093882075493⟩,
    ⟨0,5600000,8,650061147,20507093882075493⟩]⟩
def a0_41 : Scheme := ⟨385634794,[
    ⟨0,5700000,0,117451357,20915515897637064⟩,
    ⟨1,5300000,0,1760521339,15859479487144424⟩,
    ⟨2,5400000,0,338389357,47864186749524996⟩,
    ⟨3,5200000,0,180546649,44228895970249249⟩,
    ⟨0,5600000,2,83774085,20427679808502071⟩,
    ⟨0,5600000,4,2027136349,20427679808502071⟩,
    ⟨0,5600000,5,2430158112,20427679808502071⟩,
    ⟨0,5600000,6,864382193,20427679808502071⟩,
    ⟨0,5600000,8,755895964,20427679808502071⟩]⟩
def a0_42 : Scheme := ⟨384557924,[
    ⟨0,5700000,0,106543873,20835256388891295⟩,
    ⟨1,5300000,0,1757270634,15819505289245438⟩,
    ⟨2,5400000,0,117977341,47719046881515372⟩,
    ⟨2,5500000,0,215024135,49805897292476417⟩,
    ⟨3,5200000,0,181321767,44114660335959246⟩,
    ⟨0,4800000,4,233248439,17129832005125000⟩,
    ⟨0,5000000,3,123935878,17877885528811831⟩,
    ⟨0,5400000,3,922955314,19478388829269933⟩,
    ⟨0,5400000,4,758673954,19478388829269933⟩,
    ⟨0,5400000,8,111714622,19478388829269933⟩,
    ⟨0,5600000,2,1041160854,20336245534803132⟩,
    ⟨0,5600000,3,413807924,20336245534803132⟩,
    ⟨0,5600000,4,1086024266,20336245534803132⟩,
    ⟨0,5600000,6,865634032,20336245534803132⟩,
    ⟨0,5600000,8,623831013,20336245534803132⟩]⟩
def a0_43 : Scheme := ⟨383324114,[
    ⟨0,5700000,0,22806051,20758846164622707⟩,
    ⟨1,5300000,0,1777978854,15782258902037365⟩,
    ⟨2,5500000,0,331175326,49802534729337723⟩,
    ⟨3,5200000,0,180361731,44113839583615109⟩,
    ⟨0,5200000,4,685472957,18578508140832520⟩,
    ⟨0,5600000,2,6777333,20253492000433969⟩,
    ⟨0,5600000,4,1419130631,20253492000433969⟩,
    ⟨0,5600000,5,2517519287,20253492000433969⟩,
    ⟨0,5600000,6,845893411,20253492000433969⟩,
    ⟨0,5600000,8,847996104,20253492000433969⟩]⟩
def a0_44 : Scheme := ⟨384922710,[
    ⟨0,5700000,0,214379469,20675003677378245⟩,
    ⟨1,5300000,0,1745354602,15738781476069897⟩,
    ⟨2,5400000,0,341110501,47568331090272069⟩,
    ⟨3,5300000,0,173061777,45700784159533206⟩,
    ⟨0,5000000,4,108773238,17709261899456787⟩,
    ⟨0,5000000,5,218435866,17709261899456787⟩,
    ⟨0,5200000,5,758407179,18483870425184453⟩,
    ⟨0,5400000,3,430932218,19305847113875802⟩,
    ⟨0,5600000,2,783674487,20157479968567326⟩,
    ⟨0,5600000,3,407251453,20157479968567326⟩,
    ⟨0,5600000,4,1218109073,20157479968567326⟩,
    ⟨0,5600000,6,1074028955,20157479968567326⟩,
    ⟨0,5600000,8,873860600,20157479968567326⟩]⟩
def a0_45 : Scheme := ⟨384743092,[
    ⟨0,5700000,0,77818409,20599559419863996⟩,
    ⟨1,5300000,0,1744623527,15704119328785693⟩,
    ⟨2,5400000,0,340999602,47566515940157907⟩,
    ⟨3,5300000,0,173199590,45699846508758762⟩,
    ⟨0,4800000,4,56964386,16895846319100000⟩,
    ⟨0,5000000,5,234313400,17634447753312474⟩,
    ⟨0,5200000,5,779772640,18407474075164649⟩,
    ⟨0,5400000,1,146245222,19225097492078142⟩,
    ⟨0,5400000,3,7986813,19225097492078142⟩,
    ⟨0,5400000,6,995917468,19225097492078142⟩,
    ⟨0,5400000,8,117313512,19225097492078142⟩,
    ⟨0,5600000,2,797275518,20074749197892516⟩,
    ⟨0,5600000,3,421519397,20074749197892516⟩,
    ⟨0,5600000,4,449991165,20074749197892516⟩,
    ⟨0,5600000,6,1260966858,20074749197892516⟩,
    ⟨0,5600000,8,860812586,20074749197892516⟩]⟩
def a0_46 : Scheme := ⟨376768489,[
    ⟨0,5700000,0,261897112,20500383680366382⟩,
    ⟨1,5400000,0,1707458237,16953341609326044⟩,
    ⟨2,5400000,0,340011961,47563919345579490⟩,
    ⟨3,5300000,0,174426921,45699046399146071⟩,
    ⟨0,5200000,5,684412754,18306620111688846⟩,
    ⟨0,5400000,1,3602981,19116391808016090⟩,
    ⟨0,5600000,2,62386036,19967391574221811⟩,
    ⟨0,5600000,4,1370201734,19967391574221811⟩,
    ⟨0,5600000,5,1640129145,19967391574221811⟩,
    ⟨0,5600000,6,1061848227,19967391574221811⟩,
    ⟨0,5600000,8,978892355,19967391574221811⟩]⟩
def a0_47 : Scheme := ⟨375151171,[
    ⟨0,5700000,0,227652386,20386934949202194⟩,
    ⟨1,5400000,0,1705467721,16722963977421858⟩,
    ⟨2,5400000,0,13359401,47409253080934482⟩,
    ⟨2,5500000,0,319255486,49448065644284219⟩,
    ⟨3,5300000,0,174802842,45562420296480327⟩,
    ⟨0,4400000,2,90673494,15233307524055000⟩,
    ⟨0,5000000,2,51811036,17420673163713144⟩,
    ⟨0,5400000,1,9115501,18991928293032033⟩,
    ⟨0,5400000,4,251082982,18991928293032033⟩,
    ⟨0,5400000,6,648183810,18991928293032033⟩,
    ⟨0,5400000,8,169782200,18991928293032033⟩,
    ⟨0,5600000,4,851814393,19840210053363772⟩,
    ⟨0,5600000,5,2321983546,19840210053363772⟩,
    ⟨0,5600000,6,708713828,19840210053363772⟩,
    ⟨0,5600000,8,753739612,19840210053363772⟩]⟩
def a0_48 : Scheme := ⟨375408990,[
    ⟨1,5400000,0,1694095002,16596592469238968⟩,
    ⟨2,5500000,0,333493799,49317380023736160⟩,
    ⟨3,5300000,0,173317431,45464269177714555⟩,
    ⟨0,5200000,3,207402925,18043211146514314⟩,
    ⟨0,5200000,5,640446568,18043211146514314⟩,
    ⟨0,5400000,1,67647461,18843426347269625⟩,
    ⟨0,5400000,5,260083403,18843426347269625⟩,
    ⟨0,5400000,6,1269649788,18843426347269625⟩,
    ⟨0,5400000,7,218584266,18843426347269625⟩,
    ⟨0,5600000,1,87553046,19692079002826476⟩,
    ⟨0,5600000,2,405499483,19692079002826476⟩,
    ⟨0,5600000,4,1162600739,19692079002826476⟩,
    ⟨0,5600000,6,532429967,19692079002826476⟩,
    ⟨0,5600000,7,352370120,19692079002826476⟩,
    ⟨0,5600000,8,1086346675,19692079002826476⟩]⟩
def a0_49 : Scheme := ⟨375254092,[
    ⟨1,5400000,0,1686784977,16374818577638884⟩,
    ⟨2,5500000,0,334656491,49312984297401510⟩,
    ⟨3,5300000,0,171840457,45462523605737078⟩,
    ⟨0,5000000,1,46009905,17155765034177522⟩,
    ⟨0,5000000,3,56817260,17155765034177522⟩,
    ⟨0,5200000,3,224879779,17916992495972482⟩,
    ⟨0,5200000,5,357953768,17916992495972482⟩,
    ⟨0,5400000,4,643917557,18712920239101634⟩,
    ⟨0,5400000,5,411549967,18712920239101634⟩,
    ⟨0,5400000,6,458168973,18712920239101634⟩,
    ⟨0,5400000,7,565404946,18712920239101634⟩,
    ⟨0,5600000,1,36046796,19557752049135938⟩,
    ⟨0,5600000,2,406695190,19557752049135938⟩,
    ⟨0,5600000,4,844865444,19557752049135938⟩,
    ⟨0,5600000,6,599197965,19557752049135938⟩,
    ⟨0,5600000,7,757097582,19557752049135938⟩,
    ⟨0,5600000,8,860223629,19557752049135938⟩]⟩
def a0_50 : Scheme := ⟨374569182,[
    ⟨0,5700000,0,44080610,19987982741356265⟩,
    ⟨1,5400000,0,1697770312,16062882192042542⟩,
    ⟨2,5500000,0,333712524,49123679924101429⟩,
    ⟨3,5300000,0,173039584,45316702261487800⟩,
    ⟨0,5200000,7,374955794,17753485148205950⟩,
    ⟨0,5400000,1,140984677,18541753610319688⟩,
    ⟨0,5400000,5,597056795,18541753610319688⟩,
    ⟨0,5400000,6,1406965539,18541753610319688⟩,
    ⟨0,5400000,7,219067811,18541753610319688⟩,
    ⟨0,5400000,8,124260261,18541753610319688⟩,
    ⟨0,5600000,2,300448080,19387760381010900⟩,
    ⟨0,5600000,4,676026926,19387760381010900⟩,
    ⟨0,5600000,5,690046971,19387760381010900⟩,
    ⟨0,5600000,6,660941008,19387760381010900⟩,
    ⟨0,5600000,8,882826464,19387760381010900⟩]⟩
def a0_51 : Scheme := ⟨372543700,[
    ⟨1,5400000,0,1711359901,16070507790403488⟩,
    ⟨2,5600000,0,343660259,51242823240202524⟩,
    ⟨3,5400000,0,147559012,47060698275882328⟩,
    ⟨0,5200000,3,262282190,17560425495170663⟩,
    ⟨0,5200000,8,1101176764,17560425495170663⟩,
    ⟨0,5400000,1,89169153,18343832194645542⟩,
    ⟨0,5400000,7,84684897,18343832194645542⟩,
    ⟨0,5400000,8,196129022,18343832194645542⟩,
    ⟨0,5600000,4,1386595678,19189508443914096⟩,
    ⟨0,5600000,5,1445212400,19189508443914096⟩,
    ⟨0,5600000,6,579628631,19189508443914096⟩,
    ⟨0,5600000,8,997778216,19189508443914096⟩]⟩
def a0_52 : Scheme := ⟨370417999,[
    ⟨1,5400000,0,1781034964,15885045483645792⟩,
    ⟨2,5600000,0,349694172,51231429545371383⟩,
    ⟨3,5300000,0,143081086,45255438703913396⟩,
    ⟨0,5000000,6,171263841,16531980856990882⟩,
    ⟨0,5000000,7,123813208,16531980856990882⟩,
    ⟨0,5200000,6,587333674,17268559419456289⟩,
    ⟨0,5400000,1,79058991,18048150635368809⟩,
    ⟨0,5400000,6,717307681,18048150635368809⟩,
    ⟨0,5400000,8,199287517,18048150635368809⟩,
    ⟨0,5600000,6,589419563,18893290896137630⟩,
    ⟨0,5600000,7,3440510778,18893290896137630⟩,
    ⟨0,5600000,8,175557455,18893290896137630⟩]⟩
def a0_53 : Scheme := ⟨368040388,[
    ⟨1,5400000,0,1789529430,15729458367063541⟩,
    ⟨2,5700000,0,342408876,53183938409390801⟩,
    ⟨3,5300000,0,143081085,44972812411399215⟩,
    ⟨0,5000000,2,137820205,16165985737406904⟩,
    ⟨0,5000000,3,578040260,16165985737406904⟩,
    ⟨0,5200000,2,197454264,16900087999081260⟩,
    ⟨0,5200000,3,274650165,16900087999081260⟩,
    ⟨0,5400000,1,87380869,17660551336734999⟩,
    ⟨0,5400000,4,267452459,17660551336734999⟩,
    ⟨0,5400000,5,785008015,17660551336734999⟩,
    ⟨0,5600000,4,379767175,18510214444953629⟩,
    ⟨0,5600000,5,537214159,18510214444953629⟩,
    ⟨0,5600000,6,2142929597,18510214444953629⟩,
    ⟨0,5800000,1,12577348,21863870758910130⟩,
    ⟨0,5800000,4,675936702,21863870758910130⟩]⟩
def a0_54 : Scheme := ⟨367874361,[
    ⟨1,5400000,0,1759014728,15587457798353341⟩,
    ⟨2,5700000,0,342408874,53158792342818093⟩,
    ⟨3,5300000,0,143081087,44968908341403218⟩,
    ⟨0,5200000,6,232958081,16577711311691034⟩,
    ⟨0,5400000,5,819570127,17332358776090917⟩,
    ⟨0,5400000,7,3524119184,17332358776090917⟩,
    ⟨0,5400000,8,1012680146,17332358776090917⟩,
    ⟨0,5600000,1,138498584,18180209560363899⟩,
    ⟨0,5600000,4,56716979,18180209560363899⟩,
    ⟨0,5600000,7,317989138,18180209560363899⟩]⟩
def a0_55 : Scheme := ⟨366483457,[
    ⟨1,5400000,0,1778905573,15462307103191335⟩,
    ⟨2,5700000,0,342408875,52677343587624471⟩,
    ⟨3,5400000,0,139901506,46411016330334702⟩,
    ⟨0,4200000,4,368249551,12940515792795000⟩,
    ⟨0,5000000,6,143269259,15559790166359307⟩,
    ⟨0,5000000,7,860322569,15559790166359307⟩,
    ⟨0,5400000,7,1006865796,17014491903082986⟩,
    ⟨0,5600000,6,1000744785,17864393572957145⟩,
    ⟨0,5600000,7,2705936098,17864393572957145⟩]⟩
def a0_56 : Scheme := ⟨365869289,[
    ⟨1,5400000,0,1782509474,15359991811348502⟩,
    ⟨2,5700000,0,342408875,52660805458325112⟩,
    ⟨3,5400000,0,139901505,46407483110468637⟩,
    ⟨0,4800000,8,136065044,14666582552167847⟩,
    ⟨0,5000000,5,773834320,15327715973547638⟩,
    ⟨0,5000000,7,506251818,15327715973547638⟩,
    ⟨0,5200000,4,283323827,16032150418969958⟩,
    ⟨0,5400000,2,178849500,16777150515752543⟩,
    ⟨0,5400000,7,820923608,16777150515752543⟩,
    ⟨0,5400000,8,671291192,16777150515752543⟩,
    ⟨0,5600000,2,295843815,17624969720646273⟩,
    ⟨0,5600000,3,1002089690,17624969720646273⟩,
    ⟨0,5600000,5,234080182,17624969720646273⟩,
    ⟨0,5600000,6,185280704,17624969720646273⟩,
    ⟨0,5800000,2,427158536,19944773826889654⟩,
    ⟨0,5800000,3,457346541,19944773826889654⟩,
    ⟨0,6000000,1,109943035,29710443084523292⟩]⟩
def a0_57 : Scheme := ⟨366122775,[
    ⟨1,5400000,0,1902480260,15332515569774711⟩,
    ⟨2,5600000,0,348522386,50546489410609205⟩,
    ⟨3,5300000,0,144601971,44822413675562410⟩,
    ⟨0,5200000,2,18449402,15821136518478223⟩,
    ⟨0,5400000,1,255290141,16562223806500125⟩,
    ⟨0,5400000,2,178791728,16562223806500125⟩,
    ⟨0,5400000,4,304577400,16562223806500125⟩,
    ⟨0,5600000,1,50056466,17412090822022820⟩,
    ⟨0,5600000,4,466628367,17412090822022820⟩,
    ⟨0,5600000,6,1451654364,17412090822022820⟩,
    ⟨0,5600000,7,1296385114,17412090822022820⟩,
    ⟨0,5600000,8,900850542,17412090822022820⟩,
    ⟨0,5800000,4,287805900,19844455667430573⟩]⟩
def a0_58 : Scheme := ⟨366002372,[
    ⟨1,5400000,0,2011658598,15243660643454793⟩,
    ⟨2,5600000,0,350738856,50407993563982376⟩,
    ⟨3,5400000,0,138575721,46485716737145220⟩,
    ⟨0,5200000,1,17693245,15076826155487886⟩,
    ⟨0,5200000,4,306638845,15076826155487886⟩,
    ⟨0,5400000,2,211296314,15823613234954088⟩,
    ⟨0,5400000,6,491410324,15823613234954088⟩,
    ⟨0,5400000,8,556378766,15823613234954088⟩,
    ⟨0,5600000,1,210314824,16681136752600856⟩,
    ⟨0,5600000,4,966402401,16681136752600856⟩,
    ⟨0,5600000,6,253904659,16681136752600856⟩,
    ⟨0,5600000,7,1031541409,16681136752600856⟩,
    ⟨0,5600000,8,584314396,16681136752600856⟩,
    ⟨0,5800000,1,222947631,19375491405479391⟩,
    ⟨1,5400000,3,19421072,15243660643454793⟩]⟩
def a0_59 : Scheme := ⟨364427176,[
    ⟨1,5400000,0,1892809339,14624782819747440⟩,
    ⟨2,5700000,0,321139896,51490284549445287⟩,
    ⟨3,5400000,0,167467799,45711076698694926⟩,
    ⟨0,5400000,1,46399276,14567811947605000⟩,
    ⟨0,5400000,4,464383030,14567811947605000⟩,
    ⟨0,5400000,6,599907959,14567811947605000⟩,
    ⟨0,5400000,7,290152478,14567811947605000⟩,
    ⟨0,5600000,1,162666922,15139049584417000⟩,
    ⟨0,5600000,2,453194751,15139049584417000⟩,
    ⟨0,5600000,3,190491611,15139049584417000⟩,
    ⟨0,5600000,4,390343653,15139049584417000⟩,
    ⟨0,5600000,6,881541365,15139049584417000⟩,
    ⟨0,5600000,8,663208112,15139049584417000⟩,
    ⟨0,5800000,4,301235973,17479961244743749⟩]⟩
def a0_60 : Scheme := ⟨352698537,[
    ⟨1,5400000,0,1197742804,13155703601796294⟩,
    ⟨1,5500000,0,675909059,14641419867439566⟩,
    ⟨2,5800000,0,365560843,51680734864381712⟩,
    ⟨3,5600000,0,95767618,47840638429861044⟩,
    ⟨0,5200000,2,283689758,12209172908080000⟩,
    ⟨0,5400000,1,113028890,12699009333680000⟩,
    ⟨0,5400000,2,63066485,12699009333680000⟩,
    ⟨0,5600000,1,143597839,13188845759280000⟩,
    ⟨0,5600000,2,689958163,13188845759280000⟩,
    ⟨0,5800000,1,230470826,13678682184880000⟩,
    ⟨0,5800000,2,406497096,13678682184880000⟩,
    ⟨0,5800000,4,1431956865,13678682184880000⟩,
    ⟨0,5800000,6,135178451,13678682184880000⟩,
    ⟨0,6000000,2,201883940,17127187737346557⟩]⟩
def a0_61 : Scheme := ⟨342148507,[
    ⟨1,5400000,0,120180341,6926612464609188⟩,
    ⟨1,5500000,0,564468124,7862562314143386⟩,
    ⟨2,3000000,0,499827665,14046348981480018⟩,
    ⟨2,6300000,0,148037022,56386773540264804⟩,
    ⟨3,6200000,0,71677188,54408676832167334⟩]⟩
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
def a1_0 : Scheme := ⟨430797388,[
    ⟨0,5500000,0,429875851,23941116834110000⟩,
    ⟨1,5300000,0,1699977715,17223189589305000⟩,
    ⟨2,5200000,0,355783618,48694823836807122⟩,
    ⟨3,5000000,0,150428811,44618918514874938⟩,
    ⟨3,5100000,0,20088742,46536171472579327⟩,
    ⟨0,4400000,1,16073245,18958102923510000⟩,
    ⟨0,5000000,3,432935158,21676110511110000⟩,
    ⟨0,5000000,4,473893992,21676110511110000⟩,
    ⟨0,5000000,5,552656645,21676110511110000⟩,
    ⟨0,5200000,2,1238493157,22582113040310000⟩,
    ⟨0,5200000,3,135457968,22582113040310000⟩,
    ⟨0,5200000,6,1497797681,22582113040310000⟩,
    ⟨0,5400000,2,362643434,23488115569510000⟩,
    ⟨0,5400000,3,270917009,23488115569510000⟩,
    ⟨0,5400000,6,570744709,23488115569510000⟩,
    ⟨0,5600000,2,184859131,25469423147134140⟩,
    ⟨0,5600000,4,485913671,25469423147134140⟩]⟩
def a1_1 : Scheme := ⟨404927253,[
    ⟨0,5600000,0,710146093,24402480818267545⟩,
    ⟨1,5400000,0,1895111312,17772164126003457⟩,
    ⟨2,5300000,0,10077831,49213044962989799⟩,
    ⟨2,5400000,0,310263259,51673997819104878⟩,
    ⟨3,5100000,0,114369798,45126941231579102⟩,
    ⟨3,5200000,0,76589629,47051246596735134⟩,
    ⟨0,4600000,1,32890965,19864105452710000⟩,
    ⟨0,5200000,1,83976176,22582113040310000⟩,
    ⟨0,5400000,2,1048058429,23488115569510000⟩,
    ⟨0,5400000,4,801055728,23488115569510000⟩,
    ⟨0,5600000,3,143262708,24402480818267545⟩,
    ⟨0,5600000,5,821444694,24402480818267545⟩,
    ⟨0,5600000,6,2345628924,24402480818267545⟩]⟩
def a1_2 : Scheme := ⟨395083699,[
    ⟨0,5700000,0,1047346627,24919601197575776⟩,
    ⟨1,5400000,0,1989319880,17685296823036654⟩,
    ⟨2,5400000,0,78122860,50207860449903906⟩,
    ⟨2,5500000,0,228442372,52748322204914634⟩,
    ⟨3,5200000,0,184698332,45993535316940174⟩,
    ⟨3,5300000,0,14051788,47980334781186428⟩,
    ⟨0,5200000,2,145843838,22582113040310000⟩,
    ⟨0,5400000,4,679807293,23488115569510000⟩,
    ⟨0,5600000,1,71270410,24402480818267545⟩,
    ⟨0,5600000,2,1027708471,24402480818267545⟩,
    ⟨0,5600000,4,243312702,24402480818267545⟩,
    ⟨0,5600000,6,1904608367,24402480818267545⟩,
    ⟨0,5800000,1,166297184,27004680168267403⟩,
    ⟨1,5400000,3,86844058,17685296823036654⟩]⟩
def a1_3 : Scheme := ⟨387032483,[
    ⟨0,5800000,0,1125548074,25017709074881474⟩,
    ⟨1,5500000,0,1790033247,18114468981365216⟩,
    ⟨2,5500000,0,312262648,51379970445735756⟩,
    ⟨3,5200000,0,26052635,45141140243202061⟩,
    ⟨3,5300000,0,159697053,46998611965830573⟩,
    ⟨0,5200000,2,425713014,22155027108445000⟩,
    ⟨0,5400000,2,80996870,23045796848761148⟩,
    ⟨0,5600000,1,208550625,23993492546365653⟩,
    ⟨0,5600000,2,196808328,23993492546365653⟩,
    ⟨0,5800000,1,23172256,25017709074881474⟩,
    ⟨0,5800000,2,451537532,25017709074881474⟩,
    ⟨0,5800000,4,651530127,25017709074881474⟩,
    ⟨0,5800000,6,2196636955,25017709074881474⟩]⟩
def a1_4 : Scheme := ⟨387816529,[
    ⟨0,5800000,0,787495725,24099820003801437⟩,
    ⟨1,5500000,0,1636783358,17711742718784592⟩,
    ⟨2,5500000,0,170112821,50402223559707633⟩,
    ⟨2,5600000,0,116594868,52861781011452600⟩,
    ⟨3,5300000,0,214400377,46277638085231673⟩,
    ⟨0,5200000,2,207739823,21391247766170000⟩,
    ⟨0,5600000,3,261936946,23148656957295489⟩,
    ⟨0,5800000,2,846337643,24099820003801437⟩,
    ⟨0,5800000,3,712579147,24099820003801437⟩,
    ⟨0,5800000,4,527996922,24099820003801437⟩,
    ⟨0,5800000,6,2451199991,24099820003801437⟩,
    ⟨1,5400000,3,1458989,17292408752025174⟩]⟩
def a1_5 : Scheme := ⟨385832518,[
    ⟨0,5900000,0,917249150,23515700636702447⟩,
    ⟨1,5600000,0,1558184524,17889503802010242⟩,
    ⟨2,5500000,0,179427021,49228276485418573⟩,
    ⟨2,5600000,0,100849775,51489431664396555⟩,
    ⟨3,5300000,0,223004382,45378051002096748⟩,
    ⟨0,5600000,1,3673933,22133942303210654⟩,
    ⟨0,5600000,3,732691556,22133942303210654⟩,
    ⟨0,5600000,6,417502094,22133942303210654⟩,
    ⟨0,5800000,2,299410433,23043787858125972⟩,
    ⟨0,5800000,3,171480783,23043787858125972⟩,
    ⟨0,5800000,4,1642288543,23043787858125972⟩,
    ⟨0,5800000,6,274754114,23043787858125972⟩,
    ⟨0,5800000,7,185743637,23043787858125972⟩,
    ⟨0,6000000,2,646412210,26433314552601477⟩]⟩
def a1_6 : Scheme := ⟨368375935,[
    ⟨0,5900000,0,556027858,22551957799498009⟩,
    ⟨1,5600000,0,1644995974,17041392119527497⟩,
    ⟨2,5600000,0,33077357,50653501665855725⟩,
    ⟨2,5700000,0,237923074,53063551190918909⟩,
    ⟨3,5400000,0,218552010,46583812093111293⟩,
    ⟨0,5600000,3,459924984,21225771076728888⟩,
    ⟨0,5800000,1,24324570,22101944309040435⟩,
    ⟨0,5800000,2,893797119,22101944309040435⟩,
    ⟨0,5800000,3,348315651,22101944309040435⟩,
    ⟨0,5800000,4,612226580,22101944309040435⟩,
    ⟨0,5800000,6,535509541,22101944309040435⟩,
    ⟨0,6000000,2,207005541,24323000798451870⟩,
    ⟨0,6000000,3,480689452,24323000798451870⟩,
    ⟨0,6000000,6,1608219064,24323000798451870⟩,
    ⟨1,5600000,3,34699111,17041392119527497⟩]⟩
def a1_7 : Scheme := ⟨361023892,[
    ⟨0,5900000,0,742148111,21351143386124803⟩,
    ⟨1,5600000,0,1802163227,16459228618438804⟩,
    ⟨2,5700000,0,223375319,51984159014446049⟩,
    ⟨2,5800000,0,49396749,54539998256279914⟩,
    ⟨3,5500000,0,209376087,47716690728941753⟩,
    ⟨0,5400000,1,81100927,19279114805804391⟩,
    ⟨0,5400000,5,48306406,19279114805804391⟩,
    ⟨0,5600000,7,505738467,20085134997475323⟩,
    ⟨0,5800000,2,584475233,20919355280776281⟩,
    ⟨0,5800000,3,928023877,20919355280776281⟩,
    ⟨0,6000000,2,512426822,22112272029360969⟩,
    ⟨0,6000000,5,232830750,22112272029360969⟩,
    ⟨0,6000000,6,1445903839,22112272029360969⟩]⟩
def a1_8 : Scheme := ⟨359146191,[
    ⟨1,5700000,0,1448436755,16975454836304811⟩,
    ⟨2,5600000,0,69258185,48697289955348068⟩,
    ⟨2,5700000,0,235856654,50782232637058819⟩,
    ⟨3,4700000,0,9706844,36058689033966774⟩,
    ⟨3,5300000,0,51993793,43502430514952889⟩,
    ⟨3,5400000,0,61657058,45089393555418424⟩,
    ⟨3,5500000,0,53434210,46813944810660855⟩,
    ⟨0,5200000,4,368929448,17121438261587834⟩,
    ⟨0,5400000,4,579594536,17840162563541514⟩,
    ⟨0,5600000,4,219769807,18599571478615734⟩,
    ⟨0,5600000,5,1184294071,18599571478615734⟩,
    ⟨0,5600000,6,311895672,18599571478615734⟩,
    ⟨0,5800000,2,149698926,19396627750510395⟩,
    ⟨0,5800000,4,460790444,19396627750510395⟩,
    ⟨0,5800000,5,621903076,19396627750510395⟩,
    ⟨0,5800000,6,622570688,19396627750510395⟩,
    ⟨0,6000000,4,299526994,20390685286380420⟩,
    ⟨0,6000000,5,440470120,20390685286380420⟩,
    ⟨0,6000000,6,666305860,20390685286380420⟩,
    ⟨1,5000000,1,58730567,13687416816498463⟩,
    ⟨1,5400000,1,62929948,14949571394430801⟩]⟩
def a1_9 : Scheme := ⟨359146191,[
    ⟨0,6000000,0,1171115899,18368160698100693⟩,
    ⟨1,5700000,0,1265548537,15543674352424994⟩,
    ⟨2,5600000,0,257940342,47520613750934241⟩,
    ⟨2,5700000,0,62724463,49431493134471472⟩,
    ⟨3,5400000,0,107883224,44163413956057194⟩,
    ⟨3,5500000,0,51232964,45775440970443063⟩,
    ⟨0,5600000,1,33775843,16573155207411933⟩,
    ⟨0,5600000,2,84809357,16573155207411933⟩,
    ⟨0,5800000,6,484303771,17362131866351454⟩,
    ⟨0,5800000,7,404089760,17362131866351454⟩,
    ⟨0,6000000,1,271727476,18368160698100693⟩,
    ⟨0,6000000,2,243671839,18368160698100693⟩,
    ⟨0,6000000,4,871312458,18368160698100693⟩,
    ⟨0,6000000,6,361276918,18368160698100693⟩,
    ⟨1,5400000,2,240083688,13862312438297672⟩,
    ⟨1,5600000,3,126366320,14816569494223302⟩,
    ⟨1,5600000,4,69910937,14816569494223302⟩]⟩
def a1_10 : Scheme := ⟨359146191,[
    ⟨1,5600000,0,25740182,13406720960010906⟩,
    ⟨1,5700000,0,1099852059,14168693486961036⟩,
    ⟨2,5600000,0,322204751,46028634806592361⟩,
    ⟨3,5400000,0,107609239,42962447088172417⟩,
    ⟨3,5500000,0,51246011,44443062541458024⟩,
    ⟨0,5200000,2,252218913,13485970639130000⟩,
    ⟨0,5400000,2,10660704,14027032650730000⟩,
    ⟨0,5600000,1,11262834,14568094662330000⟩,
    ⟨0,5600000,2,297672922,14568094662330000⟩,
    ⟨0,5600000,3,150972675,14568094662330000⟩,
    ⟨0,5800000,1,256714821,15109156673930000⟩,
    ⟨0,5800000,2,346689112,15109156673930000⟩,
    ⟨0,5800000,4,385651383,15109156673930000⟩,
    ⟨0,5800000,6,154063187,15109156673930000⟩,
    ⟨0,6000000,1,273300227,15650218685530000⟩,
    ⟨0,6000000,2,273504418,15650218685530000⟩,
    ⟨0,6000000,4,573101628,15650218685530000⟩,
    ⟨0,6000000,6,1070663593,15650218685530000⟩,
    ⟨1,5400000,1,60070130,12305138103975000⟩,
    ⟨1,5600000,1,99071648,13406720960010906⟩,
    ⟨1,5600000,2,244486407,13406720960010906⟩,
    ⟨1,5800000,2,84282382,15448144735571562⟩]⟩
def a1_11 : Scheme := ⟨359146191,[
    ⟨1,5600000,0,744892929,10473230700630000⟩,
    ⟨2,5500000,0,381370468,42601557473918685⟩,
    ⟨3,5800000,0,87433874,47030048565656520⟩,
    ⟨0,6800000,3,28811731,14093282586600000⟩,
    ⟨0,8000000,1,1721754690,24025880466084255⟩,
    ⟨1,5400000,6,463469463,10084252773030000⟩,
    ⟨1,5600000,7,19277136,10473230700630000⟩,
    ⟨1,5800000,4,286510028,12416811629887098⟩,
    ⟨1,5800000,6,20757532,12416811629887098⟩,
    ⟨1,5800000,7,188310547,12416811629887098⟩]⟩
def a1_12 : Scheme := ⟨359146191,[
    ⟨2,8600000,0,83140558,838523184525000⟩,
    ⟨3,8600000,0,41985982,838523184525000⟩]⟩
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
def a2_0 : Scheme := ⟨421062770,[
    ⟨0,5900000,0,275011047,25634456306342901⟩,
    ⟨1,5700000,0,1540124831,18475545205897986⟩,
    ⟨2,5600000,0,336698920,55105729529879458⟩,
    ⟨3,5500000,0,103189374,52372237107059901⟩,
    ⟨0,4200000,2,90746272,17966386913745000⟩,
    ⟨0,4400000,2,260407596,18868087637145000⟩,
    ⟨0,4600000,2,189931730,19769788360545000⟩,
    ⟨0,5400000,4,424463450,23376591254145000⟩,
    ⟨0,5400000,6,547764588,23376591254145000⟩,
    ⟨0,5600000,2,978541982,24278291977545000⟩,
    ⟨0,5800000,2,19652993,25179992700945000⟩,
    ⟨0,5800000,3,794772721,25179992700945000⟩,
    ⟨0,5800000,6,524590695,25179992700945000⟩,
    ⟨0,6000000,4,1029234137,27082229231470707⟩,
    ⟨0,6000000,6,461873753,27082229231470707⟩,
    ⟨0,6000000,7,901077276,27082229231470707⟩]⟩
def a2_1 : Scheme := ⟨407944717,[
    ⟨0,6100000,0,112384083,26694278998833451⟩,
    ⟨1,5800000,0,1406897334,18988408515708828⟩,
    ⟨2,5700000,0,327054334,55095094880203257⟩,
    ⟨3,5500000,0,82756246,50165530552835811⟩,
    ⟨3,5600000,0,23262049,52470440428263465⟩,
    ⟨0,4600000,2,266546973,19769788360545000⟩,
    ⟨0,5200000,3,86028986,22474890530745000⟩,
    ⟨0,5200000,6,436141260,22474890530745000⟩,
    ⟨0,5400000,2,68740987,23376591254145000⟩,
    ⟨0,5600000,2,261051478,24278291977545000⟩,
    ⟨0,5800000,2,291298292,25179992700945000⟩,
    ⟨0,5800000,4,1393426082,25179992700945000⟩,
    ⟨0,5800000,7,731512087,25179992700945000⟩,
    ⟨0,6000000,2,258912855,26131007364048285⟩,
    ⟨0,6000000,3,1029965761,26131007364048285⟩,
    ⟨0,6000000,4,184136934,26131007364048285⟩,
    ⟨0,6000000,6,1104819572,26131007364048285⟩,
    ⟨0,6200000,2,151752597,29359029487492811⟩,
    ⟨0,6200000,6,541816558,29359029487492811⟩]⟩
def a2_2 : Scheme := ⟨407944717,[
    ⟨1,5700000,0,1579736036,18446336704506282⟩,
    ⟨2,5600000,0,210315681,50801156424010305⟩,
    ⟨2,5700000,0,128239631,53117050651991489⟩,
    ⟨3,5700000,0,93434889,53117050651991489⟩,
    ⟨0,4200000,4,208719966,17919018940265000⟩,
    ⟨0,4600000,2,465625818,19717665759865000⟩,
    ⟨0,4800000,2,251270621,20616989169665000⟩,
    ⟨0,5400000,2,132293367,23314959399065000⟩,
    ⟨0,5400000,3,320331743,23314959399065000⟩,
    ⟨0,5600000,3,168839710,24214282808865000⟩,
    ⟨0,5800000,3,349901253,25119774688841462⟩,
    ⟨0,6000000,4,1080383980,26127132522444514⟩,
    ⟨0,6000000,6,1721233291,26127132522444514⟩,
    ⟨0,6000000,7,885512633,26127132522444514⟩,
    ⟨0,6200000,2,962354017,27259745349875521⟩,
    ⟨0,6200000,3,225228234,27259745349875521⟩,
    ⟨0,6200000,6,163516050,27259745349875521⟩]⟩
def a2_3 : Scheme := ⟨407944717,[
    ⟨1,5900000,0,1451322625,18918593008634202⟩,
    ⟨2,5600000,0,256628823,49448073632642244⟩,
    ⟨2,5700000,0,82891346,51540943991980193⟩,
    ⟨3,5700000,0,93434889,51540943991980193⟩,
    ⟨0,4200000,5,21427692,17095384057040000⟩,
    ⟨0,4400000,3,38985893,17953370709840000⟩,
    ⟨0,4600000,6,65459620,18811357362640000⟩,
    ⟨0,5200000,2,748527567,21385317321040000⟩,
    ⟨0,5200000,4,252285550,21385317321040000⟩,
    ⟨0,5400000,4,480641841,22243303973840000⟩,
    ⟨0,5400000,7,103551459,22243303973840000⟩,
    ⟨0,5600000,1,199740371,23101290626640000⟩,
    ⟨0,5600000,2,148793605,23101290626640000⟩,
    ⟨0,5600000,4,329422572,23101290626640000⟩,
    ⟨0,5800000,2,8958509,23979846641367596⟩,
    ⟨0,6000000,2,312977440,24896549682376155⟩,
    ⟨0,6000000,4,265038329,24896549682376155⟩,
    ⟨0,6000000,7,506538232,24896549682376155⟩,
    ⟨0,6200000,3,239950291,25854442046843434⟩,
    ⟨0,6200000,4,453811083,25854442046843434⟩,
    ⟨0,6200000,6,392548030,25854442046843434⟩,
    ⟨0,6400000,1,80727627,28027804219682337⟩,
    ⟨0,6400000,2,113638872,28027804219682337⟩,
    ⟨0,6400000,6,578123967,28027804219682337⟩,
    ⟨0,6400000,7,965622756,28027804219682337⟩,
    ⟨0,6600000,2,186498169,33417771752282337⟩,
    ⟨0,6800000,2,50337976,38807739284882337⟩,
    ⟨1,4200000,1,10888353,13111887764910000⟩,
    ⟨1,4600000,1,63861924,14428012007310000⟩]⟩
def a2_4 : Scheme := ⟨407944717,[
    ⟨0,6300000,0,80202160,24819749001593712⟩,
    ⟨1,6000000,0,1153738468,18565266476366607⟩,
    ⟨2,5700000,0,207377583,50374415400782462⟩,
    ⟨2,5800000,0,78467077,52518835088842605⟩,
    ⟨3,5400000,0,89916722,45035954835746088⟩,
    ⟨3,5500000,0,68739214,46663103496906243⟩,
    ⟨0,5000000,2,277391826,19354971823935000⟩,
    ⟨0,5200000,2,80186383,20163957062135000⟩,
    ⟨0,5400000,4,527698342,20972942300335000⟩,
    ⟨0,5600000,4,5465285,21781927538535000⟩,
    ⟨0,5800000,1,262104629,22597057993882561⟩,
    ⟨0,5800000,7,227718006,22597057993882561⟩,
    ⟨0,6000000,1,86999408,23454747723491955⟩,
    ⟨0,6000000,6,286831416,23454747723491955⟩,
    ⟨0,6000000,7,480945352,23454747723491955⟩,
    ⟨0,6200000,1,53560949,24358583636802630⟩,
    ⟨0,6200000,6,295260380,24358583636802630⟩,
    ⟨0,6200000,7,509183842,24358583636802630⟩,
    ⟨0,6400000,2,898228811,25481642309517297⟩,
    ⟨0,6400000,4,761669839,25481642309517297⟩,
    ⟨0,6400000,6,363466446,25481642309517297⟩,
    ⟨0,6600000,2,642693942,30381962850117297⟩,
    ⟨0,6800000,2,124857134,35282283390717297⟩,
    ⟨1,5400000,1,123210186,16470655170195000⟩,
    ⟨1,5600000,1,7871575,17121060451555018⟩]⟩
def a2_5 : Scheme := ⟨407944717,[
    ⟨0,6200000,0,243147070,22648841282934172⟩,
    ⟨1,6100000,0,716518390,18233471390880499⟩,
    ⟨2,5600000,0,30388675,47238666510103176⟩,
    ⟨2,5700000,0,254637274,49025198201737828⟩,
    ⟨3,5300000,0,42292890,42660279983081037⟩,
    ⟨3,5400000,0,65101961,44073309477112058⟩,
    ⟨3,5500000,0,56473892,45594042966288344⟩,
    ⟨0,5200000,2,301877590,18721209040005000⟩,
    ⟨0,5200000,7,214588782,18721209040005000⟩,
    ⟨0,5800000,4,321001134,20994090126441712⟩,
    ⟨0,5800000,5,2271789867,20994090126441712⟩,
    ⟨0,5800000,6,769897093,20994090126441712⟩,
    ⟨0,6000000,4,227245338,21809160893470905⟩,
    ⟨0,6000000,5,337919983,21809160893470905⟩,
    ⟨0,6200000,2,46154639,22648841282934172⟩,
    ⟨0,6200000,3,172373756,22648841282934172⟩,
    ⟨0,6200000,4,108702433,22648841282934172⟩,
    ⟨0,6400000,1,51631180,23538923864808264⟩,
    ⟨0,6400000,5,415835384,23538923864808264⟩,
    ⟨0,6400000,6,164071495,23538923864808264⟩,
    ⟨0,6400000,7,92039399,23538923864808264⟩,
    ⟨0,6600000,4,139062444,27243022371802950⟩,
    ⟨1,4600000,1,39174679,13382771629215000⟩,
    ⟨1,5400000,1,333363836,15824326316415000⟩,
    ⟨1,6200000,1,103956776,20697457340980499⟩]⟩
def a2_6 : Scheme := ⟨407944717,[
    ⟨0,6100000,0,229681991,20604173567743927⟩,
    ⟨1,6100000,0,668100931,17266210688210000⟩,
    ⟨2,5600000,0,139593257,46399780546653467⟩,
    ⟨2,5700000,0,157441190,48084297278388228⟩,
    ⟨3,5300000,0,29390915,42041991653809483⟩,
    ⟨3,5400000,0,65101961,43392535110131725⟩,
    ⟨3,5500000,0,56473892,44839838735388984⟩,
    ⟨0,4400000,2,17850714,14535809179920000⟩,
    ⟨0,4400000,7,10531194,14535809179920000⟩,
    ⟨0,4800000,1,48298708,15925133832720000⟩,
    ⟨0,5000000,1,11815080,16619796159120000⟩,
    ⟨0,5400000,3,167052404,18009120811920000⟩,
    ⟨0,5600000,3,33129202,18713308781350986⟩,
    ⟨0,5800000,2,142361058,19449686632411882⟩,
    ⟨0,6000000,2,25531881,20213496630798550⟩,
    ⟨0,6000000,3,180513604,20213496630798550⟩,
    ⟨0,6000000,6,368194538,20213496630798550⟩,
    ⟨0,6200000,3,295381322,21013695648598572⟩,
    ⟨0,6200000,4,1262642453,21013695648598572⟩,
    ⟨0,6200000,6,613285571,21013695648598572⟩,
    ⟨0,6200000,7,210564696,21013695648598572⟩,
    ⟨0,6400000,5,1002981807,21917317158024673⟩,
    ⟨0,6600000,5,249809535,24868105793059800⟩,
    ⟨0,6600000,6,287234121,24868105793059800⟩,
    ⟨0,6600000,7,89264367,24868105793059800⟩,
    ⟨1,4800000,1,138937410,13452094478410000⟩,
    ⟨1,5000000,1,229337488,14038881587610000⟩,
    ⟨1,5400000,1,17411040,15212455806010000⟩]⟩
def a2_7 : Scheme := ⟨407944717,[
    ⟨0,6200000,0,196787419,18871356610890000⟩,
    ⟨1,6100000,0,610860320,16372038385780000⟩,
    ⟨2,5600000,0,161173540,45448927811784755⟩,
    ⟨2,5700000,0,119613328,47025260911920948⟩,
    ⟨3,5400000,0,118058376,42615249856563318⟩,
    ⟨3,5500000,0,53952158,43982888688643023⟩,
    ⟨0,5400000,7,2438082,16348869511690000⟩,
    ⟨0,5800000,2,18138280,17610113061290000⟩,
    ⟨0,5800000,4,431970797,17610113061290000⟩,
    ⟨0,6000000,1,137638053,18240734836090000⟩,
    ⟨0,6000000,2,233945299,18240734836090000⟩,
    ⟨0,6000000,3,107992700,18240734836090000⟩,
    ⟨0,6000000,4,286587342,18240734836090000⟩,
    ⟨0,6000000,5,179987832,18240734836090000⟩,
    ⟨0,6000000,6,505361257,18240734836090000⟩,
    ⟨0,6200000,1,148837580,18871356610890000⟩,
    ⟨0,6200000,2,234435042,18871356610890000⟩,
    ⟨0,6200000,3,215802992,18871356610890000⟩,
    ⟨0,6200000,4,287981886,18871356610890000⟩,
    ⟨0,6200000,6,578224767,18871356610890000⟩,
    ⟨0,6200000,7,260699397,18871356610890000⟩,
    ⟨0,6400000,1,153459558,19774702689606155⟩,
    ⟨0,6400000,6,242507616,19774702689606155⟩,
    ⟨0,6600000,3,107992700,21994896938005584⟩,
    ⟨0,6800000,2,143990266,25542463821205584⟩,
    ⟨1,5000000,1,40369108,13311844294980000⟩,
    ⟨1,5200000,1,169258766,13868243220580000⟩,
    ⟨1,5600000,1,179722325,14981041071780000⟩]⟩
def a2_8 : Scheme := ⟨407944717,[
    ⟨0,6600000,0,182526308,18057440093509001⟩,
    ⟨1,6200000,0,468316894,15518679667948737⟩,
    ⟨2,5700000,0,256265983,45690910598082384⟩,
    ⟨3,5500000,0,196276830,42883679970866284⟩,
    ⟨0,5600000,2,106838564,15198163324020000⟩,
    ⟨0,5800000,2,329391493,15762626214420000⟩,
    ⟨0,6000000,1,48110379,16327089104820000⟩,
    ⟨0,6000000,2,291042392,16327089104820000⟩,
    ⟨0,6200000,1,198834482,16891551995220000⟩,
    ⟨0,6600000,4,320034815,18057440093509001⟩,
    ⟨0,6600000,5,483364446,18057440093509001⟩,
    ⟨0,6600000,6,715340146,18057440093509001⟩,
    ⟨0,6600000,7,180293671,18057440093509001⟩,
    ⟨0,6800000,2,117075590,20953202979234493⟩,
    ⟨0,6800000,3,291035859,20953202979234493⟩,
    ⟨0,7000000,2,252090378,23863372080634493⟩,
    ⟨0,7000000,3,220420759,23863372080634493⟩,
    ⟨0,7200000,2,175058550,26773541182034493⟩,
    ⟨1,5800000,1,36736794,14340409577915000⟩,
    ⟨1,6000000,1,110210719,14853942597715000⟩,
    ⟨1,6200000,1,36736794,15518679667948737⟩]⟩
def a2_9 : Scheme := ⟨407944717,[
    ⟨0,7500000,0,124145367,16881418142663163⟩,
    ⟨1,6300000,0,388964067,13455470381662736⟩,
    ⟨2,5500000,0,284609560,41232259543024562⟩,
    ⟨3,5800000,0,164638345,45090449715310237⟩,
    ⟨0,7000000,2,502385682,15517830037960000⟩,
    ⟨0,7200000,2,639082405,15975245809160000⟩,
    ⟨0,7400000,3,117343704,16432661580360000⟩,
    ⟨0,7400000,5,280595505,16432661580360000⟩]⟩
def a2_10 : Scheme := ⟨407944717,[
    ⟨2,8600000,0,83143834,838523184525000⟩,
    ⟨3,8600000,0,41987636,838523184525000⟩]⟩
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
def a3_0 : Scheme := ⟨426726137,[
    ⟨0,5400000,0,2156092577,23479677873830000⟩,
    ⟨1,5200000,0,1919216828,16890350423165000⟩,
    ⟨2,5100000,0,242459564,46192290215293145⟩,
    ⟨2,5200000,0,108037724,48343855083753185⟩,
    ⟨3,5000000,0,195753360,44282409224482884⟩,
    ⟨0,4200000,1,103552197,18045615492230000⟩,
    ⟨0,4200000,2,199748504,18045615492230000⟩,
    ⟨0,4400000,2,168257943,18951292555830000⟩,
    ⟨0,4800000,2,194768480,20762646683030000⟩,
    ⟨0,5000000,1,19417223,21668323746630000⟩,
    ⟨0,5200000,2,317913242,22574000810230000⟩,
    ⟨0,5200000,5,153683960,22574000810230000⟩,
    ⟨0,5400000,1,403458453,23479677873830000⟩,
    ⟨0,5400000,2,677341240,23479677873830000⟩]⟩
def a3_1 : Scheme := ⟨403627350,[
    ⟨0,5500000,0,1954628870,23934691347407139⟩,
    ⟨1,5300000,0,1968878417,17405489825104212⟩,
    ⟨2,5200000,0,64267734,46682572508348256⟩,
    ⟨2,5300000,0,274213893,48830666267950008⟩,
    ⟨3,5000000,0,67355021,43043938844855724⟩,
    ⟨3,5100000,0,125341232,44768745545300322⟩,
    ⟨0,5000000,1,19374502,21668323746630000⟩,
    ⟨0,5400000,1,213001942,23479677873830000⟩,
    ⟨0,5400000,2,688467202,23479677873830000⟩,
    ⟨0,5600000,2,1066930998,24723702778309948⟩,
    ⟨0,5600000,3,249730441,24723702778309948⟩,
    ⟨0,5600000,4,126028644,24723702778309948⟩,
    ⟨1,5200000,4,288169965,16890350423165000⟩]⟩
def a3_2 : Scheme := ⟨399419256,[
    ⟨0,5600000,0,1303483601,24435403629036027⟩,
    ⟨1,5300000,0,2054935310,17337893641782912⟩,
    ⟨2,5300000,0,337021012,47605066935499926⟩,
    ⟨3,5000000,0,49660419,42236953614967485⟩,
    ⟨3,5100000,0,119387349,43853098073470602⟩,
    ⟨3,5200000,0,22686997,45630193585431093⟩,
    ⟨0,5200000,1,92697327,22574000810230000⟩,
    ⟨0,5600000,2,1564557726,24435403629036027⟩,
    ⟨0,5600000,3,295766121,24435403629036027⟩,
    ⟨0,5600000,6,1838257865,24435403629036027⟩]⟩
def a3_3 : Scheme := ⟨388648877,[
    ⟨0,5700000,0,1106254020,24675760284314295⟩,
    ⟨1,5400000,0,1889921858,17786272363142631⟩,
    ⟨2,5300000,0,109501531,46627185751269096⟩,
    ⟨2,5400000,0,222463500,48677780657312265⟩,
    ⟨3,5100000,0,84761030,43108075362211251⟩,
    ⟨3,5200000,0,103858673,44783325190122039⟩,
    ⟨0,5400000,7,277253914,23153367644482095⟩,
    ⟨0,5600000,1,85948766,24148404631893586⟩,
    ⟨0,5600000,2,895657930,24148404631893586⟩,
    ⟨0,5600000,4,196519995,24148404631893586⟩,
    ⟨0,5600000,5,477489977,24148404631893586⟩,
    ⟨0,5600000,6,2387165726,24148404631893586⟩,
    ⟨0,5800000,4,127532213,29652651298217521⟩]⟩
def a3_4 : Scheme := ⟨383983178,[
    ⟨0,5700000,0,889298814,23854209816560034⟩,
    ⟨1,5400000,0,1934557332,17498951886396024⟩,
    ⟨2,5400000,0,324897309,47854518202543688⟩,
    ⟨2,5500000,0,4533613,50018407233512425⟩,
    ⟨3,5100000,0,17099954,42556277062012266⟩,
    ⟨3,5200000,0,169946228,44157944595499004⟩,
    ⟨0,5000000,2,168573196,20690016806745000⟩,
    ⟨0,5600000,1,159961642,23367499528202943⟩,
    ⟨0,5600000,2,499421294,23367499528202943⟩,
    ⟨0,5600000,6,3219598673,23367499528202943⟩,
    ⟨0,5600000,7,600545126,23367499528202943⟩,
    ⟨0,5800000,4,270621001,26052089017732211⟩]⟩
def a3_5 : Scheme := ⟨382075140,[
    ⟨0,5800000,0,828846902,23359689524527762⟩,
    ⟨1,5400000,0,1209737303,16992241476050971⟩,
    ⟨1,5500000,0,446869491,18195333470672307⟩,
    ⟨2,5400000,0,146769569,46850047564834797⟩,
    ⟨2,5500000,0,143853980,48862555533369400⟩,
    ⟨3,5200000,0,232058717,43366549223150657⟩,
    ⟨0,5400000,3,56343907,21528108529827399⟩,
    ⟨0,5600000,6,1629460732,22416973124653564⟩,
    ⟨0,5800000,2,1350946638,23359689524527762⟩,
    ⟨0,5800000,3,870778829,23359689524527762⟩,
    ⟨0,5800000,6,892925570,23359689524527762⟩,
    ⟨1,5400000,3,101318986,16992241476050971⟩]⟩
def a3_6 : Scheme := ⟨372343357,[
    ⟨0,5800000,0,811038120,22484454104709891⟩,
    ⟨1,5500000,0,1687593611,16940516629499947⟩,
    ⟨2,5500000,0,251743201,48156204358852188⟩,
    ⟨2,5600000,0,33872120,50290595614154870⟩,
    ⟨3,5300000,0,228158151,44489020291629343⟩,
    ⟨0,5400000,3,416775959,20711432436921492⟩,
    ⟨0,5600000,1,68540271,21575517648412163⟩,
    ⟨0,5600000,4,286527668,21575517648412163⟩,
    ⟨0,5800000,2,1083965574,22484454104709891⟩,
    ⟨0,5800000,3,574303265,22484454104709891⟩,
    ⟨0,5800000,4,441462044,22484454104709891⟩,
    ⟨0,5800000,6,1868935397,22484454104709891⟩]⟩
def a3_7 : Scheme := ⟨366058677,[
    ⟨0,5800000,0,696970355,21380926286073263⟩,
    ⟨1,5500000,0,1798276554,16403688346108444⟩,
    ⟨2,5500000,0,88390826,47378371451084289⟩,
    ⟨2,5600000,0,193645979,49388665573783641⟩,
    ⟨3,5300000,0,222525712,43887715141519869⟩,
    ⟨3,5400000,0,5637904,45556358613534055⟩,
    ⟨0,5800000,2,89127957,21380926286073263⟩,
    ⟨0,5800000,4,1155252958,21380926286073263⟩,
    ⟨0,5800000,5,2453603942,21380926286073263⟩,
    ⟨0,5800000,6,1008907252,21380926286073263⟩]⟩
def a3_8 : Scheme := ⟨358985668,[
    ⟨0,5800000,0,105622911,19981943702816627⟩,
    ⟨1,5500000,0,1947237319,15761421088763735⟩,
    ⟨2,5600000,0,285606084,48365280391171136⟩,
    ⟨3,5400000,0,216302204,44765853751837991⟩,
    ⟨0,5400000,5,1011102102,18351332633207121⟩,
    ⟨0,5400000,6,390415453,18351332633207121⟩,
    ⟨0,5600000,4,589694981,19142384773536666⟩,
    ⟨0,5600000,5,530446270,19142384773536666⟩,
    ⟨0,5800000,1,70814311,19981943702816627⟩,
    ⟨0,5800000,2,222105091,19981943702816627⟩,
    ⟨0,5800000,6,1178161210,19981943702816627⟩,
    ⟨0,5800000,7,1493260446,19981943702816627⟩]⟩
def a3_9 : Scheme := ⟨347673145,[
    ⟨0,5900000,0,383598632,18822142549334570⟩,
    ⟨1,5600000,0,1800593492,15683106112088955⟩,
    ⟨2,5700000,0,276342296,49167527085085887⟩,
    ⟨3,5400000,0,157315926,43894280827781872⟩,
    ⟨3,5500000,0,61905371,45507112748471825⟩,
    ⟨0,5400000,2,60112323,16550905176622848⟩,
    ⟨0,5600000,2,38823186,17293401077077884⟩,
    ⟨0,5600000,4,421228611,17293401077077884⟩,
    ⟨0,5800000,1,42199156,18138737816042858⟩,
    ⟨0,5800000,2,163258774,18138737816042858⟩,
    ⟨0,5800000,4,574389236,18138737816042858⟩,
    ⟨0,5800000,6,1195704922,18138737816042858⟩,
    ⟨0,5800000,7,1231440909,18138737816042858⟩,
    ⟨0,6000000,1,261420883,20691550102682448⟩,
    ⟨0,6000000,6,124046373,20691550102682448⟩,
    ⟨1,5600000,3,362902369,15683106112088955⟩]⟩
def a3_10 : Scheme := ⟨347673145,[
    ⟨0,5900000,0,171362094,16114256724502275⟩,
    ⟨1,5600000,0,1603205508,14547591394752318⟩,
    ⟨2,5600000,0,200518300,46033449544807890⟩,
    ⟨2,5700000,0,99870850,47781986480503023⟩,
    ⟨3,5400000,0,144243160,42919242711104727⟩,
    ⟨3,5500000,0,49501469,44418490345558703⟩,
    ⟨0,5000000,2,92168188,13379834288205000⟩,
    ⟨0,5400000,1,43946521,14498315733405000⟩,
    ⟨0,5400000,4,43491154,14498315733405000⟩,
    ⟨0,5600000,1,121678040,15057556456005000⟩,
    ⟨0,5600000,2,315164822,15057556456005000⟩,
    ⟨0,5600000,3,193785125,15057556456005000⟩,
    ⟨0,5800000,1,98046621,15616797178605000⟩,
    ⟨0,5800000,2,315966429,15616797178605000⟩,
    ⟨0,5800000,4,481914326,15616797178605000⟩,
    ⟨0,5800000,6,1412647900,15616797178605000⟩,
    ⟨0,6000000,3,158125139,17330517097156890⟩,
    ⟨0,6000000,4,624019174,17330517097156890⟩,
    ⟨1,5200000,2,194759739,12282239949084381⟩,
    ⟨1,5400000,2,122889798,13160342439551898⟩,
    ⟨1,5400000,3,36237385,13160342439551898⟩,
    ⟨1,5600000,3,50397264,14547591394752318⟩]⟩
def a3_11 : Scheme := ⟨347673145,[
    ⟨1,5400000,0,382257021,11084599097357853⟩,
    ⟨1,5500000,0,1725143860,11793697712882613⟩,
    ⟨2,5500000,0,343434025,43145502894744339⟩,
    ⟨2,5600000,0,38535597,44613650157527843⟩,
    ⟨3,5600000,0,98887637,44613650157527843⟩,
    ⟨0,5600000,2,172188046,12648234026145000⟩,
    ⟨0,5800000,2,524986676,13117992021545000⟩,
    ⟨0,5800000,3,499555518,13117992021545000⟩,
    ⟨0,6000000,1,93645631,13587750016945000⟩,
    ⟨0,6000000,2,156236447,13587750016945000⟩,
    ⟨0,6000000,3,509591060,13587750016945000⟩,
    ⟨0,6000000,4,651520832,13587750016945000⟩,
    ⟨0,6200000,1,141633938,14580693013091463⟩,
    ⟨0,6400000,1,201085349,18052290720491463⟩]⟩
def a3_12 : Scheme := ⟨347673145,[
    ⟨2,8600000,0,83117958,838523184525000⟩,
    ⟨3,8600000,0,41974569,838523184525000⟩]⟩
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
def a4_0 : Scheme := ⟨294047426,[
    ⟨0,7000000,0,154404727,17679265561265000⟩,
    ⟨2,5500000,0,823492731,24730066475170000⟩,
    ⟨2,5600000,0,146295420,25197995831370000⟩,
    ⟨3,5900000,0,127858486,26601783899970000⟩,
    ⟨0,4200000,1,1290481832,10383474320065000⟩,
    ⟨0,4400000,1,281787260,10904602265865000⟩,
    ⟨0,4800000,1,814078798,11946858157465000⟩,
    ⟨0,5400000,1,963606124,13510241994865000⟩,
    ⟨0,5800000,1,452567266,14552497886465000⟩,
    ⟨0,6200000,7,442269549,15594753778065000⟩,
    ⟨0,6600000,4,333476829,16637009669665000⟩,
    ⟨0,6600000,5,315906822,16637009669665000⟩,
    ⟨0,6600000,7,442269549,16637009669665000⟩,
    ⟨0,6800000,5,317046173,17158137615465000⟩,
    ⟨0,6800000,7,442267939,17158137615465000⟩,
    ⟨0,7000000,5,390319904,17679265561265000⟩,
    ⟨0,7200000,5,403411332,18200393507065000⟩,
    ⟨0,7200000,6,1137264554,18200393507065000⟩,
    ⟨0,7800000,5,1147092245,21618792351394728⟩,
    ⟨1,6600000,1,1445809006,12346161669570000⟩,
    ⟨1,6600000,2,3161990,12346161669570000⟩,
    ⟨1,6800000,2,9833571,12732885605970000⟩,
    ⟨1,7000000,1,24393092,13119609542370000⟩,
    ⟨1,7000000,2,15091588,13119609542370000⟩]⟩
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
    card < 250220000000000000 := by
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
    card < 250220000000000000 := by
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

theorem spot3_12 : WindowRows.Booked 3 12087628 Interval.bill3 b3_12 :=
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
theorem aligned3_12 : record3_12.ok 3 12087628 b3_12 Interval.bill3 = true := by decide +kernel
end Iris71.Certificate.Corridor.Auction
end UnitQuinticCut3N2
