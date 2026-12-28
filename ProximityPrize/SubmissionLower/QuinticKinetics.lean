import ProximityPrize.SubmissionLower.Sky034
set_option linter.all false
set_option Elab.async false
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
