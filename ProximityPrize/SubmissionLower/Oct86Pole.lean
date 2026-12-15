import ProximityPrize.SubmissionLower.Oct86Physical

/- Simultaneous total/axis truncation in the local coefficient test.
   We adapt the construction in KoalaRectPole (R6960HelperPrefix) with
   the SeedWindow bound of HighCore82258Source on the same tests. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 22
set_option backward.isDefEq.respectTransparency false
namespace Oct86
noncomputable section
open KoalaRectPole (RectSupport rectWindow rect_combination rect_map polynomialTest_rect Balanced balanced_deformation)
open P1_7_1_1 (polynomialTest_window)
open Polynomial
open K1_14 (Shape)
open K1_14_1 (jetConstant otherBlock)
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount groupedPoleMoment poleRows)
open P1_7_1_1 (Column Offset Pivot bounded_pole_minors firstJet input
  outputLength pascal_spans poleMatrix polynomialTest polynomialTests_to_poleMatrix rowIndex rowIndex_sum)
open scoped BigOperators Matrix Polynomial
open P1_7_1_1 (polynomialTest_apply side_degrees)
def LocalTests : Prop :=
  ∀ (F : Type) [Field F] [CharP F K1.p] (s : Shape),
    s.B < K1.p → ∀ (U : Fin 2 → ℕ) (H : (Polynomial F)) (lift : (Polynomial (SeedFrac F)))
      (α : F) (side : Fin 2) (a b c : F),
      H.eval α = 0 → H.derivative.eval α ≠ 0 → b ≠ 0 →
      lift.eval (algebraMap F (SeedFrac F) α) = residue side a b c →
      ∃ d : Fin (poleRows s) → ℕ,
        (∑ r, d r) ≤ groupedPoleMoment s.B s.J ∧
        ∃ tests : Fin (poleRows s) → TrueSource F →ₗ[F] Seed F,
          (∀ r P, RectSupport U P → Shaped s P → rectWindow U (d r) side (tests r P) ∧ SeedWindow s.U (d r) side (tests r P)) ∧
          ∀ P, Shaped s P → (∀ r, tests r P = 0) →
            (jetConstant ((Polynomial.X (R := SeedFrac F) -
                Polynomial.C (algebraMap F (SeedFrac F) α)) ^ (s.B+s.J)) :
              JetPolys (SeedFrac F)) ∣ forward H lift P

theorem local_of_children (hLocal : P1_7_1_1.c1) (hBasis : P1_7_1_1.c2) : LocalTests := by
  classical
  intro F _ _ s _ U H lift α side a b c hH _ hb hz
  have hRows (t : Offset s) :=
    hBasis F (Pivot s t) (Column s t) _ _ (bounded_pole_minors F s t a b c hb)
  choose Q L d hL hdeg hsum using hRows
  let tests (t : Offset s) (r : Pivot s t) := polynomialTest α side (Q t r)
  let e := rowIndex s
  refine ⟨fun k => d (e k).1 (e k).2, rowIndex_sum s d hsum,
    fun k => tests (e k).1 (e k).2, ?_, ?_⟩
  · intro k P hP hS
    exact ⟨polynomialTest_rect α side _ (hdeg _ _) hP, polynomialTest_window α side _ (hdeg _ _) hS⟩
  · intro P hP hzero
    have ht (t : Offset s) (r : Pivot s t) : tests t r P = 0 := by
      let testAt (k : Σ t : Offset s, Pivot s t) := tests k.1 k.2 P
      have hk : testAt (e (e.symm ⟨t, r⟩)) = 0 := hzero (e.symm ⟨t, r⟩)
      rw [e.apply_symm_apply] at hk
      exact hk
    let z := residue side a b c
    have hslots := hLocal F s α z
      (fun t q => pascal_spans (SeedFrac F) (firstJet s t) (columnCount s.B s.J t.val q.val)
        (outputLength s t q)) P hP
      (fun t => polynomialTests_to_poleMatrix t α side a b c P (Q t) (L t) (hL t) (ht t))
    have hd := K1_14_1_7_2_2.proof F s (localSlots s α z P) hslots
    rw [← K1_14_1_7_2_1.proof F s α z P hP] at hd
    exact transfer_dvd H lift α z (s.B+s.J) P hH hz
      (linear_pole_dvd α z (s.B+s.J) P hd)

theorem local_tests : LocalTests :=
  local_of_children P1_7_1_1_1.proof P1_7_1_1_2.proof

open Polynomial
open K1_14 (L Shape)
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open P1 (K I)
open P1_7_1 (groupedPoleMoment poleRows)
open scoped BigOperators Polynomial
open K1_14_1_7 (poleTest_of_local)

def poleDebit (h : ℕ) (s : Shape) (U : Fin 2 → ℕ) : ℕ :=
  2*h * poleRows s * (area s.U U) +
    h * (U 0 + U 1 + 2) * groupedPoleMoment s.B s.J


private abbrev Slots (t : ℕ) (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :=
  Index (t+d) (fun z => U z + if z = side then d else 0)

private theorem read_rect_window (F : Type) [Field F] (t : ℕ) (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :
    ∃ read : Seed F →ₗ[F] (Slots t U d side → F),
      ∀ g, rectWindow U d side g ∧ SeedWindow t d side g → read g = 0 → g = 0 := by
  let read : Seed F →ₗ[F] (Slots t U d side → F) :=
    LinearMap.pi fun k => MvPolynomial.lcoeff F (expo k)
  refine ⟨read, ?_⟩
  intro g hg hzero
  apply MvPolynomial.ext
  intro e
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hn
  have he (z : Fin 2) : e z ≤ U z + if z = side then d else 0 :=
    (MvPolynomial.le_degreeOf_of_mem_support z (MvPolynomial.mem_support_iff.mpr hn)).trans (hg.1 z)
  have ht : e 0 + e 1 ≤ t+d := by
    have := (hg.2 e hn).2
    fin_cases side <;> simpa [otherBlock, add_comm] using this
  let k : Slots t U d side := ⟨fun z => ⟨e z, Nat.lt_succ_of_le (he z)⟩, ht⟩
  have hz := congrFun hzero k
  change g.coeff (Finsupp.equivFunOnFinite.symm (fun z => e z)) = 0 at hz
  exact hn ((Finsupp.equivFunOnFinite.symm_apply_apply e) ▸ hz)

private theorem slots_card (t : ℕ) (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) (hu : ∀ i, U i ≤ t) :
    Fintype.card (Slots t U d side) =
      area t U + (U (otherBlock side) + 1) * d := by
  rw [idx_card,area,area]
  fin_cases side
  · simpa [otherBlock] using area3_lift t (U 0) (U 1) d (hu 1)
  · simp only [Fin.isValue, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte, add_zero, otherBlock]
    rw [area3_comm (t+d),area3_comm t]
    exact area3_lift t _ _ _ (hu 0)

private abbrev ScalarRows {h : ℕ} (s : Shape) (U : Fin 2 → ℕ)
    (side : Fin (2*h) → Fin 2) (d : Fin (2*h) → Fin (poleRows s) → ℕ) :=
  Σ t : Fin (2*h), Σ r : Fin (poleRows s), Slots s.U U (d t r) (side t)

private theorem scalar_rows_card_le {h : ℕ} {F : Type} [Field F] {H : (Polynomial F)}
    {lift : (Polynomial (SeedFrac F))} (G : SimplePoles h H lift) (hG : Balanced G) (s : Shape)
    (U : Fin 2 → ℕ) (hu : ∀ i, U i ≤ s.U) (d : Fin (2*h) → Fin (poleRows s) → ℕ)
    (hd : ∀ t, (∑ r, d t r) ≤ groupedPoleMoment s.B s.J) :
    Fintype.card (ScalarRows s U G.side d) ≤ poleDebit h s U := by
  classical
  simp only [ScalarRows, Fintype.card_sigma, slots_card _ _ _ _ hu]
  let base := area s.U U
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

private theorem simple_rank_le {F ι : Type} [Field F] [CharP F K1.p] [Fintype ι] {h : ℕ}
    {H : (Polynomial F)} {lift : (Polynomial (SeedFrac F))} (G : SimplePoles h H lift) (hG : Balanced G)
    (s : Shape) (hs : s.B < K1.p) (U : Fin 2 → ℕ) (hu : ∀ i, U i ≤ s.U) (P : ι → TrueSource F)
    (hP : ∀ k, Shaped s (P k)) (hrect : ∀ k, RectSupport U (P k))
    {n : ℕ} (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest s H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ poleDebit h s U := by
  classical
  have ht (t : Fin (2*h)) := local_tests F s hs U H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
    (G.vanishes t) (G.simple t) (G.b_ne t) (G.centre t)
  choose d hd tests hwindow htest using ht
  have hread (t : Fin (2*h)) (r : Fin (poleRows s)) := read_rect_window F s.U U (d t r) (G.side t)
  choose read hread using hread
  let f : (ι → F) →ₗ[F] (ScalarRows s U G.side d → F) :=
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
    apply hread t r _ (hwindow t r _ (rect_combination hrect v) (shaped_combination hP v))
    funext k
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨t, r, k⟩
  have hn := Submodule.finrank_mono hker
  have hr : Module.finrank F (LinearMap.range f) ≤ poleDebit h s U := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi]
    exact scalar_rows_card_le G hG s U hu d hd
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

/-- The pole debit for a seed rectangle inside the contacted source space. -/
theorem pole_bound {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (hs : s.B < K1.p) (W : ℕ)
    (U : Fin 2 → ℕ) (hu : ∀ i, U i ≤ s.U) (R : Submodule L Source) (hR : ∀ P ∈ R, RectSupport U P) :
    Module.finrank L (contacted h word s W ⊓ R : Submodule L Source) ≤ poleDebit h s U +
      Module.finrank L (complete Crt word s W ⊓ R : Submodule L Source) := by
  classical
  obtain ⟨E, hE⟩ := balanced_deformation hpos hchar D Crt
  let A : Submodule L Source := contacted h word s W ⊓ R
  let B : Submodule L Source := complete Crt word s W ⊓ R
  let _ : Module.Finite L (contacted h word s W) := contacted_finite h word s W
  let hA : A ≤ contacted h word s W := inf_le_left
  let _ : Module.Finite L A := Module.Finite.of_injective
    (Submodule.inclusion hA) (Submodule.inclusion_injective hA)
  let hBA : B ≤ A := inf_le_inf inf_le_left le_rfl
  let _ : Module.Finite L B := Module.Finite.of_injective
    (Submodule.inclusion hBA) (Submodule.inclusion_injective hBA)
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source := fun k => basis k
  have hP (k : Fin d) : Shaped s (P k) := contacted_shaped (basis k).property.1
  have hrect (k : Fin d) : RectSupport U (P k) := hR _ (basis k).property.2
  obtain ⟨n, M, hspecial, hg⟩ := K1_14_1_7_4.proof E s (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  let _ : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  let _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (f := embed) (generic_injective.comp Polynomial.C_injective) K1.p
  have hgen := simple_rank_le E.genericPoles hE s hs U hu _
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


end

open KoalaRect (rectComplete rectEvaluated rectContacted seedSupport rectTelescope)
open K1 (I)
open K1_14 (L Shape)
open K1_14_1 (CRTLift PoleData)
open P1_7_1 (groupedPoleMoment poleRows)

theorem rectPole_bound {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (hs : s.B < K1.p) (W : ℕ)
    (U : Fin 2 → ℕ) (hu : ∀ i, U i ≤ s.U) :
    Module.finrank L (rectContacted h word s W U) ≤
      2*h * poleRows s * area s.U U + h * (U 0 + U 1 + 2) * groupedPoleMoment s.B s.J +
        Module.finrank L (rectComplete Crt word s W U) :=
  pole_bound hpos hchar Crt word s hs W U hu (seedSupport U) (fun _ hp => hp)
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Equation Shape shapeSum seedHasse)
open K1_14_1
open K1_14_3 (Surface Parent ProjectedProduct OrderAt)
open P1_7_1 (poleRows nodeRows groupedPoleMoment)
open scoped BigOperators


def rectDebit (t h nodes moment : ℕ) (U : Fin 2 → ℕ) :=
  area t U * nodes + h * (U 0 + U 1 + 2) * moment

theorem rectRankFloor {h : ℕ} (hpos : 0 < h) (hraw : h ≤ 131070) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ)
    (U : Fin 2 → ℕ) (hbox : ∀ i, U i ≤ s.U) (hs : s.B < K1.p) (hw : rawWidthCond h s W)
    {nodes moment : ℕ} (hnodes : nodeRows s ≤ nodes) (hmoment : groupedPoleMoment s.B s.J ≤ moment) :
    area s.U U * shapeSum s (fun q j => W+1+j-q*(131071-h)) ≤
      rectDebit s.U h nodes moment U + ∑ t ∈ range (W+1), Module.finrank FX (rectEvaluated Crt word s t U) := by
  have hvol := rectAmbient_volume h s W U (hraw.trans (by decide)) hw
  have hphys := rectPhysical_bound h word s W U
  have hpole := rectPole_bound hpos hchar Crt word s hs W U hbox
  have hsum := rectTelescope hraw Crt word s W U
  have hm := Nat.mul_le_mul_left (h*(U 0+U 1+2)) hmoment
  have hn := Nat.mul_le_mul_left (area s.U U) hnodes
  rw [show 2*h*poleRows s*area s.U U = 2*h*area s.U U*poleRows s by ring] at hpole
  unfold rectDebit
  omega

end Oct86
