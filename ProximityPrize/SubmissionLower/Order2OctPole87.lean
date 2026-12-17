import ProximityPrize.SubmissionLower.LowProbes89
import ProximityPrize.SubmissionLower.Oct86Count
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

open Oct86
private abbrev Slots (t : ℕ) (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :=
  Index (t+d) (fun z => U z + if z = side then d else 0)

private theorem read_rect_window (F : Type) [Field F] (t : ℕ) (U : Fin 2 → ℕ) (d : ℕ) (side : Fin 2) :
    ∃ read : Seed F →ₗ[F] (Slots t U d side → F),
      ∀ g, (∀u,g.coeff u ≠ 0 → ∀i,u i ≤ U i + if i=side then d else 0) ∧ SeedWindow t d side g → read g = 0 → g = 0 := by
  let read : Seed F →ₗ[F] (Slots t U d side → F) :=
    LinearMap.pi fun k => MvPolynomial.lcoeff F (expo k)
  refine ⟨read, ?_⟩
  intro g hg hzero
  apply MvPolynomial.ext
  intro e
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hn
  have he (z : Fin 2) : e z ≤ U z + if z = side then d else 0 :=
    hg.1 e hn z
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


private abbrev ScalarRows87 (h B J U x : ℕ) (side : Fin (2*h) → Fin 2) :=
  Σ t : Fin (2*h), Σ r : LocalRows91 B J, Slots U (fun _ => x) (probeDegree91 r) (side t)

private theorem scalarRows87_card (h B J U x : ℕ) (hx:x≤U) (side : Fin (2*h) → Fin 2) :
    Fintype.card (ScalarRows87 h B J U x side) =
      2*h*poleRows2 B J*area3 U x x + 2*h*(area3 U x x * extra91 B J + (x+1)*moment89 B J) := by
  simp only [ScalarRows87,Fintype.card_sigma]
  have hu : ∀ i:Fin 2, x ≤ U := fun _ => hx
  have hh (t:Fin (2*h)) (r : LocalRows91 B J) :=
    slots_card U (fun _ => x) (probeDegree91 r) (side t) hu
  simp_rw [hh]
  have hi : (∑ _r:LocalRows91 B J, (area U (fun _ => x) + (x+1)*(probeDegree91 _r))) =
    (poleRows2 B J + extra91 B J)*area3 U x x + (x+1)*moment89 B J := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,Finset.card_univ,
        card_localRows91, sum_probeDegree91, smul_eq_mul];rfl
  simp only [hi,Finset.sum_const, Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

private theorem simple_rank_le87 {F ι : Type} [Field F] [Fintype ι] {xcap:ℕ} {h B J U : ℕ}
    {H : Polynomial F} {lift : Polynomial (SeedFrac F)} (G : SimplePoles h H lift)
    (P : ι → TrueSource2 F) (hP : ∀ k, Shaped2 B J U (P k)) (hx : xcap ≤ U) (hc : ∀k,Clipped2 xcap (P k)) {n : ℕ}
    (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest2 B J H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ 2*h*poleRows2 B J*area3 U xcap xcap + 2*h*(area3 U xcap xcap * extra91 B J + (xcap+1)*moment89 B J) := by
  classical
  have hread (t : Fin (2 * h)) (r : LocalRows91 B J) :=
    read_rect_window F U (fun _ => xcap) (probeDegree91 r) (G.side t)
  choose read hread using hread
  let f : (ι → F) →ₗ[F] (ScalarRows87 h B J U xcap G.side → F) :=
    LinearMap.pi fun x =>
      ((LinearMap.proj x.2.2).comp (read x.1 x.2.1)).comp
        ((reduced91 (G.root x.1) (G.side x.1) (G.a x.1) (G.b x.1) (G.c x.1) x.2.1).comp
          (Fintype.linearCombination F P))
  have hker : LinearMap.ker f ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply (hM v).mpr
    apply poleTest2_of_local B J G
    intro t
    have hv' := shaped2_combination hP v
    apply local_pole_tests2 B J U H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
      (G.vanishes t) (G.b_ne t) (G.centre t) hv'
    apply reduced91_sufficient
    intro r
    apply hread t r _ (reduced91_bounded (G.root t) (G.side t) (G.a t) (G.b t) (G.c t) r hv' (clipped2_combination hc v))
    funext k
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨t, r, k⟩
  have hn := Submodule.finrank_mono hker
  have hr : Module.finrank F (LinearMap.range f) ≤
      2*h*poleRows2 B J*area3 U xcap xcap + 2*h*(area3 U xcap xcap * extra91 B J + (xcap+1)*moment89 B J) := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi, scalarRows87_card _ _ _ _ _ hx]
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

theorem pole_clip87 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (m B J U W xcap : ℕ)
    (hx : xcap ≤ U) (A : Submodule L Source2) [Module.Finite L A]
    (ha : A ≤ contacted2 h word m B J U W) (hc : ∀P∈A,Clipped2 xcap P) :
    Module.finrank L A ≤
      2*h*poleRows2 B J*area3 U xcap xcap + 2*h*(area3 U xcap xcap * extra91 B J + (xcap+1)*moment89 B J) +
        Module.finrank L (complete2 Crt word m B J U W) := by
  classical
  obtain ⟨E⟩ := regular_deformation hpos hchar D Crt
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source2 := fun k => basis k
  have hP (k : Fin d) : Shaped2 B J U (P k) := contacted2_shaped2 (ha (basis k).property)
  obtain ⟨n, M, hspecial, hgeneric⟩ := deformation_matrix2 E (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  have hgen := simple_rank_le87 E.genericPoles
    (fun k => mapSource2 embed (P k)) (fun k => shaped2_map embed (hP k)) hx (fun k => clipped2_map embed (hc _ (basis k).property)) _ hgeneric
  have hrank := (specialization_rank_le M).trans hgen
  let f := (M.map specialPoint).mulVecLin
  have hf : ∀ v : Fin d → L,
      Fintype.linearCombination L P v = ((basis.equivFun.symm v : A) : Source2) := by
    intro v
    rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    symm
    simpa only [map_smul, Submodule.subtype_apply, P] using
      map_sum A.subtype (fun k => v k • basis k) Finset.univ
  have hker_le : Module.finrank L (LinearMap.ker f) ≤
      Module.finrank L (complete2 Crt word m B J U W) := by
    let g : LinearMap.ker f →ₗ[L] complete2 Crt word m B J U W :=
      { toFun := fun v =>
          ⟨((basis.equivFun.symm v.1 : A) : Source2),
            ha (basis.equivFun.symm v.1).property,
            (poleTest2_iff_mem_poleSpace2 Crt _).mp (by
              rw [← hf v.1]
              exact (hspecial v.1).mp (LinearMap.mem_ker.mp v.2))⟩
        map_add' := fun u v => by
          apply Subtype.ext
          change ((basis.equivFun.symm (u.1 + v.1) : A) : Source2) = _
          rw [map_add]; rfl
        map_smul' := fun c v => by
          apply Subtype.ext
          change ((basis.equivFun.symm (c • v.1) : A) : Source2) = _
          rw [map_smul]; rfl }
    have hinj : Function.Injective g := by
      intro u v huv
      apply Subtype.ext
      apply basis.equivFun.symm.injective
      apply Subtype.ext
      exact congrArg (fun x : complete2 Crt word m B J U W => (x : Source2)) huv
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hdim := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  change d ≤ _
  have hrf : Module.finrank L (LinearMap.range f) = (M.map specialPoint).rank := rfl
  omega


end
end Koala6971.Order2

