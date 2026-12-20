import ProximityPrize.SubmissionLower.Plucker25PLocal
import ProximityPrize.SubmissionLower.SliceScore7049
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Plucker.Sliced
open Finset
open scoped BigOperators
noncomputable section

open Koala6971.Order2 (TrueSource2)
open Koala7000.TriNodeRank (TriSupport)

set_option maxSynthPendingDepth 16 in
theorem localBest (F : Type) [Field F] (i : Fin 2)
    (B L D w t u g : ℕ) (a b c' : F) (hb : b ≠ 0) (k : Fin (w + L)) :
    ∃ (m : ℕ) (vecs : Fin m → SimplePoleKer F i B L D w t u g a b c'),
      best B L D w t u g k.1 ≤ m ∧
      LinearIndependent F vecs ∧
      ∀ idx e aX s, sourceCoeff2 (vecs idx).1.1 e aX s ≠ 0 →
        aX + w = k.1 + (e 1 + 2 * e 2) := by
  obtain ⟨d,hd,eq⟩ := Finset.exists_mem_eq_sup (Finset.range (D+1))
    ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ (value B L w t u g k.1)
  rw [Finset.mem_range] at hd
  have hsub : SingleSeedSlice F i B L d w t u ≤ SingleSeedSlice F i B L D w t u := by
    intro P hp e y s h
    obtain ⟨⟨he,h1,h2,h3⟩,rest⟩ := hp e y s h
    exact ⟨⟨he.trans (Nat.le_of_lt_succ hd),h1,h2,h3⟩,rest⟩
  let incl : SimplePoleKer F i B L d w t u g a b c' →ₗ[F] SimplePoleKer F i B L D w t u g a b c' :=
    { toFun := fun v => ⟨Submodule.inclusion hsub v.val,v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : LinearMap.ker incl = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y h
    exact Subtype.ext (Submodule.inclusion_injective hsub (congrArg Subtype.val h))
  obtain ⟨m,v,hm,hli,hs⟩ := simple_pole_grade_kernel_ge F i B L d w t u g a b c' hb k
  exact ⟨m, incl ∘ v, eq.le.trans hm, hli.map' incl hk, hs⟩

set_option maxSynthPendingDepth 16 in
theorem localSum (F : Type) [Field F] (i : Fin 2)
    (B L D w t u g : ℕ) (a b c' : F) (hb : b ≠ 0) :
    total B L D w t u g ≤ Module.finrank F (SimplePoleKer F i B L D w t u g a b c') := by
  classical
  -- Combine all grades `k : Fin (w + L)` into ONE linearly independent family!
  choose mG vecsG hmG hliG hsuppG using fun k : Fin (w + L) =>
    localBest F i B L D w t u g a b c' hb k
  let AllIdx := Σ k : Fin (w + L), Fin (mG k)
  let allVecs : AllIdx → SimplePoleKer F i B L D w t u g a b c' := fun p => vecsG p.1 p.2
  let toAmb : SimplePoleKer F i B L D w t u g a b c' →ₗ[F] TrueSource2 F :=
    (SingleSeedSlice F i B L D w t u).subtype.comp (SimplePoleKer F i B L D w t u g a b c').subtype
  have hli_amb : LinearIndependent F (toAmb ∘ allVecs) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    -- Slice `hc` by grade `k = p.1`: distinct grades have disjoint `(e, aX)` supports!
    have hk0 : ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j) = 0 := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
      rw [show (((∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j)).coeff e).coeff aX).coeff sv =
          ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ * sourceCoeff2 (vecsG p.1 j).1.1 e aX sv from by
        simp only [toAmb, LinearMap.comp_apply, Submodule.coe_subtype, sourceCoeff2, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]]
      rw [show (((0 : TrueSource2 F).coeff e).coeff aX).coeff sv = 0 from by simp]
      by_cases hgr : aX + w = p.1.1 + (e 1 + 2 * e 2)
      · have hval := congrArg (fun P : TrueSource2 F => sourceCoeff2 P e aX sv) hc
        rw [show sourceCoeff2 (∑ q : AllIdx, c q • (toAmb ∘ allVecs) q) e aX sv =
            ∑ q : AllIdx, c q * sourceCoeff2 (vecsG q.1 q.2).1.1 e aX sv from by
          simp only [sourceCoeff2, Function.comp_apply, toAmb, LinearMap.comp_apply,
            Submodule.coe_subtype, allVecs, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]] at hval
        rw [show sourceCoeff2 (0 : TrueSource2 F) e aX sv = 0 from by simp [sourceCoeff2]] at hval
        rw [Fintype.sum_sigma] at hval
        rw [Finset.sum_eq_single p.1] at hval
        · exact hval
        · intro k' _ hkne
          apply Finset.sum_eq_zero; intro j _
          have h0 : sourceCoeff2 (vecsG k' j).1.1 e aX sv = 0 := by
            by_contra hnz
            exact hkne (Fin.ext (by have := hsuppG k' j e aX sv hnz; omega))
          rw [h0, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · apply Finset.sum_eq_zero; intro j _
        have h0 : sourceCoeff2 (vecsG p.1 j).1.1 e aX sv = 0 := by
          by_contra hnz; exact hgr (hsuppG p.1 j e aX sv hnz)
        rw [h0, mul_zero]
    have hker_toAmb : LinearMap.ker toAmb = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y h; exact Subtype.ext (Subtype.ext h)
    have hliG_amb : LinearIndependent F (fun j => toAmb (vecsG p.1 j)) :=
      (hliG p.1).map' toAmb hker_toAmb
    exact Fintype.linearIndependent_iff.mp hliG_amb (fun j => c ⟨p.1, j⟩) hk0 p.2
  have hli_all : LinearIndependent F allVecs := hli_amb.of_comp toAmb
  haveI : Module.Finite F (SingleSeedSlice F i B L D w t u) :=
    finite_singleSeedSlice F i B L D w t u
  haveI : IsNoetherian F (SingleSeedSlice F i B L D w t u) :=
    isNoetherian_of_isNoetherianRing_of_finite F _
  haveI : Module.Finite F (SimplePoleKer F i B L D w t u g a b c') :=
    Module.Finite.of_injective (SimplePoleKer F i B L D w t u g a b c').subtype Subtype.val_injective
  have hcard_le : Fintype.card AllIdx ≤ Module.finrank F (SimplePoleKer F i B L D w t u g a b c') :=
    hli_all.fintype_card_le_finrank
  refine le_trans ?_ hcard_le
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (w + L)))) (fun k _ => hmG k)
  rw [Fin.sum_univ_eq_sum_range] at h
  exact h
end
end Koala7000.Plucker.Sliced
