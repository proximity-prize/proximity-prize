import ProximityPrize.SubmissionLower.ProofFullScalar7054
import ProximityPrize.SubmissionLower.ProofSlimCut7054
import ProximityPrize.SubmissionLower.ProofRectSection7054
import ProximityPrize.SubmissionLower.ProofRectRankAt7054
import ProximityPrize.SubmissionLower.ProofRectRoofSingle7054
import ProximityPrize.SubmissionLower.ProofRectMetricViewWiden7054
import ProximityPrize.SubmissionLower.ProofRectMetricPoolSurface7054
import ProximityPrize.SubmissionLower.ProofFullRounded7054

set_option autoImplicit false
set_option Elab.async false

section FullClearLine7054

set_option maxHeartbeats 940000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Value
noncomputable section

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (label_injective one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (selectedJet selected_jet_7034 Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)

open Koala7034 (onPlane onPlane_fixed surface surface_mem surface_prime surface_min
  surface_proper surface_cut_degrees coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (filteredJet filtered_jet_7054)


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective toPoly3Z_aeval_X3 mem_map_toPoly3Z_iff)
open Slim
variable {n : ℕ} {C : Ideal Poly4}

lemma clear_line {g : Poly3Z} (hg : g ∈ room (box n 0)) :
    ∃ (d : Polynomial BaseField) (f : Poly4),
      d ≠ 0 ∧ (f.degreeOf 1 = 0 ∧ f.degreeOf 2 = 0 ∧ f.degreeOf 0 ≤ n) ∧ toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d) * g = toPoly3Z f := by
  classical
  let ι : Polynomial BaseField →+* RatZ := algebraMap (Polynomial BaseField) RatZ
  have hrat : ∀ q : RatZ, ∃ (n d : Polynomial BaseField), d ≠ 0 ∧ ι d * q = ι n := fun q => by
    obtain ⟨⟨n, d⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial BaseField)) q
    refine ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, ?_⟩
    rw [mul_comm]; exact hq
  choose numOf denOf hden_ne hden_eq using fun m : Fin 3 →₀ ℕ => hrat (g.coeff m)
  let d : Polynomial BaseField := ∏ m ∈ g.support, denOf m
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden_ne m
  let f : Poly4 := ∑ m ∈ g.support,
    Polynomial.aeval (MvPolynomial.X 3) (numOf m * ∏ k ∈ g.support.erase m, denOf k) *
      ((MvPolynomial.X 0) ^ (m 0) * (MvPolynomial.X 1) ^ (m 1) * (MvPolynomial.X 2) ^ (m 2))
  have h3 (p : Polynomial BaseField) (i : Fin 4) (hi : i ≠ 3) :
      (Polynomial.aeval (MvPolynomial.X 3) p : Poly4).degreeOf i ≤ 0 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    rw [Algebra.smul_def,algebraMap_eq]
    exact (degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C,degreeOf_X_pow_of_ne k hi])
  have hh (i : Fin 4) (hi : i ≠ 3) : f.degreeOf i ≤ if i = 0 then n else 0 := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    have hy := room_iff.mp hg m hm
    change m 2 ≤ 0 ∧ m 1 + m 2 ≤ 0 ∧ m 1 + 2*m 2 ≤ 0 ∧ m 0 + m 1 + m 2 ≤ n at hy
    rw [show m 1 = 0 by omega, show m 2 = 0 by omega,pow_zero,pow_zero,mul_one,mul_one]
    refine (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add (h3 _ _ hi) (degreeOf_pow_le _ _ _)).trans ?_)
    rw [degreeOf_X]
    split <;> simp_all <;> omega
  refine ⟨d, f, hd_ne, ⟨Nat.eq_zero_of_le_zero (hh 1 (by decide)),
    Nat.eq_zero_of_le_zero (hh 2 (by decide)),hh 0 (by decide)⟩,?_⟩
  rw [toPoly3Z_aeval_X3]
  conv_lhs => rw [g.as_sum, Finset.mul_sum]
  dsimp only [f]; rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, toPoly3Z_aeval_X3, MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _), Fin.prod_univ_three]
  simp only [map_mul, map_pow, toPoly3Z, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [← mul_assoc, ← MvPolynomial.C_mul]
  congr 1; congr 1
  have hd_split : d = (∏ k ∈ g.support.erase m, denOf k) * denOf m := by
    dsimp only [d]; rw [mul_comm, Finset.mul_prod_erase _ _ hm]
  rw [← MvPolynomial.C_mul]
  congr 1
  rw [hd_split, map_mul, mul_assoc, hden_eq m, mul_comm]


end
end Koala7054.Value

end FullClearLine7054

section FullLinePrice7054

set_option maxHeartbeats 670000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Value
noncomputable section

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (label_injective one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (selectedJet selected_jet_7034 Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)

open Koala7034 (onPlane onPlane_fixed surface surface_mem surface_prime surface_min
  surface_proper surface_cut_degrees coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (filteredJet filtered_jet_7054)


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_injective toPoly3Z_aeval_X3 mem_map_toPoly3Z_iff)
open Slim
variable {n : ℕ} {C : Ideal Poly4}

theorem projection_aux {C : Ideal Poly4} (hC : C.IsPrime) (hd : DimLE4 C 1)
    (hz : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C)
    {g : Poly3Z} (hg : g ∈ room (box n 0)) (hn : g ≠ 0) (hm : g ∈ C.map toPoly3Z) :
    ∃ f : Poly4, Irreducible f ∧ f ∈ C ∧ f.degreeOf 1 = 0 ∧ f.degreeOf 2 = 0 ∧
      f.degreeOf 0 ≤ n ∧ (f.degreeOf 3 : ℚ) ≤ curveDeg4 C Y0Class4 := by
  obtain ⟨d,P,hdn,⟨h1,h2,h0⟩,he⟩ := clear_line hg
  have hPc := (mem_map_toPoly3Z_iff hC hz P).mp
    (he ▸ (C.map toPoly3Z).mul_mem_left (toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d)) hm)
  have ha : toPoly3Z (Polynomial.aeval (MvPolynomial.X 3) d) ≠ 0 := by
    rw [←map_zero toPoly3Z]
    apply toPoly3Z_injective.ne
    intro h
    exact hz d hdn (h.symm ▸ C.zero_mem)
  have hP : P ≠ 0 := fun h => (mul_ne_zero ha hn) (by rw [he,h,map_zero])
  obtain ⟨f,hf,hfc,hfp⟩ := prime_part hC P hP hPc
  have h1f := Nat.eq_zero_of_le_zero ((degreeOf_part hP hfp 1).trans h1.le)
  have h2f := Nat.eq_zero_of_le_zero ((degreeOf_part hP hfp 2).trans h2.le)
  refine ⟨f,hf,hfc,h1f,h2f,(degreeOf_part hP hfp 0).trans h0,?_⟩
  by_contra! hbad
  have hpos : 0 < f.degreeOf 3 := by
    have hnn : 0 ≤ curveDeg4 C Y0Class4 := mixedDeg4_nonneg _ C {0} (by simpa using hd)
    exact_mod_cast hnn.trans_lt hbad
  obtain ⟨Q,hQc,hQ,h1q,h2q,h3q⟩ := bi_relation 0 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) Y0Class4 chamber4_Y0 hasCap4_X_0 hC hd hpos hbad
  have hmem : Q ∈ scalarCurve f := by
    rw [← scalar_ker hC hz hf h1f h2f hfc]
    change scalarMap Q ∈ C
    rwa [scalar_fixed h1q h2q]
  have hdiv := (scalar_mem (scalar_fixed h1f h2f) Q).mp hmem
  rw [scalar_fixed h1q h2q] at hdiv
  exact h3q.not_ge (degreeOf_part hQ hdiv 3)



end
end Koala7054.Value

end FullLinePrice7054

section FullLineValue7054

set_option maxHeartbeats 880000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Value
noncomputable section

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (label_injective one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (selectedJet selected_jet_7034 Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)

open Koala7034 (onPlane onPlane_fixed surface surface_mem surface_prime surface_min
  surface_proper surface_cut_degrees coordinate_free selZ_inj selY_inj)
open Koala7014.IsolatedJet22J (filteredJet filtered_jet_7054)

theorem bound_line {u del} (M : P1.ModelAt 35387 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178914 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4248)
    {f : Poly4} (hf : Irreducible f) (h1 : f.degreeOf 1 = 0) (h2 : f.degreeOf 2 = 0)
    {n : ℕ} (hn : 1 ≤ n) (hfn : f.degreeOf 0 ≤ n) (hsmall : n < p7000)
    (heps : 1000 * lamMode1 178914 (131071 + M.overhead.toNat) (plain n) < 129 * p7000)
    {Δ : Finset K} (hs : Δ ⊆ Γ) {J : Ideal Poly4} (hJ : J.IsPrime) (hj : f ∈ J)
    (hz₀ : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) p ∉ J)
    (hy₀ : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) p ∉ J)
    (hv : ∀ γ ∈ Δ, MvPolynomial.eval (jetPoint M F γ) f = 0) :
    10000 * (Δ.card : ℚ) ≤ (Kcost1 178914 (131071 + M.overhead.toNat) (plain n) : ℚ) *
      (n * (f.degreeOf 3 : ℚ)) := by
  have hfix := scalar_fixed h1 h2
  have hp := onPlane_fixed h2
  let C := scalarCurve f
  have hc : C.IsPrime := scalar_prime hf hfix
  have hd := scalar_dim hf hp hfix
  let Q := filteredJet false false M F
  have hall : ∀ γ ∈ Δ, C ≤ pointKer4 (Q γ) := by
    intro γ hγ P hP
    apply RingHom.mem_ker.mpr
    obtain ⟨w,hw⟩ := (scalar_mem hfix P).mp hP
    rw [scalar_vanish,hw,map_mul,hv γ hγ,zero_mul]
  have ha (i : Fin 4) (hi : scalarMap (MvPolynomial.X i) = MvPolynomial.X i)
      (h : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X i) p ∉ J)
      (p : Polynomial BaseField) (hp : p ≠ 0) : Polynomial.aeval (MvPolynomial.X i) p ∉ C := by
    unfold C
    rw [←scalar_ker hJ hz₀ hf h1 h2 hj]
    change scalarMap (Polynomial.aeval (MvPolynomial.X i) p) ∉ J
    rw [←Polynomial.aeval_algHom_apply,hi]
    exact h p hp
  have hz := ha 3 (by simp [scalarMap]) hz₀
  have hy := ha 0 (by simp [scalarMap]) hy₀
  obtain ⟨hu,hl⟩ := scalar_degs hf h1 h2 n
  have hdeg : curveDeg4 C UClass4 < (p7000 : ℚ) := hu.trans_lt (by exact_mod_cast hfn.trans_lt hsmall)
  have hm := scalar_min hf hfix
  have he : surface f ⊔ Ideal.span {MvPolynomial.X 1} =
      Ideal.span {MvPolynomial.X 2,f,MvPolynomial.X 1} := by
    unfold surface
    rw [Ideal.span_insert,Ideal.span_insert,Ideal.span_insert,sup_assoc]
  rw [he] at hm
  have hi := isolatedCurve22J_of_minimalPrime (plain_ch n) hn heps hc hd hz hy hdeg
    (s1 := (plain (f.degreeOf 0),f.degreeOf 3)) (s2 := (ray2,0))
    chamber4_J0 (plain_ch _) chamber4_ray2
    (by change 1 + f.degreeOf 0 + 1 ≤ n + 3;omega) (by change 1 + 0 + 1 ≤ 0 + 2;decide) (by change 1 + 0 + 0 ≤ 0 + 1;decide) (by change 2 + 0 + 1 ≤ 0 + 3;decide)
    hasCap4_X_2 (scalar_cap h1 h2) hasCap4_X_1 hm
  have hcount := filtered_jet_7054 false false M F hlo hhi (plain n) C (Or.inr rfl) (Or.inr rfl)
    hi Δ hs (fun γ hγ P hP => RingHom.mem_ker.mp (hall γ hγ hP))
  rw [deg4Cap_eq_curveDeg4 hd (plain_ch n)] at hcount
  push_cast at hcount
  exact hcount.trans (mul_le_mul_of_nonneg_left hl (by positivity))




end
end Koala7054.Value

end FullLineValue7054

section RectMetricLineLow7054

set_option maxHeartbeats 970000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance clearLineLow : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
open Value

lemma line_fare (hh : M.overhead ≤ 4248) :
    1000 * lamMode1 178914 (131071 + M.overhead.toNat) (plain 64) < 129 * p7000 ∧
    Kcost1 178914 (131071 + M.overhead.toNat) (plain 64) = 89000 := by
  have h : 1000 * lamMode1 178914 (131071 + M.overhead.toNat) (plain 64) ≤ 3000000000 := by
    simp only [lamMode1,plain,n7014]
    omega
  refine ⟨h.trans_lt (by decide),?_⟩
  let T := 129 * p7000
  let z := T - 1000 * lamMode1 178914 (131071 + M.overhead.toNat) (plain 64)
  have ht : T = 274861129857 := rfl
  have hl : 271000000000 ≤ z := by unfold z;omega
  have hu : z ≤ T := Nat.sub_le _ _
  unfold Kcost1
  apply max_eq_left
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (show 0 < z*z from mul_pos (by omega) (by omega))).mpr
  change 40000*T*(T+z)+z*z-1 < 89001*(z*z)
  have h₁ := Nat.mul_le_mul hl hl
  have h₂ := Nat.mul_le_mul_left (40000*T) (Nat.add_le_add_left hu T)
  rw [ht] at h₂ ⊢
  omega

lemma line_priced (hp : C.IsPrime) (hd : DimLE4 C 1)
    (hz : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) p ∉ C)
    (hy : ∀ p : Polynomial BaseField, p ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) p ∉ C)
    {g : Poly3Z} (hg : g ∈ room (Slim.box 64 0)) (hn : g ≠ 0) (hj : g ∈ C.map toPoly3Z) :
    PricedCurve M (plain 64) C := by
  refine ⟨hp,plain_ch _,?_⟩
  intro _ hm Γ F Δ hs hon
  obtain ⟨p,hp',hj',h1,h2,hf,hq⟩ := projection_aux hp hd hz hg hn hj
  have hv := bound_line M F hm.lo hm.hi hp' h1 h2 (by decide : 1 ≤ 64) hf
    (by decide) (line_fare hm.hi).1 hs hp hj' hz hy (fun γ hγ => by
      simpa only [MvPolynomial.aeval_eq_eval] using hon _ hγ p hj')
  have he : deg4Cap C (plain 64) = (64:ℚ) * curveDeg4 C Y0Class4 := by
    rw [deg4Cap_eq_curveDeg4 hd (plain_ch _)]
    exact curveDeg4_scale hd chamber4_Y0 64
  unfold Koala7054.Rect.cost
  rw [he]
  have hx := hv.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg 64)) (by positivity))
  norm_num at hx
  linarith only [hx]


end Ladder
end Rect

end
end Koala7054

end RectMetricLineLow7054

section RectMetricLineCap7054

set_option maxHeartbeats 740000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance clearLineCap : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Value

lemma Several.scalar (h : Several C) (hc : Chamber4 L) (hl : 64 ≤ L.1)
    {g : Poly3Z} {r : ℕ} (hg : g ∈ room (Slim.box r 0)) (hr : r ≤ 64) (hn : g ≠ 0)
    (hj : g ∈ C.map toPoly3Z) : PricedCurve M L C := by
  refine ⟨h.hp,hc,?_⟩
  intro rule hm Γ F Δ hs hon
  have hh : g ∈ room (Slim.box 64 0) := mem_box.mpr
    ⟨(mem_box.mp hg).1.trans hr,(mem_box.mp hg).2⟩
  have h0 := (line_priced h.hp h.dim h.dz h.dy hh hn hj).bound rule hm F hs hon
  refine h0.trans (mul_le_mul ?_ ?_ ?_ (cost_nn M L))
  · unfold Koala7054.Rect.cost
    have hk : 89000 ≤ Kcost1 178914 (131071 + M.overhead.toNat) L := le_max_left _ _
    rw [(line_fare hm.hi).2]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  · rw [deg4Cap_eq_curveDeg4 h.dim (plain_ch _),deg4Cap_eq_curveDeg4 h.dim hc]
    exact curveDeg4_mono h.dim (plain_ch _) hc
      ⟨⟨hl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,le_rfl⟩
  · rw [deg4Cap_eq_curveDeg4 h.dim (plain_ch _),←curveDeg4_zero h.dim]
    exact curveDeg4_mono h.dim chamber4_zero (plain_ch _)
      (by simp [leClass4,leCap4,zeroClass4,zeroCap4])


end Ladder
end Rect

end
end Koala7054

end RectMetricLineCap7054

section RectMetricLineFit7054

set_option maxHeartbeats 920000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder
local instance clearLineFit : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ}
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}

structure Economical (c L : Cap4) (n : ℕ) where
  i : ℕ
  j : ℕ
  d : ℕ
  w : ℕ
  a : ℕ
  hL : 64 ≤ L.1
  ha : a ≤ 64
  hc : Chamber4 c
  hij : j ≤ i
  hd : w + a + 1 ≤ d
  h₁ : n < Slim.count (Slim.box i j)
  h₂ : n + max (Slim.count (Slim.box (d-a-1) w)) (Slim.count (Slim.box d (w-1))) <
    Slim.count (Slim.box d w)
  hsum : leCap4 (addCap4 (addCap4 (Slim.box i j) (Slim.box d w)) c) (addCap4 L (3,2,1,3))

theorem Economical.fit (ρ : Economical c L n) : Fit c L n := by
  refine ⟨?_⟩
  intro u del M κ D C hq hv ht hn h
  have := ht.finite
  obtain ⟨v,hv',hv0⟩ := first_row (P:=C.map toPoly3Z) (chamber_box ρ.hij) (hn.trans_lt ρ.h₁)
  obtain ⟨f,hf,hfp,hfv⟩ := Slim.prime_part ht.prime hv'.2 hv0
  by_cases hs : f ∈ room (Slim.box ρ.a 0)
  · exact ⟨C,L,rfl,hq.scalar hv.ch ρ.hL hs ρ.ha hf.ne_zero hfp,hv.cap,hv.price⟩
  obtain ⟨b,hb,hnb⟩ := another (P := C.map toPoly3Z) hf hs ρ.hd
    (lt_of_le_of_lt (Nat.add_le_add_right hn _) ρ.h₂)
  obtain ⟨q,hq',hend⟩ := (pair_bound hf hnb).step h
  exact hq.offer hv ht (combine (chamber_box ρ.hij) (chamber_box (by have := ρ.hd;omega))
    ρ.hc ρ.hsum ⟨f,box_dvd hv'.1 hv0 hfv,b,hb.1,q,hq'.1,finish hfp hb.2 hq'.2 ht.prime hend⟩)


end Ladder
end Rect

end
end Koala7054

end RectMetricLineFit7054

section RectMetricRoutePanel7054

set_option maxHeartbeats 1450000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

structure Panel where
  D : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  e : ℕ
  m : ℕ
  i : ℕ
  j : ℕ
  g : ℕ
  l : ℕ
  z : ℕ
  k : ℕ

abbrev Panel.slot (p : Panel) := cutBox p.D p.w p.a

def Panel.price (p : Panel) : ℚ :=
  ((20*p.k*(p.a+p.b*p7000)+p.D:ℕ):ℚ) / (p.i+1:ℚ)

structure Good (p : Panel) : Prop where
  pos : 0 < p.e
  small : p.D+p.a+p.b < p7000
  ij : p.i ≤ p.j
  jm : p.j ≤ p.m
  four : p.j < 4000
  kp : 0 < p.k
  kh : p.k ≤ 140
  kd : p.D ≤ (p.g+1)*p.k
  gp : p.g < p7000
  gw : p.w / 2 ≤ p.g
  gi : 2*((p.m-p.i)+1) ≤ p.g+1
  lp : p.l < p7000
  zw : p.z ≤ p.w
  lz : p.z ≤ p.l+p.l
  lj : 2*((p.m-p.j)+1) ≤ p.l+1

structure Views (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (p : Panel) : Prop where
  top : ¬baseOf (dense M F Γ p.slot p.b p.e p.m) ⊥
  side : TwinTuned (dense M F Γ p.slot p.b p.e (p.m-p.i)) p.D p.w p.a p.b p.g
  endcap : Tuned (dense M F Γ (cutBox p.D p.z p.a) p.b p.e (p.m-p.j))
    p.D p.z p.a p.b p.l p.l

variable {p : Panel}

lemma tuned_small (hs : A ⊆ Γ) (h : Tuned (dense M F Γ (cutBox d₀ w a) b₀ e t)
    d₀ w a b₀ g l) : Tuned (dense M F A (cutBox d₀ w a) b₀ e t) d₀ w a b₀ g l := by
  obtain ⟨q,hq,hq',ha⟩ := h.sample
  refine ⟨fun _ hh => hh.1,q,hq,dense.steady hs hq',?_⟩
  intro i hi j hj
  obtain ⟨z,hz,hz'⟩ := ha _ hi _ hj
  exact ⟨z,dense.steady hs hz,hz'⟩

structure Lights (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (A : Finset K) (p : Panel) : Prop where
  side : ∀ γ ∈ A, Lit (dense M F A p.slot p.b p.e (p.m-p.i)) (mark M F γ)
  double : ∃ f ∈ dense M F A p.slot p.b p.e (2*(p.m-p.j)),
    (∀ k, HasCap4 (f.coeff k) (cutBox p.D p.w p.b)) ∧ ∀ γ ∈ A, Visible f (mark M F γ)
  single : ∃ q : Poly4, Polynomial.C q ∈ dense M F A p.slot p.b p.e (p.m-p.j) ∧
    ∀ γ ∈ A, Signal q (mark M F γ)

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRoutePanel7054

section RectMetricRouteLight7054

set_option maxHeartbeats 1450000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {y : Poly5}

structure Fits (p : Panel) (c L : Cap4) (a₀ b₀ t v : ℕ) : Prop where
  cq : leCap4 c (Slim.box p.D p.w)
  cf : leCap4 L (Slim.box p.D p.w)
  aq : a₀ ≤ p.a
  af : b₀ ≤ p.a
  bf : b₀ ≤ p.b
  top : p.m-p.i ≤ max t v
  q : p.m-p.j ≤ t
  f : 2*(p.m-p.j) ≤ v

theorem Fits.light (h : Fits p c L a₀ b₀ t v) (hq : Grant M F A c a₀ 0 p.e t f)
    (hf : Grant M F A L b₀ b₀ p.e v y) : Lights M F A p := by
  obtain ⟨q,he,hh⟩ := hq.single
  refine ⟨?_,⟨y,hf.share h.cf h.af h.bf h.f,?_,hf.lit⟩,⟨q,he.symm ▸ hq.share h.cq h.aq
    (Nat.zero_le _) h.q,hh⟩⟩
  · intro γ hγ
    rcases le_max_iff.mp h.top with h₁|h₂
    · exact hq.light h.cq h.aq (Nat.zero_le _) h₁ hγ
    · exact hf.light h.cf h.af h.bf h₂ hγ
  · exact (hf.share h.cf h.bf h.bf h.f).1.cap

lemma Lights.open_loss (h : Lights M F A p) (hp : Good p) (hm : RangeOK M) (hs : A ⊆ Γ)
    (hv : Views M F p) : Loss A (fun γ => OpenAt
      (weightedRamp M F A p.slot p.b p.e p.m (dense.fewer hs hv.top)) 4 p.i (mark M F γ))
      p.price := by
  intro Δ hΔ ho
  unfold Panel.price
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  have hl := hp.ij.trans_lt hp.four
  exact_mod_cast TwinTuned.expense (dense.fewer hs hv.top) hm hp.kp hp.kh hp.kd
    (hp.ij.trans hp.jm) (hl.trans (by decide)) hp.gp hp.pos hp.gw hp.gi hp.small
    ⟨tuned_small hs hv.side.1, tuned_small hs hv.side.2⟩ (hΔ.trans hs)
    (fun _ hγ => h.side _ (hΔ hγ)) ho

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteLight7054

section RectMetricRouteLedger7054

set_option maxHeartbeats 1720000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel}

structure Holds (p : Panel) (R₀ : Ramp) : Prop where
  depth : Deep R₀ p.e p.m
  strong : Strong R₀ p.e p.m
  size : ∀ i, ∀ f ∈ R₀.floor i, Size f p.slot p.b

lemma Holds.make (hp : Good p) (h : ¬baseOf (dense M F A p.slot p.b p.e p.m) ⊥) :
    Holds p (weightedRamp M F A p.slot p.b p.e p.m h) :=
  ⟨weightedRamp.deep h,weightedRamp.strong hp.pos h,fun _ _ hf => hf.1⟩

lemma Holds.pool (hp : Good p) (h : ¬baseOf (dense M F A p.slot p.b p.e p.m) ⊥)
    (V : Ideal Poly5) : Holds p ((groupPool p.j h).atV V) := by
  simp only [groupPool,unionPool]
  split
  · exact Holds.make hp _
  · exact Holds.make hp h

structure Schema (p : Panel) (M : P1.ModelAt 35387 u del) where
  tbl : Tables
  n : ℕ
  v : ℕ
  book : ∀ R₀, Holds p R₀ → JointBook R₀ M tbl p.m p.e n p.i p.j
  cap : ∀ R₀, Holds p R₀ → RingCap R₀ p.e p.m n p.i p.j tbl
  save : ∀ R₀, Holds p R₀ → Rescue R₀ tbl.B.surface.D tbl.B.surface.rate p.m p.e n
  same : ∀ R₀ h, (cap R₀ h).v = v
  D : Bounds
  E : Bounds
  G : Bounds
  w : ℕ
  t : ℕ
  low : 10001*w ≤ 10000*((p.j+1)*(p.j+1-p.i))
  slice : ∀ R₀, Holds p R₀ → SliceBudget R₀ D E G w t

def Schema.plane (s : Schema p M) := (2774 * area s.D + area s.G) / s.w

def Schema.total (s : Schema p M) := p.price + s.plane + jointTotal s.tbl s.v

def Schema.covering (s : Schema p M) (hp : Good p)
    (h : ¬baseOf (dense M F A p.slot p.b p.e p.m) ⊥) :
    Pool.Covering (groupPool p.j h) M s.tbl p.m p.e s.n p.i p.j s.v :=
  ⟨fun V => s.book _ (Holds.pool hp h V),fun V => s.cap _ (Holds.pool hp h V),
    fun V => (Holds.pool hp h V).depth,fun V => s.save _ (Holds.pool hp h V),
    fun V => s.same _ (Holds.pool hp h V)⟩

lemma Schema.limit (s : Schema p M) (hp : Good p) (hm : RangeOK M) (hs : A ⊆ Γ)
    (h : ¬baseOf (dense M F A p.slot p.b p.e p.m) ⊥) :
    Loss A (fun γ => ¬cloud (weightedRamp M F A p.slot p.b p.e p.m h)
      p.i p.j (mark M F γ)) s.plane := by
  intro Δ hΔ ho
  have hb := s.slice _ (Holds.make hp h)
  obtain ⟨π⟩ := (weightedRamp M F A p.slot p.b p.e p.m h).pilot p.m
  unfold Schema.plane
  apply (le_div_iff₀ (Nat.cast_pos.mpr hb.pos)).mpr
  rw [mul_comm]
  exact hb.large (F:=F) π hm (weightedRamp.deep h) hp.jm hp.four s.low (hΔ.trans hs)
    (fun _ hγ => not_not.mp (ho _ hγ))

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteLedger7054

section RectMetricRouteCount7054

set_option maxHeartbeats 1850000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35387 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178914 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel}

theorem Schema.count (s : Schema p M) (rule : IsolatedJet22JSpec7014)
    (hp : Good p) (hm : RangeOK M) (hs : A ⊆ Γ) (hv : Views M F p) (h : Lights M F A p) :
    (A.card:ℚ) ≤ s.total := by
  have h₀ := dense.fewer hs hv.top
  obtain ⟨Δ,hΔ,ho,hc⟩ := ((h.open_loss hp hm hs hv).both (s.limit hp hm hs h₀)).take
  apply hc.trans
  refine add_le_add le_rfl ((s.covering hp h₀).count (F:=F) rule hm (hΔ.trans hs) ?_)
  intro γ hγ
  obtain ⟨y,hy,hy',hy''⟩ := h.double
  obtain ⟨q,hq,hq'⟩ := h.single
  exact groupPool.widen h₀ hs (hΔ hγ) hy hy' (hy'' _ (hΔ hγ)) hq (hq' _ (hΔ hγ))
    hp.ij hp.pos hp.lj hp.lp hp.zw hp.lz hp.small (tuned_small hs hv.endcap)
    (ho γ hγ).1 (ho γ hγ).2

structure Bid (M : P1.ModelAt 35387 u del) {Γ : Finset K} (F : P1.FamilyAt 178914 M Γ)
    (c L : Cap4) (a₀ b₀ e t v : ℕ) (κ : ℚ) where
  data : Panel
  eq : data.e = e
  good : Good data
  fits : Fits data c L a₀ b₀ t v
  views : Views M F data
  scheme : Schema data M
  low : scheme.total ≤ κ

lemma Bid.count {y : Poly5} (s : Bid M F c L a₀ b₀ e t v κ)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M) (hs : A ⊆ Γ)
    (hq : Grant M F A c a₀ 0 e t f) (hf : Grant M F A L b₀ b₀ e v y) : (A.card:ℚ) ≤ κ := by
  rw [←s.eq] at hq hf
  exact (s.scheme.count rule s.good hm hs s.views (s.fits.light hq hf)).trans s.low

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteCount7054
