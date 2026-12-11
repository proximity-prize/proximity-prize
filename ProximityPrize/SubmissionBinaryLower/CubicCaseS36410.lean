import ProximityPrize.SubmissionBinaryLower.CubicCaseS36410_Tables

namespace ProximityPrize.SubmissionBinaryLower.B6410CubicCase
open Polynomial ReedSolomon PolynomialDifferential
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ListAndMCA BCHKSSubstitutionVanish
open B6410KerD3Orders B6402DimensionBudget B6401KerD2 B6401KerDOrders
open B6401PointSurplus B6401ResLineOrd B6401SmallAlg
open B6401FactorBound (card_evalZBiPoly_good_deg_le wdegBiDom_coeff_le_of_wdeg
  wdegBiDom_ge_natDegree_mul)
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow)
open P64Cofactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => BiPoly (Polynomial Fld)

private theorem clean_card_of_ticket (u₀ u₁ : Idx → Fld) {W : ℕ}
    (f : KerDIdx wY W 3 → Polynomial Fld)
    (F : ContactPoly (Polynomial Fld)) (hF : F = ∑ e, cC (f e) * kerDBasisPoly e.1)
    (hirr : Irreducible F) (hD : F.natDegree = 3)
    (hW : wdeg wY F = W) (hZ : wYZ 1 F ≤ 196)
    (k : Idx → ℕ)
    (hk : ∀ i : Idx, let L := ∑ e, locC (f e) *
        kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
      twOrdGE L (k i) ∧ ∃ p q, p+q=k i ∧ twCoeff L p q ≠ 0)
    (c : Interval) (t : Ticket) (ht : t.valid c.upper = true)
    (hlo : c.lower ≤ W) (hhi : W ≤ c.upper) (hWmin : 3*(wY-1) ≤ W)
    (hs : (↑(∑ i, t.orderCost (k i)) : ℤ) < t.base c.lower)
    (S : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hfit : ∀ z ∈ S, A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z*u₁ i)
    (hbad : ∀ z ∈ S, BadOn6410 u₀ u₁ (Az z))
    (hvan : ∀ z ∈ S, evalContact (evalZContact F z) (P z) = 0) :
    (S.card : ℚ) ≤ quotCap := by
  classical
  have ht' := ht
  unfold Ticket.valid at ht'
  obtain ⟨hm,hdeg,hH,hwidth,hcap⟩ := of_decide_eq_true ht'
  have hN : Fintype.card Idx = N := BinaryIRSProfile.card_index
  have hsur := quotient_surplus t ht hlo hN hs
  let k' (i : Idx) := min (k i) t.m
  have hex : ∀ i : Idx,
      let L := ∑ e, locC (f e) *
        kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
      k' i ≤ t.m ∧ (k' i < t.m → twOrdGE L (k' i) ∧
        ∃ p q, p+q=k' i ∧ twCoeff L p q ≠ 0) := by
    intro i
    refine ⟨min_le_right _ _, fun h => ?_⟩
    have he : k' i = k i := by dsimp [k'] at *; omega
    simpa only [he] using hk i
  rw [← hN] at hsur
  obtain ⟨G,hGne,_,hGdeg,hGW,_,hGZ,hndvd,hGvan,_⟩ :=
    B6401QuotBridge.exists_quotient_contact_interpolant_wtd_any
      (dy := 1) (d := 3) (D_ZF := 196) (W_F := W)
      (m := t.m) (W := t.weight) (s := t.s) (D_Z' := t.height)
      BinaryIRSProfile.domain (linePow u₀ u₁ 1) (by decide) hdeg hH
      (by simpa using hwidth) (linePow_natDegree_le u₀ u₁ 1)
      f (hF ▸ hZ) (hF ▸ hirr.ne_zero) (hF ▸ hD) (hF ▸ hW) k' hex (by simpa using hsur)
  let Φ := Polynomial.resultant F G 3 t.s
  have hΦ : Φ ≠ 0 := resultant_ne_zero_of_not_dvd F G 3 t.s
    (B6401Main.irreducible_liftCRat_of_irred hirr (by omega)) hD (by decide) hGdeg hGne
    (by
      intro hdvd
      apply hndvd
      rwa [← hF])
  have hΦW := weightedSupportDegree_resultant_le F G wY W t.weight 3 t.s hW.le hGW hWmin
  have hB : Φ.natDegree ≤ t.degree c.upper := by
    apply (natDegree_le_weightedSupportDegree_div Φ wY (by decide)).trans
    apply Nat.div_le_div_right
    exact hΦW.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t.s (Nat.sub_le_sub_right hhi _)) _)
  have hHZ : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ t.resultantHeight :=
    degZ_resultant_le F G 3 t.s 196 t.height (natDegree_Z_le_of_wYZ hZ) hGZ
  have hΦvan : ∀ z ∈ S, triEval Φ z (P z) = 0 := by
    intro z hz
    have onG : evalContact (evalZContact G z) (P z) = 0 := by
      apply hGvan A (by unfold Ticket.weight A; have hpos : 1 ≤ 2 * 1482028 * t.m := Nat.le_trans (by decide) (Nat.mul_le_mul_left (2 * 1482028) hm); omega) z (P z) (hP z hz) (Az z) (hfit z hz)
      · intro i hi; rw [eval_linePow, pow_one]; exact hmatch z hz i hi
      · exact hF ▸ hvan z hz
    exact triEval_resultant_eq_zero F G 3 t.s hD.le hGdeg (by omega) z (P z) (hvan z hz) onG
  exact (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl Φ (t.degree c.upper) t.resultantHeight hΦ hB hHZ
    S P Az hP hΦvan hfit (by simpa only [pow_one] using hmatch) hbad).trans hcap

/-- The degree-three bound uses the leading slope coefficient for the
interpolation budget. No resultant of two slope coefficients is needed. -/
theorem cubic
    (u₀ u₁ : Idx → Fld) (F : ContactPoly (Polynomial Fld))
    (hirr : Irreducible F) (hD : contactDeriv F = 0)
    (hdeg : F.natDegree = 3) (hW : wdeg wY F ≤ 20748391) (hZ : wYZ 1 F ≤ 196)
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY ∧ A ≤ (Az z).card ∧ BadOn6410 u₀ u₁ (Az z))
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔
      (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z*u₁ i)
    (hvan : ∀ z ∈ S, evalContact (evalZContact F z) (P z) = 0) :
    S.card ≤ 5_000_000_000_000_000 := by
  let W := wdeg wY F
  let f3 := F.coeff 3
  have hf3 : f3 ≠ 0 := by
    have h1 : f3 = F.leadingCoeff := by
      dsimp only [f3]
      rw [← hdeg, Polynomial.coeff_natDegree]
    rw [h1]
    exact Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have : CharP (Polynomial Fld) 2 := Polynomial.charP
  have : CharP (Polynomial (Polynomial Fld)) 2 := Polynomial.charP
  have hf3_deriv : f3.derivative = 0 := by
    have h := congrArg (fun p : ContactPoly (Polynomial Fld) => p.coeff 4) hD
    rw [coeff_contactDeriv, Polynomial.coeff_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := F) (by omega)] at h
    have hz : dXBi (0 : BiPoly (Polynomial Fld)) = 0 := B6401FactorBound.dXBi_zero
    simpa [f3, hz] using h
  obtain ⟨b,hb⟩ := even_natDegree_of_derivative_zero (R := Polynomial (Polynomial Fld)) hf3 hf3_deriv
  have hdb : f3.natDegree = 2*b := by omega
  have hweight := wdegBiDom_coeff_le_of_wdeg (W := W) (le_refl (wdeg wY F)) 3 hf3
  have hY := wdegBiDom_ge_natDegree_mul wY f3 hf3
  have hw : wY = 1048575 := rfl
  have hlo : (3+2*b)*wY-3 ≤ W := by
    dsimp only [f3] at hY hdb
    rw [hw] at hweight hY ⊢
    rw [hdb] at hY
    omega
  have hb8 : b ≤ 8 := by
    change W ≤ 20748391 at hW
    rw [hw] at hlo
    omega
  have hdeg3 : f3.natDegree ≤ 16 := by omega
  have hheight : ∀ j i, ((f3.coeff j).coeff i).natDegree ≤ 196 :=
    natDegree_Z_le_of_wYZ hZ 3
  classical
  let S_f3 := S.filter fun z => triEval f3 z (P z) = 0
  let S_d3 := S.filter fun z => ¬ (evalZBiPoly f3 z ≠ 0 ∧
    (evalZBiPoly f3 z).natDegree = f3.natDegree)
  let clean := S.filter fun z => triEval f3 z (P z) ≠ 0 ∧
    (evalZBiPoly f3 z ≠ 0 ∧ (evalZBiPoly f3 z).natDegree = f3.natDegree)
  have liftMatch : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z*u₁ i :=
    fun z hz i hi => (hmatch z hz i).mp hi
  have hs3 : (S_f3.card : ℚ) ≤ 999999999804 := by
    refine (card_le_of_biPoly_pow u₀ u₁ 1 le_rfl f3 16 196 hf3 hdeg3 hheight S_f3 P Az
      (fun z hz => (hP z (Finset.mem_filter.mp hz).1).1) (fun z hz => (Finset.mem_filter.mp hz).2)
      (fun z hz => (hP z (Finset.mem_filter.mp hz).1).2.1)
      (fun z hz i hi => by simpa only [pow_one] using liftMatch z (Finset.mem_filter.mp hz).1 i hi)
      (fun z hz => (hP z (Finset.mem_filter.mp hz).1).2.2)).trans ?_
    unfold arklibBoundPowQ; norm_num [N, wY, A]
  have hsd3 : S_d3.card ≤ 196 := card_evalZBiPoly_good_deg_le f3 hf3 hheight S
  have hclean : (clean.card : ℚ) ≤ quotCap := by
    by_cases hnon : clean.Nonempty
    · obtain ⟨z₀,hz₀⟩ := hnon
      obtain ⟨hzS,hroot,hne,hd⟩ := Finset.mem_filter.mp hz₀
      obtain ⟨f,hF,_⟩ := (mem_kerD_iff_exists_unique_coords (wY := wY) (W := W) (s := 3) (by decide) F).mp
        ⟨hD,hdeg.le,le_rfl⟩
      let L (i : Idx) := ∑ e, locC (f e) *
        kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
      let k (i : Idx) := exactTwOrd (L i)
      have hL (i : Idx) : L i ≠ 0 := localShift_ne_zero _ _ f (hF ▸ hirr.ne_zero)
      have hk (i : Idx) : twOrdGE (L i) (k i) ∧ ∃ p q, p+q=k i ∧ twCoeff (L i) p q ≠ 0 :=
        ⟨twOrdGE_exactTwOrd (hL i),exists_twCoeff_exactTwOrd (hL i)⟩
      let fz := evalZBiPoly f3 z₀
      have hFz : fz = (∑ e : KerDIdx wY W 3, cC ((f e).eval z₀) * kerDBasisPoly e.1).coeff 3 := by
        rw [← evalZContact_sum_kerD, ← hF]
        simp [fz, f3, evalZBiPoly, evalZContact]
      have hloc (i : Idx) := twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f z₀ (hk i).1
      have hwt : wdegBi wY fz ≤ W-3*(wY-1) := by
        rw [wdegBi_le_iff]
        intro j i hn
        apply (wdegBiDom_le_iff _ _ _).mp (Nat.le_sub_of_add_le hweight) j i
        exact fun h => hn (by simp [fz, f3, evalZBiPoly, h])
      have heval : fz.eval (P z₀) ≠ 0 := hroot
      have hm := sum_biMultGE_eval_le BinaryIRSProfile.domain (Az z₀) wY _ fz (P z₀)
        (fun i => cubicMultiplicity (k i)) (hP z₀ hzS).1 hwt heval (by
          intro i hi
          rw [liftMatch z₀ hzS i hi, hFz]
          exact cubic_biMultGE (by decide) _ _ _ (by simpa [eval_linePow] using hloc i))
      have hdlc : fz.leadingCoeff.natDegree ≤ W-3*(wY-1)-2*b*wY := by
        have hx := (wdegBi_le_iff _ _ _).mp hwt fz.natDegree fz.leadingCoeff.natDegree
          (by rw [coeff_natDegree, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne))
        rw [show fz.natDegree = 2*b from hd.trans hdb] at hx
        omega
      have hlead := sum_ord_univariate_le BinaryIRSProfile.domain Finset.univ fz.leadingCoeff
        (leadingCoeff_ne_zero.mpr hne) (fun i => leadingMultiplicity b (k i)) (by
          intro i _
          exact leadingCoeff_pow_dvd (by decide) _ _ _ (hloc i) hFz (hd.trans hdb))
      obtain ⟨c,hc,hcb,hcl,hcu⟩ := interval_cover b W hb8 hlo (hW.trans (by decide))
      obtain ⟨t,ht,hs⟩ := exists_ticket c hc k (Az z₀) BinaryIRSProfile.card_index (hP z₀ hzS).2.1
        (hm.trans (Nat.sub_le_sub_right hcu _)) (by
          rw [hcb]
          exact hlead.trans (hdlc.trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hcu _) _)))
      have hWmin : 3*(wY-1) ≤ W := by norm_num [wY] at hlo ⊢; omega
      exact clean_card_of_ticket u₀ u₁ f F hF hirr hdeg rfl hZ k hk c t (List.all_eq_true.mp hc.1 t ht)
        hcl hcu hWmin hs clean P Az
        (fun z hz => (hP z (Finset.mem_filter.mp hz).1).1)
        (fun z hz => (hP z (Finset.mem_filter.mp hz).1).2.1)
        (fun z hz => liftMatch z (Finset.mem_filter.mp hz).1)
        (fun z hz => (hP z (Finset.mem_filter.mp hz).1).2.2)
        (fun z hz => hvan z (Finset.mem_filter.mp hz).1)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hnon, quotCap]
  have hsub : S ⊆ clean ∪ (S_f3 ∪ S_d3) := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_filter, clean, S_f3, S_d3, hz, true_and]
    tauto
  have hsplit : S.card ≤ clean.card + (S_f3.card + S_d3.card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hs3n : S_f3.card ≤ 999999999804 := by exact_mod_cast hs3
  have hcleann : clean.card ≤ quotCap := by exact_mod_cast hclean
  unfold quotCap at hcleann
  omega

end ProximityPrize.SubmissionBinaryLower.B6410CubicCase
