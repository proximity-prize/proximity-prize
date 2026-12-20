import ProximityPrize.SubmissionLower.Merge03Singular

/-! Selected geometry from Jet4_Subcase2bAncLead, Jet4_Subcase2bAncAux, Jet4_Subcase2bAncillaryCore. -/

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
namespace Koala6978.Jet4.Subcase2bAncLead
noncomputable section
open Polynomial Finset MvPolynomial
open K1_13 (Geom Row shape)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq)
open Koala6978.Jet4.Subcase2b (GenJets toGen toGen_injective shape4_toGen)
open scoped BigOperators Polynomial WithZero Classical
private def row4ToPolyX:Row 4 →+* Polynomial (MvPolynomial (Fin 4) Geom):=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))
private theorem coeff_coeff_row4ToPolyX (P:Row 4) (d:ℕ) (m:Fin 4 →₀ ℕ) :
    ((row4ToPolyX P).coeff d).coeff m = (P.coeff m).coeff d:=by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [row4ToPolyX,MvPolynomial.eval₂Hom_monomial]
    have hprod: (u.prod fun i k => (Polynomial.C (MvPolynomial.X i):Polynomial (MvPolynomial (Fin 4) Geom)) ^ k) =
        Polynomial.C (MvPolynomial.monomial u (1:Geom)):=by
      rw [MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod,Finsupp.prod,map_prod]
      refine Finset.prod_congr rfl fun i _ => by rw [map_pow]
    rw [hprod,Polynomial.coeff_mul_C]
    change ((Polynomial.map MvPolynomial.C a).coeff d * MvPolynomial.monomial u (1:Geom)).coeff m = _
    rw [Polynomial.coeff_map,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
    by_cases h:u = m
    · subst h; simp
    · simp [h]
  | add p q ihp ihq =>
    simp only [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ihp,ihq]
private theorem row4ToPolyX_injective:Function.Injective row4ToPolyX:=by
  intro p q h
  apply MvPolynomial.ext; intro m
  apply Polynomial.ext; intro d
  rw [← coeff_coeff_row4ToPolyX,← coeff_coeff_row4ToPolyX,h]
theorem natDegree_pow_dvd_row4 {R_row Q:Row 4} {k D_x:ℕ}
    (hk:0 < k) (hQ0:Q ≠ 0) (hdvd:R_row ^ k ∣ Q)
    (hQdeg: ∀ m ∈ Q.support,(Q.coeff m).natDegree ≤ D_x) :
    ∀ m ∈ R_row.support,(R_row.coeff m).natDegree ≤ D_x / k:=by
  obtain ⟨H,rfl⟩:=hdvd
  have hRk0:R_row ^ k ≠ 0:=left_ne_zero_of_mul hQ0
  have hR0:R_row ≠ 0:=fun h0 => hRk0 (by rw [h0,zero_pow hk.ne'])
  have hH0:H ≠ 0:=right_ne_zero_of_mul hQ0
  have hR_ne:row4ToPolyX R_row ≠ 0:=fun h => hR0 (row4ToPolyX_injective (h.trans (map_zero _).symm))
  have hH_ne:row4ToPolyX H ≠ 0:=fun h => hH0 (row4ToPolyX_injective (h.trans (map_zero _).symm))
  have hQ_natDeg: (row4ToPolyX (R_row ^ k * H)).natDegree ≤ D_x:=by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    apply MvPolynomial.ext; intro m
    rw [coeff_coeff_row4ToPolyX,MvPolynomial.coeff_zero]
    by_cases hm:m ∈ (R_row ^ k * H).support
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hQdeg m hm).trans_lt hd)
    · rw [MvPolynomial.notMem_support_iff.mp hm,Polynomial.coeff_zero]; rfl
  have hR_natDeg: (row4ToPolyX R_row).natDegree ≤ D_x / k:=by
    rw [map_mul,map_pow,Polynomial.natDegree_mul (pow_ne_zero k hR_ne) hH_ne,
      Polynomial.natDegree_pow'] at hQ_natDeg
    · exact (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; omega)
    · exact pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
  intro m _
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [← coeff_coeff_row4ToPolyX,Polynomial.coeff_eq_zero_of_natDegree_lt (hR_natDeg.trans_lt hd)]
  simp
theorem dvd_row4_of_toGen_dvd {R_row H:Row 4}
    (hR_irr:Irreducible R_row) (hRt:1 ≤ (shape R_row).t)
    (hd:toGen R_row ∣ toGen H):R_row ∣ H:=by
  classical
  obtain ⟨G,hG⟩:=hd
  obtain ⟨G_row,c,hc0,hGmap⟩: ∃ (G_row:Row 4) (c:Polynomial Geom),c ≠ 0 ∧
      MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * G = toGen G_row:=by
    let denOf (u:Fin 4 →₀ ℕ):Polynomial Geom:=
      (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.1
    have hden0 (u:Fin 4 →₀ ℕ):denOf u ≠ 0:=
      mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
        (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.2
    let c:Polynomial Geom:= ∏ u ∈ G.support,denOf u
    have hc0:c ≠ 0:=Finset.prod_ne_zero_iff.mpr fun u _ => hden0 u
    have hnum (u:Fin 4 →₀ ℕ) (hu:u ∈ G.support) :
        ∃ a:Polynomial Geom,algebraMap (Polynomial Geom) GenericField a =
          algebraMap (Polynomial Geom) GenericField c * G.coeff u:=by
      let pr:=Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
      have hpr:=Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
      have hd_spec:algebraMap (Polynomial Geom) GenericField (denOf u) * G.coeff u =
          algebraMap (Polynomial Geom) GenericField pr.1:=by
        rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
      obtain ⟨q,hq⟩:=Finset.dvd_prod_of_mem denOf hu
      refine ⟨q * pr.1,?_⟩
      dsimp only [c]
      rw [map_mul,hq,map_mul,mul_comm (algebraMap (Polynomial Geom) GenericField (denOf u)),
        mul_assoc,hd_spec]
    choose a ha using hnum
    let G_row:Row 4:= ∑ u ∈ G.support,MvPolynomial.monomial u (if h:u ∈ G.support then a u h else 0)
    refine ⟨G_row,c,hc0,?_⟩
    apply MvPolynomial.ext; intro u
    rw [MvPolynomial.coeff_C_mul]
    change algebraMap (Polynomial Geom) GenericField c * G.coeff u =
      algebraMap (Polynomial Geom) GenericField (G_row.coeff u)
    by_cases hu:u ∈ G.support
    · have hGu:G_row.coeff u = a u hu:=by
        dsimp only [G_row]; rw [MvPolynomial.coeff_sum,Finset.sum_eq_single u]
        · rw [MvPolynomial.coeff_monomial,ite_eq_left rfl,dif_pos hu]
        · intro b _ hbu; rw [MvPolynomial.coeff_monomial,ite_eq_right hbu]
        · intro h; exact (h hu).elim
      rw [hGu,ha u hu]
    · have hGu:G_row.coeff u = 0:=by
        dsimp only [G_row]; rw [MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [MvPolynomial.coeff_monomial,ite_eq_right (fun (h:b = u) => hu (h ▸ hb))]
      rw [hGu,map_zero,MvPolynomial.notMem_support_iff.mp hu,mul_zero]
  have hmul_row:MvPolynomial.C c * H = R_row * G_row:=by
    apply toGen_injective
    rw [map_mul,map_mul,← hGmap,hG]
    have hC:toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c):=
      MvPolynomial.map_C _ _
    rw [hC]; ring
  have hRprime:Prime R_row:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hR_irr
  have hRgen0:toGen R_row ≠ 0:=fun h0 => hR_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm))
  have hR_not_C: ¬ (R_row ∣ MvPolynomial.C c):=by
    intro ⟨D,hD⟩
    have hD0:D ≠ 0:=fun h0 => hc0 (MvPolynomial.C_injective (Fin 4) (Polynomial Geom) (by rw [hD,h0,mul_zero,map_zero]))
    have hmul:=Koala6978.Jet4.Subcase2bCore.shape4_mul_eq (k:=GenericField) hRgen0
      (show toGen D ≠ 0 from fun h0 => hD0 (toGen_injective (h0.trans (map_zero _).symm)))
    have hshR: (shape4 (toGen R_row)).t = (shape R_row).t:=by rw [shape4_toGen]
    have hshC: (shape4 (toGen (MvPolynomial.C c))).t = 0:=by
      have hcMap:toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c):=
        MvPolynomial.map_C _ _
      rw [hcMap]; change (MvPolynomial.C _:GenJets).degreeOf 3 = 0
      exact MvPolynomial.degreeOf_C _ _
    rw [hD,map_mul] at hshC
    omega
  exact (hRprime.dvd_or_dvd ⟨G_row,hmul_row⟩).resolve_left hR_not_C
theorem pow_dvd_row4_of_toGen_pow_dvd {R_row Q:Row 4} {k:ℕ}
    (hR_irr:Irreducible R_row) (hRt:1 ≤ (shape R_row).t)
    (hd: (toGen R_row) ^ k ∣ toGen Q):R_row ^ k ∣ Q:=by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    have h1:toGen R_row ∣ toGen Q:= (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hd
    obtain ⟨Q',rfl⟩:=dvd_row4_of_toGen_dvd hR_irr hRt h1
    have hRgen0:toGen R_row ≠ 0:=fun h0 => hR_irr.ne_zero (toGen_injective (h0.trans (map_zero _).symm))
    have hk: (toGen R_row) ^ k ∣ toGen Q' :=by
      obtain ⟨U,hU⟩:=hd
      refine ⟨U,mul_left_cancel₀ hRgen0 ?_⟩
      rw [← map_mul,hU,pow_succ',mul_assoc]
    obtain ⟨V,hV⟩:=ih hk
    exact ⟨V,by rw [hV,pow_succ',mul_assoc]⟩
end
end Koala6978.Jet4.Subcase2bAncLead
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 25000
namespace Koala6978.Jet4.Subcase2bAncAux
noncomputable section
open Finset MvPolynomial Polynomial
open K1_13 (Geom Row indexDegree)
open K1_13_6 (partialFlow)
open scoped BigOperators Classical
theorem partialFlow_xdeg_props {P:Row 4} {B J D_x:ℕ}
    (hB:P.totalDegree ≤ B) (hJ:indexDegree P ≤ J)
    (hDx: ∀ m ∈ P.support,(P.coeff m).natDegree ≤ D_x) :
    (partialFlow P).totalDegree ≤ B ∧ indexDegree (partialFlow P) ≤ J + 1 ∧
      (∀ m ∈ (partialFlow P).support,((partialFlow P).coeff m).natDegree ≤ D_x):=by
  classical
  have hcd_supp: ∀ m ∈ (K1_13_6.coefficientDerivative P).support,m ∈ P.support ∧
      ((K1_13_6.coefficientDerivative P).coeff m).natDegree ≤ (P.coeff m).natDegree:=fun m hm => by
    unfold K1_13_6.coefficientDerivative at hm
    obtain ⟨u,hu,hmu⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
    have hmeq:m = u:=Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
    subst hmeq
    refine ⟨hu,?_⟩
    have hc: (K1_13_6.coefficientDerivative P).coeff m = Polynomial.derivative (P.coeff m):=by
      unfold K1_13_6.coefficientDerivative
      rw [MvPolynomial.coeff_sum,Finset.sum_eq_single m]
      · rw [MvPolynomial.coeff_monomial,ite_eq_left rfl]
      · intro v _ hvm; rw [MvPolynomial.coeff_monomial,ite_eq_right hvm]
      · intro h; exact (h hu).elim
    rw [hc]; exact (Polynomial.natDegree_derivative_le (P.coeff m)).trans (Nat.sub_le _ _)
  have hterm_supp (k:Fin 3) :
      ∀ m ∈ (MvPolynomial.C (Polynomial.C ((k.val + 1:ℕ):Geom)) * MvPolynomial.X k.succ *
          MvPolynomial.pderiv k.castSucc P:Row 4).support,
        ∃ u ∈ P.support,m + Finsupp.single k.castSucc 1 = u + Finsupp.single k.succ 1 ∧
          ((MvPolynomial.C (Polynomial.C ((k.val + 1:ℕ):Geom)) * MvPolynomial.X k.succ *
            MvPolynomial.pderiv k.castSucc P:Row 4).coeff m).natDegree ≤ (P.coeff u).natDegree:=by
    intro m hm
    rw [mul_assoc,MvPolynomial.mem_support_iff,MvPolynomial.coeff_C_mul] at hm
    have hm1: (MvPolynomial.X k.succ * MvPolynomial.pderiv k.castSucc P).coeff m ≠ 0:=right_ne_zero_of_mul hm
    have hm_ge:1 ≤ m k.succ:=by
      by_contra h0; push Not at h0
      have h0' :m k.succ = 0:=by omega
      apply hm1
      rw [MvPolynomial.coeff_X_mul']
      simp [Finsupp.single_le_iff,h0']
    let m' :=m - Finsupp.single k.succ 1
    have hm'_add:m' + Finsupp.single k.succ 1 = m:=by
      ext i; by_cases hi:i = k.succ
      · subst hi; simp [m']; omega
      · simp [m',Finsupp.single_eq_of_ne hi]
    have hXcoeff: (MvPolynomial.X k.succ * MvPolynomial.pderiv k.castSucc P).coeff m =
        (MvPolynomial.pderiv k.castSucc P).coeff m' :=by
      rw [← hm'_add,MvPolynomial.coeff_X_mul']
      have hk_mem:k.succ ∈ (m' + Finsupp.single k.succ 1).support:=by
        rw [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_eq_same]; omega
      rw [if_pos hk_mem,add_tsub_cancel_right]
    rw [hXcoeff,MvPolynomial.coeff_pderiv] at hm1
    let u:=m' + Finsupp.single k.castSucc 1
    have hu:u ∈ P.support:=MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm1)
    refine ⟨u,hu,?_,?_⟩
    · calc m + Finsupp.single k.castSucc 1
          = (m' + Finsupp.single k.succ 1) + Finsupp.single k.castSucc 1:=by rw [hm'_add]
        _ = (m' + Finsupp.single k.castSucc 1) + Finsupp.single k.succ 1:=by ac_rfl
    · rw [mul_assoc,MvPolynomial.coeff_C_mul,hXcoeff,MvPolynomial.coeff_pderiv]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      have hnd0: ((m' k.castSucc:Polynomial Geom) + 1).natDegree = 0:=by
        rw [← Nat.cast_add_one,← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C _
      rw [hnd0,add_zero]
  have hsum_deg: ∀ m ∈ (partialFlow P).support,
      m.sum (fun _ c => c) ≤ B ∧ m.sum (fun i c => i.val * c) ≤ J + 1 ∧
      ((partialFlow P).coeff m).natDegree ≤ D_x:=by
    intro m hm
    have hcoeff_le (Q₁ Q₂:Row 4): ((Q₁ + Q₂).coeff m).natDegree ≤ max (Q₁.coeff m).natDegree (Q₂.coeff m).natDegree:=by
      rw [MvPolynomial.coeff_add]; exact Polynomial.natDegree_add_le _ _
    have hmem_case:m ∈ (K1_13_6.coefficientDerivative P).support ∨
        ∃ k:Fin 3,m ∈ (MvPolynomial.C (Polynomial.C ((k.val + 1:ℕ):Geom)) * MvPolynomial.X k.succ *
          MvPolynomial.pderiv k.castSucc P:Row 4).support:=by
      unfold partialFlow at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact Or.inl h1
      · obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum h2)
        exact Or.inr ⟨k,hk⟩
    have hdeg_of (h:m ∈ (K1_13_6.coefficientDerivative P).support ∨
        ∃ k:Fin 3,m ∈ (MvPolynomial.C (Polynomial.C ((k.val + 1:ℕ):Geom)) * MvPolynomial.X k.succ *
          MvPolynomial.pderiv k.castSucc P:Row 4).support) :
        m.sum (fun _ c => c) ≤ B ∧ m.sum (fun i c => i.val * c) ≤ J + 1:=by
      rcases h with hcd | ⟨k,hk⟩
      · obtain ⟨hu,_⟩:=hcd_supp m hcd
        exact ⟨(MvPolynomial.le_totalDegree hu).trans hB,
          ((Finset.le_sup (f:=fun u:Fin 4 →₀ ℕ => u.sum fun i c => i.val * c) hu).trans hJ).trans (Nat.le_succ _)⟩
      · obtain ⟨u,hu,heq,_⟩:=hterm_supp k m hk
        have hb1:=congrArg (fun e:Fin 4 →₀ ℕ => e.sum fun _ c => c) heq
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index rfl,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index rfl] at hb1
        have hj1:=congrArg (fun e:Fin 4 →₀ ℕ => e.sum fun i c => i.val * c) heq
        rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
          Finsupp.sum_single_index (mul_zero _),
          Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
          Finsupp.sum_single_index (mul_zero _)] at hj1
        have hub:u.sum (fun _ c => c) ≤ B:= (MvPolynomial.le_totalDegree hu).trans hB
        have huj:u.sum (fun i c => i.val * c) ≤ J:=
          (Finset.le_sup (f:=fun e:Fin 4 →₀ ℕ => e.sum fun i c => i.val * c) hu).trans hJ
        have hkv:k.succ.val = k.castSucc.val + 1:=by simp
        simp only [mul_one] at hj1
        have hsum_j:m.sum (fun i c => i.val * c) + k.castSucc.val =
            u.sum (fun i c => i.val * c) + k.succ.val:=hj1
        exact ⟨by omega,by omega⟩
    refine ⟨(hdeg_of hmem_case).1,(hdeg_of hmem_case).2,?_⟩
    let t0:=K1_13_6.coefficientDerivative P
    let tk (k:Fin 3):Row 4:=MvPolynomial.C (Polynomial.C ((k.val + 1:ℕ):Geom)) * MvPolynomial.X k.succ *
      MvPolynomial.pderiv k.castSucc P
    have hdx_t0: (t0.coeff m).natDegree ≤ D_x:=by
      by_cases hm0:m ∈ t0.support
      · obtain ⟨hu,hd⟩:=hcd_supp m hm0; exact hd.trans (hDx m hu)
      · rw [MvPolynomial.notMem_support_iff.mp hm0,Polynomial.natDegree_zero]; exact Nat.zero_le _
    have hdx_tk (k:Fin 3): ((tk k).coeff m).natDegree ≤ D_x:=by
      by_cases hmk:m ∈ (tk k).support
      · obtain ⟨u,hu,_,hd⟩:=hterm_supp k m hmk; exact hd.trans (hDx u hu)
      · rw [MvPolynomial.notMem_support_iff.mp hmk,Polynomial.natDegree_zero]; exact Nat.zero_le _
    have hpf_eq:partialFlow P = t0 + tk 0 + tk 1 + tk 2:=by
      unfold partialFlow; rw [Fin.sum_univ_three]; dsimp only [t0,tk]; ring
    rw [hpf_eq]
    have h1:=hcoeff_le (t0 + tk 0 + tk 1) (tk 2)
    have h2:=hcoeff_le (t0 + tk 0) (tk 1)
    have h3:=hcoeff_le t0 (tk 0)
    have ht0:=hdx_t0; have ht1:=hdx_tk 0; have ht2:=hdx_tk 1; have ht3:=hdx_tk 2
    omega
  refine ⟨?_,?_,fun m hm => (hsum_deg m hm).2.2⟩
  · rw [MvPolynomial.totalDegree]; exact Finset.sup_le fun m hm => (hsum_deg m hm).1
  · rw [indexDegree]; exact Finset.sup_le fun m hm => (hsum_deg m hm).2.1
private def twWeight (m:Fin 4 →₀ ℕ):ℕ:=
  m.sum (fun i a => (133671 - i.val) * a)
private def row4ToWeightedPoly:Row 4 →+* Polynomial (MvPolynomial (Fin 4) Geom):=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ (133671 - i.val))
private theorem coeff_coeff_row4ToWeightedPoly (P:Row 4) (d:ℕ) (m:Fin 4 →₀ ℕ) :
    ((row4ToWeightedPoly P).coeff d).coeff m =
      if twWeight m ≤ d then (P.coeff m).coeff (d - twWeight m) else 0:=by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [row4ToWeightedPoly,MvPolynomial.eval₂Hom_monomial]
    have hprod: (u.prod fun i e =>
        (Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ (133671 - i.val) :
          Polynomial (MvPolynomial (Fin 4) Geom)) ^ e) =
        Polynomial.C (MvPolynomial.monomial u (1:Geom)) * Polynomial.X ^ twWeight u:=by
      rw [MvPolynomial.monomial_eq,map_one,one_mul,twWeight,Finsupp.sum,Finsupp.prod,Finsupp.prod,
        map_prod,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow,map_pow,← pow_mul]
    rw [hprod,← mul_assoc,mul_comm (Polynomial.mapRingHom MvPolynomial.C a),mul_assoc,
      Polynomial.coeff_C_mul,Polynomial.coeff_mul_X_pow']
    by_cases hle:twWeight u ≤ d
    · rw [ite_eq_left hle]
      change ((MvPolynomial.monomial u (1:Geom)) *
        ((Polynomial.map MvPolynomial.C a).coeff (d - twWeight u))).coeff m = _
      rw [Polynomial.coeff_map,mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      by_cases hum:u = m
      · subst hum; simp [hle]
      · simp [hum]
    · rw [ite_eq_right hle,mul_zero,MvPolynomial.coeff_zero]
      by_cases hum:u = m
      · subst hum; simp [hle]
      · simp [hum]
  | add p q ihp ihq =>
    simp only [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ihp,ihq]
    split_ifs <;> simp
private theorem row4ToWeightedPoly_injective:Function.Injective row4ToWeightedPoly:=by
  intro p q h
  apply MvPolynomial.ext; intro m
  apply Polynomial.ext; intro d
  have h1:=congrArg (fun R => (R.coeff (d + twWeight m)).coeff m) h
  rw [coeff_coeff_row4ToWeightedPoly,coeff_coeff_row4ToWeightedPoly] at h1
  simpa [Nat.le_add_left,Nat.add_sub_cancel] using h1
private theorem natDegree_row4ToWeightedPoly_le_iff (P:Row 4) (D:ℕ) :
    (row4ToWeightedPoly P).natDegree ≤ D ↔ K1_13.TrueWeightLE P D:=by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h m hm
    by_contra hgt
    have hgt' :D < (P.coeff m).natDegree + twWeight m:=by unfold twWeight; omega
    have h0:=congrArg (fun R => R.coeff m) (h ((P.coeff m).natDegree + twWeight m) hgt')
    rw [coeff_coeff_row4ToWeightedPoly,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,
      MvPolynomial.coeff_zero] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm) h0
  · intro h d hd
    apply MvPolynomial.ext; intro m
    rw [coeff_coeff_row4ToWeightedPoly,MvPolynomial.coeff_zero]
    split_ifs with hle
    · by_cases hm:m ∈ P.support
      · have htw: (P.coeff m).natDegree + twWeight m ≤ D:=h m hm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [MvPolynomial.notMem_support_iff.mp hm]; exact Polynomial.coeff_zero _
    · rfl
theorem trueWeight_of_dvd_row4 {R Q:Row 4} {D:ℕ}
    (hQ0:Q ≠ 0) (hdvd:R ∣ Q) (hTW:K1_13.TrueWeightLE Q D) :
    K1_13.TrueWeightLE R D:=by
  obtain ⟨H,rfl⟩:=hdvd
  have hR0:R ≠ 0:=left_ne_zero_of_mul hQ0
  have hH0:H ≠ 0:=right_ne_zero_of_mul hQ0
  have hR' :row4ToWeightedPoly R ≠ 0:=fun h => hR0 (row4ToWeightedPoly_injective (h.trans (map_zero _).symm))
  have hH' :row4ToWeightedPoly H ≠ 0:=fun h => hH0 (row4ToWeightedPoly_injective (h.trans (map_zero _).symm))
  have hQdeg: (row4ToWeightedPoly (R * H)).natDegree ≤ D:= (natDegree_row4ToWeightedPoly_le_iff _ D).mpr hTW
  rw [map_mul,Polynomial.natDegree_mul hR' hH'] at hQdeg
  exact (natDegree_row4ToWeightedPoly_le_iff R D).mp (by omega)
end
end Koala6978.Jet4.Subcase2bAncAux
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
namespace Koala6978.Jet4.Subcase2bAncillaryCore
noncomputable section
open Finset MvPolynomial
open K1_13 (Row shape)
open K1_13_6 (intersectionIdeal cycleLength)
open scoped BigOperators Classical
theorem minPrimes_card_le_mul_b {f Q:Row 4} (hf:Irreducible f)
    (htop:0 < (shape f).t) (hQ: ¬ f ∣ Q) :
    (intersectionIdeal f Q).minimalPrimesFinset.card ≤ (shape f).b * (shape Q).b:=by
  classical
  have hcb:=Koala6978.Jet4.Descent.cutCycle_bounds_77 hf htop hQ
  have hsum1: ((intersectionIdeal f Q).minimalPrimesFinset.card:ℚ) ≤
      ∑ P ∈ (intersectionIdeal f Q).minimalPrimesFinset,
        (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P:ℚ) * affineDegree P:=by
    have hcard_eq: ((intersectionIdeal f Q).minimalPrimesFinset.card:ℚ) =
        ∑ _P ∈ (intersectionIdeal f Q).minimalPrimesFinset,(1:ℚ):=by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum fun P hP => ?_
    have hPm:=Ideal.mem_minimalPrimesFinset.mp hP
    have hspec:=hcb.1 P hPm
    have hdeg1: (1:ℚ) ≤ affineDegree P:=
      K1_13_6_3_6.degree_at_least_one P hPm.isPrime.ne_top hspec.1
    have hlt_top:cycleLength (intersectionIdeal f Q) P hPm.isPrime < ⊤ :=
      lt_of_le_of_lt hspec.2.2 (ENat.natCast_lt_top _)
    have hcw1:1 ≤ K1_13_6_3.cycleWeight (intersectionIdeal f Q) P:=by
      have hen: (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P:ℕ∞) =
          cycleLength (intersectionIdeal f Q) P hPm.isPrime:=by
        simp only [K1_13_6_3.cycleWeight,dite_eq_left hPm.isPrime]
        exact ENat.natCast_toNat (ne_top_of_lt hlt_top)
      have: (1:ℕ∞) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P:ℕ∞):=by
        rw [hen]; exact hspec.2.1
      exact_mod_cast this
    have hcw1q: (1:ℚ) ≤ (K1_13_6_3.cycleWeight (intersectionIdeal f Q) P:ℚ):=by
      exact_mod_cast hcw1
    simpa using mul_le_mul hcw1q hdeg1 zero_le_one (by positivity)
  exact_mod_cast hsum1.trans hcb.2
set_option maxHeartbeats 8000000
end
end Koala6978.Jet4.Subcase2bAncillaryCore
end

