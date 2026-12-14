import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Band78A1_RootCut
import ProximityPrize.SubmissionLower.Band78A1_ClassIntro
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
namespace Rank80
noncomputable section
open Polynomial Finset
open K1_14 (Jet Shape seedHasse)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active dual orderOn RowCaps sectionDegree)
open K1_14_2_2_3 (shiftedWord)
open K1_14_2_6_2 (seedIndex seed_iter coordDeriv)
open K1_14_2_4_2 (factorial_ne_zero)
open K1_14_2_2_4 (pairCap)
open Lower6960 DifferentialContact
open P1_7_4_1
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_3 K1_14_2_2_4_3_2
open scoped nonZeroDivisors Classical
set_option backward.isDefEq.respectTransparency false
private theorem specialize_seed {A : Type*} [CommRing A] (a : Seeds →+* A) :
    (specializeJets a).comp (rootIncl.comp rootSeeds) =
      MvPolynomial.map (a.comp MvPolynomial.C) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [rootIncl, rootSeeds, specializeJets]
  · intro i
    have hidx : Fin.castLE (by decide : 3 ≤ 4) (Fin.castLE (by decide : 2 ≤ 3) i) =
        Fin.castAdd 2 i := rfl
    simp only [RingHom.comp_apply, rootIncl, rootSeeds, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MvPolynomial.rename_X, MvPolynomial.map_X]
    rw [hidx, specialize_seed_var]
private theorem presentation_jetInclude :
    seedPresentation.toRingHom.comp jetInclude = MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [jetInclude]
  · intro i
    change seedPresentation ((MvPolynomial.rename (Fin.natAdd 2)) (MvPolynomial.X i)) = _
    rw [MvPolynomial.rename_X]
    exact seedPresentation_jet i
private theorem specialize_jetInclude {A : Type*} [CommRing A] (q : Seeds →+* A) (s : Seeds) :
    specializeJets q (jetInclude s) = MvPolynomial.C (q s) := by
  have h := RingHom.congr_fun presentation_jetInclude s
  change seedPresentation (jetInclude s) = MvPolynomial.C s at h
  simp [specializeJets, h]
private theorem specialize_ker {A : Type*} [CommRing A] (q : Seeds →+* A) :
    RingHom.ker (specializeJets q) = (RingHom.ker q).map jetInclude := by
  rw [specializeJets, ← RingHom.comap_ker, MvPolynomial.ker_map, ← presentation_jetInclude,
    ← Ideal.map_map,
    Ideal.comap_map_of_bijective seedPresentation.toRingHom seedPresentation.bijective]
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem clear_denominators {A : Type*} [CommRing A] [Nontrivial A]
    (q : Seeds →+* A) (hq : Function.Surjective q) (J : Ideal Ambient) (f : Ambient)
    (hf : specializeJets ((algebraMap A (FractionRing A)).comp q) f ∈
      J.map (specializeJets ((algebraMap A (FractionRing A)).comp q))) :
    ∃ s : Seeds, q s ≠ 0 ∧ jetInclude s * f ∈ J ⊔ (RingHom.ker q).map jetInclude := by
  let e := specializeJets q
  let a := algebraMap (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) (FractionRing A))
  have he : Function.Surjective e :=
    (MvPolynomial.map_surjective _ hq).comp seedPresentation.surjective
  have hcomp : specializeJets ((algebraMap A (FractionRing A)).comp q) = a.comp e := by
    apply RingHom.ext
    intro f
    change MvPolynomial.map ((algebraMap A (FractionRing A)).comp q) (seedPresentation f) = _
    rw [← MvPolynomial.map_map]
    rfl
  rw [hcomp, ← Ideal.map_map] at hf
  change a (e f) ∈ (J.map e).map a at hf
  obtain ⟨_, ⟨d, hd, rfl⟩, hmem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      ((nonZeroDivisors A).map (MvPolynomial.C (σ := Fin 2))) _ (J.map e) (e f)).mp hf
  obtain ⟨s, hs⟩ := hq d
  rw [← hs, ← specialize_jetInclude, ← map_mul] at hmem
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ he,
    ← RingHom.ker_eq_comap_bot, specialize_ker] at hmem
  exact ⟨s, hs.symm ▸ nonZeroDivisors.ne_zero hd, hmem⟩
theorem proj_deg {A : Type} [CommRing A] (a : Seeds →+* A) {P : Jet} {s : Shape}
    (cap : RowCaps P s) : (specializeJets a (toJet P)).totalDegree ≤ s.U := by
  let t := specializeJets a
  let e : Seeds →+* MvPolynomial (Fin 2) A := MvPolynomial.map (a.comp MvPolynomial.C)
  let y : A := a (MvPolynomial.X 0)
  let v : A := a (MvPolynomial.X 1)
  let b : Equation →+* MvPolynomial (Fin 2) A := eval₂RingHom e (MvPolynomial.C y)
  have hroot : t.comp (rootIncl.comp toRoot) = b := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, toRoot, b, coe_eval₂RingHom, eval₂_C]
      exact RingHom.congr_fun (specialize_seed a) c
    · simp only [RingHom.comp_apply, toRoot, b, coe_eval₂RingHom, eval₂_X, rootIncl,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
      rw [show Fin.castLE (by decide : 3 ≤ 4) (2 : Fin 3) = Fin.natAdd 2 (0 : Fin 2) from rfl]
      exact specialize_jet_var a 0
  have hjetHom : t.comp toJet = eval₂RingHom b (MvPolynomial.C v) := by
    apply Polynomial.ringHom_ext
    · intro Q
      simpa only [RingHom.comp_apply, toJet, coe_eval₂RingHom, eval₂_C] using
        RingHom.congr_fun hroot Q
    · simp only [RingHom.comp_apply, toJet, coe_eval₂RingHom, eval₂_X]
      rw [show (3 : Fin 4) = Fin.natAdd 2 (1 : Fin 2) from rfl]
      exact specialize_jet_var a 1
  have hjet (Q : Jet) : t (toJet Q) =
      Q.eval₂ b (MvPolynomial.C v) :=
    RingHom.congr_fun hjetHom Q
  have mult (q : MvPolynomial (Fin 2) A) (z : A) (n : ℕ) :
      (q * (MvPolynomial.C z)^n).totalDegree ≤ q.totalDegree := by
    rw [← map_pow]
    exact (MvPolynomial.totalDegree_mul q (MvPolynomial.C (z^n))).trans (by rw [MvPolynomial.totalDegree_C,Nat.add_zero])
  rw [show specializeJets a (toJet P) = _ from hjet P, eval₂_eq_sum, Polynomial.sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  refine (mult _ _ _).trans ?_
  simp only [b,coe_eval₂RingHom,eval₂_eq_sum,Polynomial.sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k hk
  refine (mult _ _ _).trans (le_trans ?_ (cap j k (Polynomial.mem_support_iff.mp hk)).2.2)
  unfold MvPolynomial.totalDegree
  apply Finset.sup_mono
  exact (MvPolynomial.support_map_subset (a.comp MvPolynomial.C) ((P.coeff j).coeff k))

section
open MvPolynomial
theorem fibre_power {F : Type} [Field F] [CharP F K1.p]
    {I : Ideal (MvPolynomial (Fin 2) F)} (pi : I.IsPrime)
    {g : MvPolynomial (Fin 2) F} (eq : I = Ideal.span {g}) (gn : g ≠ 0)
    (small : g.totalDegree < K1.p)
    {r : ℕ} (rs : r < K1.p) {f : MvPolynomial (Fin 2) F} (h : fibreContact I f r) :
    f ∈ I^(r+1) := by
  have mg : g ∈ I := eq.symm ▸ Ideal.mem_span_singleton_self g
  have hv : g.vars.Nonempty := by
    by_contra! he
    have hc := vars_eq_empty_iff_eq_C.mp he
    have hn : g.coeff 0 ≠ 0 := fun hz => gn (by rw [hc,hz,map_zero])
    have hu : IsUnit g := by
      rw [hc]; exact (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
    exact pi.ne_top (Ideal.eq_top_of_isUnit_mem _ mg hu)
  obtain ⟨i, hi⟩ := hv
  have pos := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
  have lt := (degreeOf_le_totalDegree g i).trans_lt small
  have castN (n : ℕ) (hp : 0 < n) (hl : n < K1.p) : (n : F) ≠ 0 :=
    fun hz => (not_le_of_gt hl) (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff F K1.p n).mp hz))
  have out : pderiv i g ∉ I := by
    rw [eq,Ideal.mem_span_singleton]
    rintro ⟨b,hb⟩
    have nz := pderiv_ne_zero_of_natCast_ne_zero i g (castN _ pos lt)
    have bn : b ≠ 0 := fun hz => nz (by rw [hb,hz,mul_zero])
    have bd := degreeOf_pderiv_le_sub_one i g
    rw [hb,degreeOf_mul_eq gn bn] at bd
    omega
  have div (n : ℕ) (ns : n ≤ r) (q : MvPolynomial (Fin 2) F) (test : fibreContact I q n) :
      g^(n+1) ∣ q := by
    induction n generalizing q with
    | zero =>
      rw [pow_one,← Ideal.mem_span_singleton,←eq]
      exact test [] (by simp)
    | succ n ih =>
      have cut : fibreContact I (pderiv i q) n := by
        intro w hw
        have app : partialWord (pderiv i q) w = partialWord q (w ++ [i]) := by
          induction w with
          | nil => rfl
          | cons j t it =>
            rw [List.cons_append,partialWord,partialWord,it (by simp at hw;omega)]
        rw [app]
        exact test _ (by simp;omega)
      have dh := ih (by omega) _ cut
      obtain ⟨b, hb⟩ := ih (by omega) q (fun w hw => test w (by omega))
      rw [hb,pderiv_mul,pderiv_pow] at dh
      have hh := (dvd_add_left (dvd_mul_right (g ^ (n+1)) (pderiv i b))).mp dh
      have d : g ∣ (n+1 : ℕ) * pderiv i g * b := by
        rw [pow_succ] at hh
        apply (mul_dvd_mul_iff_left (pow_ne_zero n gn)).mp
        simpa only [Nat.add_sub_cancel] using
          (show g^n * g ∣ g^n * ((↑(n+1 : ℕ)) * pderiv i g * b) from by
            convert hh using 1; simp only [Nat.add_sub_cancel]; ring)
      have u : IsUnit ((↑(n+1 : ℕ)) : MvPolynomial (Fin 2) F) := by
        simpa using (isUnit_iff_ne_zero.mpr (castN (n+1) (by omega) (by omega))).map
          (MvPolynomial.C (σ := Fin 2))
      have bf := (pi.mem_or_mem (show (↑(n+1 : ℕ)) * pderiv i g * b ∈ I from
        by rw [eq, Ideal.mem_span_singleton];exact d)).resolve_left
        (fun h0 => (pi.mem_or_mem h0).elim (fun hm => pi.ne_top (Ideal.eq_top_of_isUnit_mem _ hm u)) out)
      rw [hb,pow_succ g (n+1)]
      exact mul_dvd_mul_left _ (by rw [eq,Ideal.mem_span_singleton] at bf;exact bf)
  rw [eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact div r le_rfl f h
end
theorem order_all {I : Ideal Ambient} (act : Active I) {P : Jet} {s : Shape}
    (cap : RowCaps P s) (small : s.U < K1.p) {r : ℕ} (rs : r < K1.p)
    (nat : Native I (r+1) P) : orderOn I P (r+1) := by
  by_cases dualI : dual I
  · exact HelperPrefix.dual_order_of_tests act dualI _ _ rs (fun w hw => nat w (by omega))
  letI : I.IsPrime := act.prime
  letI : (I.comap jetInclude).IsPrime := Ideal.comap_isPrime jetInclude I
  let F := imageFibreMap I
  let J := I.map F
  haveI : CharP FX K1.p := charP_of_injective_ringHom seedEmbedding.injective K1.p
  haveI : CharP (JetImageField I) K1.p := charP_of_injective_ringHom
    (((jetImageMap I).comp (MvPolynomial.C (R:=FX))).injective) K1.p
  have test : fibreContact J (F (toJet P)) r := by
    intro w hw
    change partialWord (specializeJets (jetImageMap I) (toJet P)) w ∈ J
    rw [←specialize_shiftedWord]
    exact Ideal.mem_map_of_mem F (nat w (by omega))
  have high : F (toJet P) ∈ J ^ (r+1) := by
    by_cases z : F (toJet P) = 0
    · rw [z];exact Ideal.zero_mem _
    have mem : F (toJet P) ∈ J := test [] (by simp)
    obtain ⟨g,hg⟩ := fibre_principal I act dualI (fun he => z (Ideal.mem_bot.mp (show F (toJet P) ∈ (⊥ : Ideal (GenericFibre I)) from (show J = ⊥ from he) ▸ mem)))
    change J = Ideal.span {g} at hg
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp (show F (toJet P) ∈ Ideal.span {g} by rwa [←hg])
    have gn : g ≠ 0 := fun hz => z (by rw [hq,hz,zero_mul])
    have qn : q ≠ 0 := fun hz => z (by rw [hq,hz,mul_zero])
    have lt : (F (toJet P)).totalDegree < K1.p := (proj_deg (jetImageMap I) cap).trans_lt small
    rw [hq,MvPolynomial.totalDegree_mul_of_isDomain gn qn] at lt
    exact fibre_power (fibre_prime I) hg gn (by omega) rs test
  unfold J at high
  rw [← Ideal.map_pow] at high
  have cle := clear_denominators (A := JetImageRing I) (Ideal.Quotient.mk (I.comap jetInclude))
    Ideal.Quotient.mk_surjective (I^(r+1)) (toJet P) high
  obtain ⟨a, ha, hm⟩ := cle
  unfold orderOn
  rw [ite_eq_right dualI, imageIdeal_eq]
  refine ⟨jetInclude a, ?_, ?_⟩
  · intro h
    exact ha ((Ideal.Quotient.eq_zero_iff_mem (I := I.comap jetInclude)).mpr h)
  · rw [Ideal.mk_ker] at hm
    exact hm
end
end Rank80
