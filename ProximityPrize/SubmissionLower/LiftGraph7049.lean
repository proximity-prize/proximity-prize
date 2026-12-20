import ProximityPrize.SubmissionLower.LiftHasse7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftGraph7049 : CommRing Poly5 := inferInstance


namespace Extra

def arrow : Fin 4 → Fin 5 := ![0,1,3,4]
def forget (n : ℕ) : Poly4 →ₐ[BaseField] Poly4 :=
  aeval ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 3,(MvPolynomial.X 3)^n]
def foldYZ : Poly4 →ₐ[BaseField] Poly4 := aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 2]
def gate (n : ℕ) : Poly4 := MvPolynomial.X 3 - MvPolynomial.X 2 ^ n

def Independent (S : Ideal Poly4) : Prop :=
  ∀ f : Poly4, f ≠ 0 → f.degreeOf 2 = 0 → f ∉ S

variable {n : ℕ}

lemma gate_mem (f : Poly4) : f - foldYZ ((forget n) f) ∈ Ideal.span {(gate n)} := by
  let I := Ideal.span {(gate n)}
  let π := Ideal.Quotient.mkₐ BaseField I
  have he : π = π.comp (foldYZ.comp (forget n)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [foldYZ,forget]
    · simp [foldYZ,forget]
    · simp [foldYZ,forget]
    · change π (MvPolynomial.X 3) = π (foldYZ (forget n (MvPolynomial.X 3)))
      rw [forget,aeval_X]
      change π (MvPolynomial.X 3) = π (foldYZ ((MvPolynomial.X 3)^n))
      rw [map_pow,foldYZ,aeval_X]
      change Ideal.Quotient.mk I (MvPolynomial.X 3) = Ideal.Quotient.mk I ((MvPolynomial.X 2)^n)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self (gate n))
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he f)

lemma gate_large (hn : 1 < n) : n ≤ (gate n).totalDegree := by
  have h : (MvPolynomial.X 2 : Poly4) ^ n = MvPolynomial.X 3 - (gate n) := by simp [gate]
  have h1 := totalDegree_sub (MvPolynomial.X 3 : Poly4) (gate n)
  rw [←h,totalDegree_X_pow,totalDegree_X] at h1
  exact (le_max_iff.mp h1).resolve_left (by omega)

lemma forget_zero {f : Poly4} (i : Fin 4) (h : i = 2) :
    ((forget n) f).degreeOf i = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [forget]
  | add a b ha hb =>
    rw [map_add]
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_add_le _ _ _).trans (by rw [ha,hb];simp)
  | mul_X a j ha =>
    rw [map_mul]
    have he : ((forget n) (MvPolynomial.X j)).degreeOf i = 0 := by
      subst i <;> fin_cases j <;>
        simp [forget,degreeOf_X_of_ne]
      all_goals apply Nat.eq_zero_of_le_zero; apply le_trans (degreeOf_pow_le _ _ _);simp [degreeOf_X_of_ne]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ha,he]))

lemma arrow_eval (f : Poly4) :
    Polynomial.eval (powZ n) ((pack BaseField).symm (rename arrow f)) = (forget n) f := by
  let E : Poly5 →ₐ[BaseField] Poly4 :=
    Polynomial.eval₂AlgHom (AlgHom.id BaseField Poly4) (powZ n) (fun _ => Commute.all _ _)
  have h : E.comp ((pack BaseField).symm.toAlgHom.comp (rename arrow)) = (forget n) := by
    apply MvPolynomial.algHom_ext
    intro i
    have h0 (j : Fin 4) : (pack BaseField).symm (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
      apply (pack BaseField).injective
      rw [AlgEquiv.apply_symm_apply,pack_C,rename_X]
    have h4 : (pack BaseField).symm (MvPolynomial.X 4) = Polynomial.X := by
      apply (pack BaseField).injective
      rw [AlgEquiv.apply_symm_apply,pack_X]
    simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,rename_X,forget,aeval_X]
    fin_cases i
    · change E ((pack BaseField).symm (MvPolynomial.X (0:Fin 4).castSucc)) = _
      rw [h0]; exact Polynomial.eval_C
    · change E ((pack BaseField).symm (MvPolynomial.X (1:Fin 4).castSucc)) = _
      rw [h0]; exact Polynomial.eval_C
    · change E ((pack BaseField).symm (MvPolynomial.X (3:Fin 4).castSucc)) = _
      rw [h0]; exact Polynomial.eval_C
    · change E ((pack BaseField).symm (MvPolynomial.X 4)) = _
      rw [h4]
      change Polynomial.eval (powZ n) Polynomial.X = (powZ n)
      rw [Polynomial.eval_X]
  exact DFunLike.congr_fun h f

lemma gate_contraction {S : Ideal Poly4} (hfree : Independent S) :
    ((locus (powZ n) S).map (pack BaseField)).comap (rename arrow).toRingHom = Ideal.span {(gate n)} := by
  have he (f : Poly4) : rename arrow f ∈ (locus (powZ n) S).map (pack BaseField) ↔ (forget n) f ∈ S := by
    conv_lhs => rw [←(pack BaseField).apply_symm_apply (rename arrow f)]
    rw [mem_pack,mem_locus,arrow_eval]
  apply le_antisymm
  · intro f hf
    have hzero : (forget n) f = 0 := by
      by_contra hn
      exact hfree _ hn (forget_zero 2 rfl) ((he f).mp hf)
    simpa only [hzero,map_zero,sub_zero] using gate_mem (n:=n) f
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply (he (gate n)).mpr
    have hg : (forget n) (gate n) = 0 := by simp [forget,gate]
    rw [hg];exact S.zero_mem

lemma graph_floor (hp : 1 < n) {S : Ideal Poly4} (hs : S.IsPrime) (hd : d4 S = 3) (hfree : Independent S) :
    (n : ℚ) ≤ affineDegree ((locus (powZ n) S).map (pack BaseField)) := by
  have hn : (gate n) ≠ 0 := by
    intro hz
    have h := gate_large hp
    rw [hz,totalDegree_zero] at h
    omega
  have htop : Ideal.span {(gate n)} ≠ ⊤ := by
    intro ht
    have h := gate_contraction (n:=n) hfree
    rw [ht] at h
    have h1 : rename arrow (1 : Poly4) ∈ (locus (powZ n) S).map (pack BaseField) :=
      show (1 : Poly4) ∈ ((locus (powZ n) S).map (pack BaseField)).comap (rename arrow).toRingHom by
        rw [h];trivial
    rw [map_one,←map_one (pack BaseField),mem_pack,mem_locus,Polynomial.eval_one] at h1
    exact hs.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hi := natDegree_affineHilbertPolynomial_span_singleton_add_one hn htop
  rw [Nat.card_fin] at hi
  have hj : d5 (locus (powZ n) S) = 3 := (locus_dim _ _).trans hd
  refine le_trans ?_ (degree_projection arrow (gate_contraction hfree) (by omega) hj)
  rw [affineDegree_span_singleton hn]
  exact_mod_cast gate_large hp

end Extra


open Koala7000.FloorBeforeFrob (specFrob)
variable {p : Poly4} {F : Poly5} {d t u w a b : ℕ}
abbrev base (p : Poly4) := pack BaseField (Polynomial.C p)

lemma base_prime (hp : Irreducible p) : Irreducible (base p) :=
  (MulEquiv.irreducible_iff (pack BaseField)).mpr (Polynomial.prime_C_iff.mpr hp.prime).irreducible

lemma base_mem : ∀ {S : Ideal Poly4}, base p ∈ sheet S ↔ p ∈ S := by
  intro S
  rw [base,sheet_mem,Polynomial.eval_C]

lemma base_bound (hp : HasCap4 p ((d,t,u,w),a)) : (base p).totalDegree ≤ d+a := by
  have hs : Size (Polynomial.C p) ((d,t,u,w),a) 0 := by
    refine ⟨by simp,fun j => ?_⟩
    rw [Polynomial.coeff_C]
    split
    · exact hp
    · exact hasCap4_zero _
  simpa only [Nat.add_zero] using box_total hs

lemma deg_le_dvd {f g : Poly4} (i : Fin 4) (hg : g ≠ 0) (hd : f ∣ g) :
    f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨q,rfl⟩ := hd
  obtain ⟨hf,hq⟩ := mul_ne_zero_iff.mp hg
  rw [degreeOf_mul_eq hf hq]
  omega

/-- A small equation that vanishes on the entire specialized hypersurface
    vanishes coefficientwise before specialization. -/
lemma lift_hypersurface (hp : Irreducible p) (he : 0 < p.degreeOf 2)
    (hn : (base p).totalDegree * (pack BaseField F).totalDegree < p7000)
    (hs : p ∣ specFrob F) : base p ∣ pack BaseField F := by
  let S := Ideal.span {p}
  have hsp : S.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hsd : d4 S = 3 := by
    have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero hsp.ne_top
    rw [Nat.card_fin] at hh
    exact Nat.succ.inj hh
  have hi : Extra.Independent S := by
    intro f hf h2 h
    have hdeg := deg_le_dvd 2 hf (show p ∣ f from Ideal.mem_span_singleton.mp h)
    omega
  have hS := sheet_prime hsp
  have hdim : (affineHilbertPolynomial (sheet S)).natDegree = 3 := (locus_dim _ _).trans hsd
  have hb := base_prime hp
  have h0 : (Ideal.span {base p}).IsPrime := (Ideal.span_singleton_prime hb.ne_zero).mpr hb.prime
  by_contra hnd
  have hbad : pack BaseField F ∉ Ideal.span {base p} := fun h => hnd (Ideal.mem_span_singleton.mp h)
  have hle : wall (base p) (pack BaseField F) ≤ sheet S := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (base_mem.mpr (Ideal.subset_span rfl)))
      ((Ideal.span_singleton_le_iff_mem _).mpr (sheet_mem.mpr (Ideal.mem_span_singleton.mpr hs)))
  have hm : (wall (base p) (pack BaseField F)).IsMinimalPrime (sheet S) := by
    refine ⟨⟨hS,hle⟩,fun R hr hr' => ?_⟩
    intro r hmem
    by_contra hnr
    have h4 := natDegree_affineHilbertPolynomial_span_singleton_add_one hb.ne_zero h0.ne_top
    rw [Nat.card_fin] at h4
    have h3 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      h0 hbad le_rfl).1
    have h2 := natDegree_affineHilbertPolynomial_le_of_le hr.2
    have h1 := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hr.1 hnr le_rfl).1
    have hs' : R ⊔ Ideal.span {r} ≤ sheet S := sup_le hr' ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have hh := natDegree_affineHilbertPolynomial_le_of_le hs'
    unfold wall at h2
    omega
  have hh := degree_cut h0 hbad hm
  rw [affineDegree_span_singleton hb.ne_zero] at hh
  have hh' := (Extra.graph_floor (by decide : 1 < p7000) hsp hsd hi).trans hh
  exact (not_le_of_gt hn) (by exact_mod_cast hh')

lemma base_avoids (hz : a < p.degreeOf 3) (hf : F ≠ 0) (hc : Size F ((d,t,u,w),a) b) :
    ¬ base p ∣ pack BaseField F := by
  intro h
  have hd : Polynomial.C p ∣ F := by
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd (pack BaseField).symm h
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hd
  apply hf
  apply Polynomial.ext_iff.mpr
  intro i
  rw [Polynomial.coeff_zero]
  by_contra hi
  apply (not_le_of_gt hz)
  refine (deg_le_dvd 3 hi (hd i)).trans ?_
  rw [degreeOf_eq_sup]
  exact Finset.sup_le fun r hr => (hc.cap i r hr).1


end
end Koala7049.Lift
