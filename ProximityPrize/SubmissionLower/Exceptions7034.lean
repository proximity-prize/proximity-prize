import ProximityPrize.SubmissionLower.Box7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

def differential (f : Poly4) : Poly4 := pderivX f + MvPolynomial.X 2 * pderiv 1 f

lemma differential_cap {f : Poly4} (hr : (box f).r = 0) :
    box (differential f) ≤ ⟨(box f).d,1,(box f).a,(box f).b⟩ := by
  apply box_le
  intro m hm
  rcases mem_union.mp (support_add hm) with h | h
  · obtain ⟨h1,h2,h3,h4⟩ := box_mem (support_pderivX_subset f h)
    exact ⟨h1,by omega,h3,h4⟩
  obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
  rw [support_X,mem_singleton] at hp; subst hp
  rw [mem_support_iff,coeff_pderiv] at hq
  have hu : f.coeff (q + Finsupp.single 1 1) ≠ 0 := fun h0 => hq (by simp [h0])
  have hc := box_mem (mem_support_iff.mpr hu)
  simp only [Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq,↓reduceIte] at hc ⊢
  omega

private lemma diff_eval_aux (n : ℕ) (J : Fin 4 → BaseField)
    (h0 : dX (J 0) = J 1) (h3 : dX (J 3) = 0) :
    let v := ![J 3 ^ n,J 0,J 1,J 3]
    dX (v 0) = 0 ∧ dX (v 1) = v 2 ∧ dX (v 3) = 0 := by
  have h : dX (J 3 ^ n) = 0 := by rw [dX_pow,h3,mul_zero]
  exact ⟨h,h0,h3⟩

lemma differential_vanish {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) {f : Poly4} (hr : (box f).r = 0)
    (hvan : eval (labelJet M F γ) f = 0) : eval (labelJet M F γ) (differential f) = 0 := by
  have h2 : f.degreeOf 2 = 0 := by rw [degreeOf_eq_sup];exact hr
  obtain ⟨hv0,hv1,hz⟩ : dX (labelJet M F γ 0) = 0 ∧
      dX (labelJet M F γ 1) = labelJet M F γ 2 ∧ dX (labelJet M F γ 3) = 0 :=
    diff_eval_aux p7000 (jetPoint M F γ) (dX_algebraMap _) (dX_C _)
  generalize labelJet M F γ = v at *
  have hv := dX_eval v f
  rw [hvan,dX_zero,Fin.sum_univ_four,hv0,hv1,pderiv_eq_zero_of_degreeOf_eq_zero h2,hz] at hv
  simpa [differential,mul_comm] using hv.symm

lemma no_diff_div {θ : Poly4} (hθ_irr : Irreducible θ) (hr : (box θ).r = 0)
    (ht_pos : 1 ≤ (box θ).d) (ht_lt : (box θ).d < p7000) : ¬ θ ∣ differential θ := by
  have hE0 (m) (hm : m ∈ θ.support) := Nat.eq_zero_of_le_zero ((box_mem hm).2.1.trans hr.le)
  change 1 ≤ (exactClass4 θ).1.2.1 at ht_pos
  change (exactClass4 θ).1.2.1 < p7000 at ht_lt

  have hdeg1_eq : θ.degreeOf 1 = (exactClass4 θ).1.2.1 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    change θ.support.sup (fun m => m 1) = θ.support.sup (fun m => m 1 + m 2)
    refine Finset.sup_congr rfl fun m hm => by rw [hE0 m hm, add_zero]
  have hp1_ne : MvPolynomial.pderiv 1 θ ≠ 0 := by
    have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 1)
    have hm1 : m 1 = θ.degreeOf 1 := by rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
    let m' : Fin 4 →₀ ℕ := m - Finsupp.single (1 : Fin 4) (1 : ℕ)
    have hm'a : m' + Finsupp.single (1 : Fin 4) (1 : ℕ) = m := by
      ext j; by_cases hj : j = 1
      · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [m', Ne.symm hj]
    have hm'1 : m' 1 + 1 = (exactClass4 θ).1.2.1 := by
      simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same, hm1, hdeg1_eq]; omega
    intro h0
    have hc := congrArg (fun p : Poly4 => p.coeff m') h0
    rw [MvPolynomial.coeff_pderiv, hm'a] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [← Nat.cast_one, ← Nat.cast_add, hm'1] at hc
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
      (Koala7000.StaticDiff.natCast_ne_zero_baseField (by omega) ht_lt) hc

  have hne {P : Poly4} (hp : ∀ m ∈ P.support, m 2 = 0) : pderiv 2 P = 0 := by
    apply pderiv_eq_zero_of_degreeOf_eq_zero
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ hm => (hp _ hm).le)
  have hpx := hne (P := pderivX θ) (fun m hm => hE0 m (support_pderivX_subset θ hm))
  have hp1 := hne (Koala7000.StaticDiff.EFree_pderiv hE0 1)
  rintro ⟨q,hq⟩
  have hc := congrArg (fun z : Poly4 => pderiv 2 z) hq
  simp only [differential,map_add,hpx,pderiv_mul,pderiv_X_self,hp1,hne hE0,one_mul,mul_zero,zero_mul,
    zero_add,add_zero] at hc
  have hle := degree_le_div 1 hp1_ne (show θ ∣ pderiv 1 θ from ⟨_,hc⟩)
  have hlt := degreeOf_pderiv_le_sub_one (1 : Fin 4) θ
  omega


/-- Conjugate the coefficients and exchange the seed slots. -/
def swapSeed : Fin 4 ≃ Fin 4 where
  toFun := ![3,1,2,0]
  invFun := ![3,1,2,0]
  left_inv := by intro i;fin_cases i <;> rfl
  right_inv := by intro i;fin_cases i <;> rfl

def conjugate (f : Poly4) : Poly4 :=
  rename swapSeed (MvPolynomial.map σB.symm.toRingHom f)

lemma conjugate_ne {f : Poly4} (hf : f ≠ 0) : conjugate f ≠ 0 := by
  intro h0
  apply hf
  apply (MvPolynomial.map_injective σB.symm.toRingHom σB.symm.injective)
  apply (rename_injective _ swapSeed.injective)
  rw [map_zero,map_zero]
  exact h0

lemma conjugate_cap (f : Poly4) :
    box (conjugate f) ≤ ⟨(box f).d,(box f).r,(box f).b,(box f).a⟩ := by
  apply box_le
  intro m hm
  rw [conjugate,support_rename_of_injective swapSeed.injective,
    support_map_of_injective (f := σB.symm.toRingHom) f σB.symm.injective] at hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  change (Finsupp.mapDomain swapSeed q) (swapSeed 1) + (Finsupp.mapDomain swapSeed q) (swapSeed 2)
    ≤ (box f).d ∧ (Finsupp.mapDomain swapSeed q) (swapSeed 2) ≤ (box f).r ∧
    (Finsupp.mapDomain swapSeed q) (swapSeed 0) ≤ (box f).b ∧
    (Finsupp.mapDomain swapSeed q) (swapSeed 3) ≤ (box f).a
  simp only [Finsupp.mapDomain_apply_of_injective swapSeed.injective]
  exact ⟨(box_mem hq).1,(box_mem hq).2.1,(box_mem hq).2.2.2,(box_mem hq).2.2.1⟩

lemma conjugate_eval (f : Poly4) (v : Fin 4 → BaseField) :
    σB (eval v (conjugate f)) = eval (fun i => σB (v (swapSeed i))) f := by
  unfold conjugate
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,map_X,rename_X,eval_X]

private lemma swap_eval_aux (n : ℕ) (J : Fin 4 → BaseField)
    (h0 : σB (J 0) = J 0) (h1 : σB (J 1) = J 1) (hz : σB (J 3) = J 3 ^ n) :
    let v := ![J 3 ^ n,J 0,J 1,J 3]
    σB (v (swapSeed 0)) = v 0 ∧ σB (v (swapSeed 1)) = v 1 ∧ σB (v (swapSeed 2)) = v 2 :=
  ⟨hz,h0,h1⟩

lemma conjugate_vanish {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {γ : K} (hγ : γ ∈ Γ) {f : Poly4} (ha : (box f).a = 0)
    (hv : eval (labelJet M F γ) f = 0) : eval (labelJet M F γ) (conjugate f) = 0 := by
  obtain ⟨hj0,hj1,hj2⟩ : σB (labelJet M F γ (swapSeed 0)) = labelJet M F γ 0 ∧
      σB (labelJet M F γ (swapSeed 1)) = labelJet M F γ 1 ∧
      σB (labelJet M F γ (swapSeed 2)) = labelJet M F γ 2 := by
    obtain ⟨h0,h1,_,hz⟩ := σB_jetPoint_fixed M F hγ
    exact swap_eval_aux p7000 (jetPoint M F γ) h0 h1 hz
  generalize labelJet M F γ = v at *
  apply σB.injective
  rw [conjugate_eval,map_zero,← hv,eval_eq',eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  have h3 : m 3 = 0 := Nat.eq_zero_of_le_zero ((box_mem hm).2.2.1.trans ha.le)
  rw [Fin.prod_univ_four,Fin.prod_univ_four,hj0,hj1,hj2,h3,pow_zero,pow_zero]


open Koala7014.Bezout4Cap (HasCap4)
open Koala7000.StaticDiff (staticJetPoint eval_staticJetPoint_eq_jetPoint isZFree_of_hasCap4
  static_lower_count cpConst b7000 T7000 n7000)

lemma fee_floor (x y : Box) (s t : ℕ) (hx : x.r ≤ x.d) (hst : t ≤ s) (hby : 1 ≤ y.b) :
    10 * zht x + 21307064330 * (x.d : ℤ) ≤ fee x y s t := by
  have h : (⟨0,0,0,1⟩ : Box) ≤ y := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,hby⟩
  refine le_trans ?_ (fee_mono_right h hx hst)
  have hm : 0 ≤ mix x s t := by unfold mix;have : 0 ≤ (s : ℤ) - t := (by omega); positivity
  have h0 : mix x 0 0 = 0 := by simp [mix]
  have h1 : mix ⟨0,0,0,1⟩ s t = 0 := by simp [mix]
  unfold fee
  simp only [h0,h1,show zht ⟨0,0,0,1⟩ = 2130706433 from by decide, Nat.cast_zero]
  omega

lemma count_no_spatial {u del} (M : P1.ModelAt 35289 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178963 M Γ)
    {f : Poly4} (hn : f ≠ 0) (hd : (box f).d = 0) (ha : (box f).a < p7000)
    {Δ : Finset K} (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) f = 0) :
    (Δ.card : ℤ) ≤ zht (box f) := by
  have hp := post_cap (f := f) le_rfl
  have h0 (i : Fin 4) (hi : i ≠ 3) : (post f).degreeOf i = 0 := by
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
    have h : m 0 + m 1 + m 2 ≤ (box f).d := (hp m hm).2.2.2.2
    fin_cases i
    · exact (Nat.le_add_right _ _).trans (((Nat.le_add_right _ _).trans h).trans hd.le)
    · exact (Nat.le_add_left _ _).trans (((Nat.le_add_right _ _).trans h).trans hd.le)
    · exact (Nat.le_add_left _ _).trans (h.trans hd.le)
    · exact (hi rfl).elim
  have hc := vertical_zeros M F (post_ne hn ha)
    ⟨h0 0 (by decide),h0 1 (by decide),h0 2 (by decide)⟩ (Δ := Δ) (by
      intro γ hγ; rw [post_eval];exact hv γ hγ)
  have hb : (post f).degreeOf 3 ≤ (box f).a + p7000*(box f).b := by
    rw [degreeOf_eq_sup]
    exact Finset.sup_le fun m hm => (hp m hm).1
  unfold zht
  exact_mod_cast hc.trans hb

lemma cp_bound (k : ℕ) (hk : k ≤ 135214) : cpConst k ≤ 600000 := by
  simp only [cpConst,T7000,n7000]
  refine max_le (by decide) (max_le (by omega) ?_)
  have ha : 0 < 178963 - k := by omega
  have hb : ((2 * k + 8) * (262144 - 178963) + (178963 - k) - 1) / (178963 - k) ≤ 599988 := by
    rw [Nat.div_le_iff_le_mul_add_pred ha]
    omega
  omega

lemma count_static {u del} (M : P1.ModelAt 35289 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178963 M Γ) (hlo : 3510 ≤ M.overhead) (hhi : M.overhead ≤ 4143)
    {f : Poly4} (hn : f ≠ 0) (hd : (box f).d ≤ 118) (ha : (box f).a = 0) (hb : (box f).b = 0)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) f = 0) :
    (Δ.card : ℤ) ≤ 2130706433 * ((box f).d : ℤ) := by
  let d := (box f).d
  have hd' : d < p7000 := hd.trans_lt (by decide)
  have hp := post_cap (f := f) le_rfl
  have hcap : HasCap4 (post f) ((d,d,0,d),0) := by
    have hr := Box.rd f
    intro m hm
    obtain ⟨h1,h2,h3,h4,h5⟩ := hp m hm
    exact ⟨h1.trans (by simp [Box.cls,ha,hb]),h2,h3.trans hr,h4.trans hr,h5⟩
  have hc := static_lower_count M F (by omega) hhi hd' (post_ne hn (ha.trans_lt (by decide))) hcap hs (by
    intro γ hγ
    rw [eval_staticJetPoint_eq_jetPoint M F γ (isZFree_of_hasCap4 hcap),post,along_eval]
    exact hv γ hγ)
  have hN : Δ.card ≤ cpConst (b7000 + M.overhead.toNat) * d^2 := by exact_mod_cast hc
  have hx := cp_bound (b7000 + M.overhead.toNat) (by unfold b7000;omega)
  have hf : Δ.card ≤ 2130706433 * d := by
    rw [sq,← mul_assoc] at hN
    exact hN.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul hx hd).trans (by decide)))
  exact_mod_cast hf

end
end Koala7034
