-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary029

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- DobbyTightAmbient71 -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace K1_14_1
open K1 K1_14 Polynomial
open scoped BigOperators Polynomial
def trueEligible_dt71 (h : ℕ) (s : Shape) (W j i a : ℕ) (e : Fin 2 →₀ ℕ) : Prop :=
  i + j ≤ s.B ∧ j ≤ s.J ∧ seedWeight e ≤ s.U ∧
    a + (i+j)*(125861+2*h) ≤ W + (s.B+s.J)*(2*h) + j
def ambient_dt71 (h : ℕ) (s : Shape) (W : ℕ) : Submodule L Source where
  carrier := {P | ∀ j i a e, ¬ trueEligible_dt71 h s W j i a e → coeffAt P j i a e = 0}
  zero_mem' := by simp [coeffAt]
  add_mem' := by
    intro P Q hP hQ j i a e he
    have hp := hP j i a e he
    have hq := hQ j i a e he
    unfold coeffAt at hp hq ⊢
    simp [hp, hq]
  smul_mem' := by
    intro b P hP j i a e he
    have hp := hP j i a e he
    unfold coeffAt at hp ⊢
    simp [Polynomial.coeff_smul, hp]
def contacted_dt71 (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) : Submodule L Source :=
  ambient_dt71 h s W ⊓ physical word s
def complete_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) : Submodule L Source :=
  contacted_dt71 h word s W ⊓ poleSpace Crt s
def evaluated_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L) : Banks :=
  fun s W => Submodule.span FX (centerEval '' (complete_dt71 Crt word s W : Set Source))
def rawWidthCond_dt71 (h : ℕ) (s : Shape) (W : ℕ) : Prop :=
  ∀ q ≤ s.B, ∀ j ≤ min q s.J, q*(125861) ≤ W+1+j
def rawVolumeAt_dt71 (h : ℕ) (s : Shape) (W : ℕ) : ℕ :=
  triangle s.U * shapeSum s (fun q j => W+1+j - q*(125861))
end K1_14_1
end
end
section
noncomputable section
set_option autoImplicit true
namespace K1_14_1
open K1 K1_14 Polynomial
open scoped Polynomial
theorem complete_mono_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s s' : Shape} (hm : s.m = s'.m) (hB : s.B = s'.B) (hJ : s.J = s'.J)
    (hU : s.U ≤ s'.U) {W W' : ℕ} (hW : W ≤ W') :
    complete_dt71 Crt word s W ≤ complete_dt71 Crt word s' W' := by
  intro P hP
  rcases SetLike.mem_coe.mp hP with ⟨⟨ha, hp⟩, hc⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j i a e hn
    apply ha j i a e
    intro ⟨hb, hj, hu, hw⟩
    apply hn
    exact ⟨hB ▸ hb, hJ ▸ hj, hu.trans hU, by
      rw [← hB, ← hJ]
      omega⟩
  · intro i a b j e he
    exact hp i a b j e (hm ▸ he)
  · change (jetConstant ((rawBlock D) ^ (s'.B+s'.J)) : RawSource) ∣ forward Crt P
    rw [← hB, ← hJ]
    exact hc
theorem evaluated_mono_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s s' : Shape} (hm : s.m = s'.m) (hB : s.B = s'.B) (hJ : s.J = s'.J)
    (hU : s.U ≤ s'.U) {W W' : ℕ} (hW : W ≤ W') :
    evaluated_dt71 Crt word s W ≤ evaluated_dt71 Crt word s' W' :=
  Submodule.span_mono (Set.image_mono (complete_mono_dt71 Crt word hm hB hJ hU hW))
private theorem centerCoeff_zero_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s W P} (hP : P ∈ evaluated_dt71 Crt word s W)
    (j i : ℕ) (e : Fin 2 →₀ ℕ) (hf : ¬ (i+j ≤ s.B ∧ j ≤ s.J ∧ seedWeight e ≤ s.U)) :
    centerCoeff j i e P = 0 := by
  have hsub : evaluated_dt71 Crt word s W ≤ LinearMap.ker (centerCoeff j i e) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨Q, hQ, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply centerCoeff_eval
      intro a
      exact hQ.1.1 j i a e (fun hh => hf ⟨hh.1, hh.2.1, hh.2.2.1⟩))
  exact LinearMap.mem_ker.mp (hsub hP)
theorem evaluated_shape_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s W P} (hP : P ∈ evaluated_dt71 Crt word s W) (j i : ℕ)
    (hne : ((P.coeff j).coeff i) ≠ 0) :
    i+j ≤ s.B ∧ j ≤ s.J ∧ ((P.coeff j).coeff i).totalDegree ≤ s.U := by
  classical
  let g := (P.coeff j).coeff i
  have he (e) (hes : e ∈ g.support) :
      i+j ≤ s.B ∧ j ≤ s.J ∧ seedWeight e ≤ s.U := by
    by_contra hbad
    exact (MvPolynomial.mem_support_iff.mp hes) (centerCoeff_zero_dt71 Crt word hP j i e hbad)
  obtain ⟨e, heS⟩ := Finset.nonempty_iff_ne_empty.mpr (by simpa [g] using hne :
    g.support ≠ ∅)
  refine ⟨(he e heS).1, (he e heS).2.1, ?_⟩
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  exact fun a ha => (he a ha).2.2
end K1_14_1
end
end
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 16
namespace K1_14_1_2
open K1 K1_14 K1_14_1 Polynomial
open scoped BigOperators
theorem composed_degree_dt71 {h : ℕ} {s : Shape} {W : ℕ} {P : Source}
    (hP : P ∈ ambient_dt71 h s W) (t : Fin 2 → L) (S : (Polynomial L))
    (hd : S.natDegree ≤ 125861+2*h) :
    (composed t S P).natDegree ≤ W+(s.B+s.J)*(2*h) := by
  let d := 125861+2*h
  change S.natDegree ≤ d at hd
  have hd' : S.derivative.natDegree ≤ d-1 :=
    (natDegree_derivative_le S).trans (Nat.sub_le_sub_right hd _)
  have hpred : d-1+1 = d := by dsimp [d]; omega
  rw [composed, evalThree_sum]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [Finset.sum_mul]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hne : ((P.coeff j).coeff i).coeff a ≠ 0 :=
    mem_support_iff.mp ha
  have hw : a+(i+j)*d ≤ W+(s.B+s.J)*(2*h)+j := by
    by_contra hn
    apply hne
    ext e
    exact hP j i a e (fun he => hn he.2.2.2)
  refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (by simp : (C _ : (Polynomial L)).natDegree ≤ 0) (by simp : (Polynomial.X ^ a : (Polynomial L)).natDegree ≤ a))
    (natDegree_pow_le_of_le i hd)) (natDegree_pow_le_of_le j hd')).trans ?_
  have hj : j*(d-1)+j = j*d := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hpred]
  rw [Nat.add_mul] at hw
  omega
theorem span_vanish_dt71 {h : ℕ} {D : PoleData h} {Crt : CRTLift D}
    {word : I → L} {s : Shape} {W : ℕ} (z : K) (S : (Polynomial K))
    (hz : ∀ P ∈ complete_dt71 Crt word s W, composed (seedPair z) (liftPoly S) P = 0)
    {P : Jet} (hP : P ∈ evaluated_dt71 Crt word s W) : jetAt P z S = 0 := by
  let ev := eval₂RingHom (eval₂RingHom (graphEval z) (atX S)) (atX S.derivative)
  change P ∈ Submodule.span FX _ at hP
  change ev P = 0
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨Q, hQ, rfl⟩ := hP
    change jetAt (centerEval Q) z S = 0
    rw [composed_center, hz Q hQ, map_zero]
  | zero => exact map_zero ev
  | add A B _ _ hA hB => rw [map_add, hA, hB, add_zero]
  | smul r A _ hA => rw [Algebra.smul_def, map_mul, hA, mul_zero]
end K1_14_1_2
end
end
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
namespace K1_14_1_3
open K1 K1_14 K1_14_1 Polynomial
open scoped BigOperators Polynomial
private theorem seedCoeff_totalDegree_dt71 (i : Fin 2) (r : ℕ) (P : SeedPoly) :
    (seedCoeff i r P).totalDegree ≤ P.totalDegree := by
  classical
  let g : Fin 2 → MvPolynomial (Option (Fin 2)) L :=
    fun j => MvPolynomial.X (some j) + if j = i then MvPolynomial.X none else 0
  let f : SeedPoly →ₐ[L] MvPolynomial (Option (Fin 2)) L := MvPolynomial.aeval g
  have htrans : translation i = (MvPolynomial.optionEquivLeft L (Fin 2)).toAlgHom.comp f := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i <;> simp [translation, f, g, hj]
  have hg (j : Fin 2) : (g j).totalDegree ≤ 1 := by
    by_cases hj : j = i
    · simpa [g, hj] using (MvPolynomial.totalDegree_add
        (MvPolynomial.X (some j) : MvPolynomial (Option (Fin 2)) L)
        (MvPolynomial.X none))
    · simp [g, hj]
  have hf : (f P).totalDegree ≤ P.totalDegree := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro m hm
    change (MvPolynomial.aeval g (MvPolynomial.monomial m (P.coeff m))).totalDegree ≤ _
    rw [MvPolynomial.aeval_monomial]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (MvPolynomial.le_totalDegree hm)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m j) (hg j))
  change ((translation i P).coeff r).totalDegree ≤ _
  rw [htrans]
  exact (MvPolynomial.totalDegree_coeff_optionEquivLeft_le L (Fin 2) (f P) r).trans hf
theorem ambient_cleared_dt71 {h : ℕ} (D : PoleData h) {s : Shape} {W : ℕ} {Q : Source}
    (hQ : Q ∈ ambient_dt71 h s W) (i : Fin 2) (r : ℕ) :
    cleared D i r Q ∈ ambient_dt71 h s (W+2*h*r) := by
  classical
  intro j k a e he
  simp only [cleared, coeffAt, jetConstant, RingHom.comp_apply]
  rw [coeff_C_mul, coeff_C_mul, coeff_mul, MvPolynomial.coeff_sum]
  simp only [sourceX, coeff_map, MvPolynomial.coeff_C_mul, sourceHasse, mapCoeffs_coeff]
  apply Finset.sum_eq_zero
  rintro ⟨b, c⟩ hbc
  by_cases hb : (D.block i ^ (2*r)).coeff b = 0
  · simp [hb]
  have hbdeg : b ≤ 2*h*r := by
    have hb' := le_natDegree_of_ne_zero hb
    rw [natDegree_pow, D.degree] at hb'
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hb'
  have hbc' : b + c = a := by
    simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hbc
  let A := ((Q.coeff j).coeff k).coeff c
  change (D.block i ^ (2*r)).coeff b * (seedCoeff i r A).coeff e = 0
  by_contra hne
  have hseed : (seedCoeff i r A).coeff e ≠ 0 := fun hz => hne (by simp [hz])
  have ht : seedWeight e ≤ A.totalDegree :=
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hseed)).trans
      (seedCoeff_totalDegree_dt71 i r A)
  have hAnz : A ≠ 0 := fun hz => hseed (by simp [hz])
  have hshape : ∃ d, trueEligible_dt71 h s W j k c d := by
    by_contra hall
    apply hAnz
    apply MvPolynomial.ext
    intro d
    simpa [coeffAt, A] using hQ j k c d (fun hd => hall ⟨d, hd⟩)
  obtain ⟨d, hs, hj, _, hw⟩ := hshape
  have hseedCap : A.totalDegree ≤ s.U := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro d hd
    by_contra hbad
    exact (MvPolynomial.mem_support_iff.mp hd) (hQ j k c d (fun hd' => hbad hd'.2.2.1))
  exact he ⟨hs, hj, ht.trans hseedCap, by omega⟩
end K1_14_1_3
end
end
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace K1_14_1_7
open K1 K1_14 K1_14_1 Polynomial
open scoped BigOperators Polynomial
private abbrev CoeffBox_dt71 (B M U : ℕ) :=
  Fin (B + 1) × Fin (B + 1) × Fin (M + 1) × (Fin 2 → Fin (U + 1))
theorem contacted_finite_dt71 (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) :
    Module.Finite L (contacted_dt71 h word s W) := by
  classical
  let M := W + (s.B+s.J)*(2*h) + s.J
  let f : contacted_dt71 h word s W →ₗ[L] (CoeffBox_dt71 s.B M s.U → L) :=
    LinearMap.pi fun u =>
      (readCoeff u.1.val u.2.1.val u.2.2.1.val
        (Finsupp.equivFunOnFinite.symm fun k => (u.2.2.2 k).val)).comp
          (contacted_dt71 h word s W).subtype
  have hzero (Q : contacted_dt71 h word s W) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    have hA : P ∈ ambient_dt71 h s W := hP.1
    apply Subtype.ext
    change P = 0
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_zero]
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    apply Polynomial.ext
    intro a
    rw [Polynomial.coeff_zero]
    apply MvPolynomial.ext
    intro e
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    change coeffAt P j i a e = 0
    by_cases he : trueEligible_dt71 h s W j i a e
    · obtain ⟨hB, hJ, hU, hW⟩ := he
      have hM : a ≤ M := by dsimp [M]; omega
      have hU' (k : Fin 2) : e k ≤ s.U := by
        apply le_trans _ hU
        rw [seedWeight, Finsupp.sum_fintype _ _ (by simp)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      let u : CoeffBox_dt71 s.B M s.U :=
        (⟨j, by omega⟩, ⟨i, by omega⟩, ⟨a, by omega⟩,
          fun k => ⟨e k, Nat.lt_succ_of_le (hU' k)⟩)
      have hz := congrFun hQ u
      change coeffAt P j i a (Finsupp.equivFunOnFinite.symm (fun k => e k)) = 0 at hz
      exact (Finsupp.equivFunOnFinite.symm_apply_apply e) ▸ hz
    · exact hA j i a e he
  apply Module.Finite.of_injective f
  intro P Q hPQ
  apply sub_eq_zero.mp
  exact hzero (P - Q) (by rw [map_sub, hPQ, sub_self])
theorem contacted_shaped_dt71 {h : ℕ} {word : I → L} {s : Shape} {W : ℕ}
    {P : Source} (hP : P ∈ contacted_dt71 h word s W) : Shaped s P := by
  intro j i a e hn
  have he : trueEligible_dt71 h s W j i a e := by
    by_contra hf
    exact hn (hP.1 j i a e hf)
  exact ⟨he.1, he.2.1, he.2.2.1⟩
end K1_14_1_7
end
end
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace K1_14_1_4
open K1 K1_14 K1_14_1 Polynomial
open scoped Polynomial BigOperators
theorem ambient_degree_dt71 {h s W P} (hp : P ∈ ambient_dt71 h s W) {j i : ℕ}
    (hij : (P.coeff j).coeff i ≠ 0) :
    ((P.coeff j).coeff i).natDegree + (i+j)*(125861+2*h) ≤ W+(s.B+s.J)*(2*h)+j := by
  have hc := leadingCoeff_ne_zero.mpr hij
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show (((P.coeff j).coeff i).leadingCoeff).support ≠ ∅ by simpa using hc)
  have hne := MvPolynomial.mem_support_iff.mp he
  have hel : trueEligible_dt71 h s W j i ((P.coeff j).coeff i).natDegree e := by
    by_contra nh
    exact hne (hp j i _ e nh)
  exact hel.2.2.2
theorem quotient_positions_dt71 {h} {D : PoleData h} (s : Shape) (W : ℕ) {F Q : RawSource}
    (hF : Bounded (125861) (125861-1) (W+(s.B+s.J)*(2*h)) F)
    (he : F = jetConstant ((rawBlock D)^(s.B+s.J)) * Q) :
    ∀ j i, W < (125861)*i+(125861-1)*j → (Q.coeff j).coeff i = 0 := by
  intro j i hw
  by_contra hn
  let G := (F.coeff j).coeff i
  have hc : G = (rawBlock D)^(s.B+s.J) * (Q.coeff j).coeff i := by
    dsimp [G]
    rw [he]
    change ((C (C ((rawBlock D)^(s.B+s.J))) * Q).coeff j).coeff i = _
    rw [coeff_C_mul, coeff_C_mul]
  have hd : G.natDegree = (s.B+s.J)*(2*h) + ((Q.coeff j).coeff i).natDegree := by
    rw [hc, ((rawBlock_monic D).pow _).natDegree_mul' hn, natDegree_pow, rawBlock_degree]
  have hne : G ≠ 0 := by
    rw [hc]
    exact mul_ne_zero ((rawBlock_monic D).pow _).ne_zero hn
  have hb := hF j i G.natDegree (leadingCoeff_ne_zero.mpr hne)
  rw [hd] at hb
  omega
end K1_14_1_4
end
end
section
noncomputable section
set_option autoImplicit true
namespace K1_14_1_5
open K1_14 K1_14_1
open scoped BigOperators
def trueWidth_dt71 (h : ℕ) (s : Shape) (W q j : ℕ) : ℕ :=
  W + (s.B + s.J) * (2 * h) + j + 1 - q * (125861+2*h)
theorem lt_trueWidth_iff_dt71 (h : ℕ) (s : Shape) (W q j a : ℕ) :
    a < trueWidth_dt71 h s W q j ↔
      a + q * (125861+2*h) ≤ W + (s.B + s.J) * (2 * h) + j := by
  unfold trueWidth_dt71
  omega
private abbrev SeedIndex_dt71 (U : ℕ) := Σ t : Fin (U + 1), Fin (t.val + 1)
private def seedExponent_dt71 {U : ℕ} (b : SeedIndex_dt71 U) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![b.1.val - b.2.val, b.2.val]
private theorem seedExponent_zero_dt71 {U : ℕ} (b : SeedIndex_dt71 U) :
    seedExponent_dt71 b 0 = b.1.val - b.2.val := by
  simp [seedExponent_dt71]
private theorem seedExponent_one_dt71 {U : ℕ} (b : SeedIndex_dt71 U) :
    seedExponent_dt71 b 1 = b.2.val := by
  simp [seedExponent_dt71]
private theorem seedWeight_seedExponent_dt71 {U : ℕ} (b : SeedIndex_dt71 U) :
    seedWeight (seedExponent_dt71 b) = b.1.val := by
  rw [seedWeight_eq, seedExponent_zero_dt71, seedExponent_one_dt71]
  have := b.2.isLt
  omega
private theorem seedExponent_injective_dt71 (U : ℕ) :
    Function.Injective (seedExponent_dt71 (U := U)) := by
  rintro ⟨t, b⟩ ⟨t', b'⟩ he
  have ht := congrArg seedWeight he
  simp only [seedWeight_seedExponent_dt71] at ht
  have htotal : t = t' := Fin.ext ht
  subst t'
  have hb := congrArg (fun e : Fin 2 →₀ ℕ => e 1) he
  simp only [seedExponent_one_dt71] at hb
  have hlast : b = b' := Fin.ext hb
  subst b'
  rfl
private theorem exists_seedIndex_dt71 {U : ℕ} (e : Fin 2 →₀ ℕ) (he : seedWeight e ≤ U) :
    ∃ b : SeedIndex_dt71 U, seedExponent_dt71 b = e := by
  let t : Fin (U + 1) := ⟨seedWeight e, by omega⟩
  have ht : t.val = e 0 + e 1 := seedWeight_eq e
  let b : Fin (t.val + 1) := ⟨e 1, by omega⟩
  refine ⟨⟨t, b⟩, Finsupp.ext fun k => ?_⟩
  fin_cases k
  · change seedExponent_dt71 (⟨t, b⟩ : SeedIndex_dt71 U) 0 = e 0
    rw [seedExponent_zero_dt71]
    change t.val - e 1 = e 0
    omega
  · exact seedExponent_one_dt71 ⟨t, b⟩
private theorem card_seedIndex_dt71 (U : ℕ) : Fintype.card (SeedIndex_dt71 U) = triangle U := by
  simp only [SeedIndex_dt71, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => t + 1)]
  have hsum := Finset.sum_range_succ' (fun t : ℕ => t) (U + 1)
  simp only [add_zero] at hsum
  rw [← hsum]
  simp [Finset.sum_range_id, triangle, Nat.mul_comm]
private abbrev MonomialIndex_dt71 (h : ℕ) (s : Shape) (W : ℕ) :=
  Σ q : Fin (s.B + 1), Σ j : Fin (min q.val s.J + 1),
    Fin (trueWidth_dt71 h s W q.val j.val) × SeedIndex_dt71 s.U
private def exponents_dt71 {h : ℕ} {s : Shape} {W : ℕ} (k : MonomialIndex_dt71 h s W) : Exponents :=
  ⟨k.2.1.val, k.1.val - k.2.1.val, k.2.2.1.val, seedExponent_dt71 k.2.2.2⟩
private theorem exponents_eligible_dt71 {h : ℕ} {s : Shape} {W : ℕ} (k : MonomialIndex_dt71 h s W) :
    trueEligible_dt71 h s W (exponents_dt71 k).1 (exponents_dt71 k).2.1 (exponents_dt71 k).2.2.1
      (exponents_dt71 k).2.2.2 := by
  rcases k with ⟨q, j, a, b⟩
  have hq := q.isLt
  have hj := j.isLt
  have hjq := Nat.min_le_left q.val s.J
  have hjJ := Nat.min_le_right q.val s.J
  have hgrade : q.val - j.val + j.val = q.val := by omega
  have hb := b.1.isLt
  simp only [exponents_dt71, trueEligible_dt71, hgrade, seedWeight_seedExponent_dt71]
  exact ⟨by omega, by omega, by omega, (lt_trueWidth_iff_dt71 h s W _ _ _).mp a.isLt⟩
private theorem exists_monomialIndex_dt71 {h : ℕ} {s : Shape} {W j i a : ℕ} {e : Fin 2 →₀ ℕ}
    (hel : trueEligible_dt71 h s W j i a e) :
    ∃ k : MonomialIndex_dt71 h s W, exponents_dt71 k = (j, i, a, e) := by
  obtain ⟨hq, hj, he, ha⟩ := hel
  obtain ⟨b, hb⟩ := exists_seedIndex_dt71 e he
  let q : Fin (s.B + 1) := ⟨i + j, by omega⟩
  let v : Fin (min q.val s.J + 1) := ⟨j, by
    have h : j ≤ min (i + j) s.J := le_min (by omega) hj
    exact Nat.lt_succ_of_le h⟩
  let x : Fin (trueWidth_dt71 h s W q.val v.val) :=
    ⟨a, (lt_trueWidth_iff_dt71 h s W _ _ _).mpr ha⟩
  refine ⟨⟨q, v, x, b⟩, ?_⟩
  simp [exponents_dt71, q, v, x, hb]
private theorem exponents_injective_dt71 (h : ℕ) (s : Shape) (W : ℕ) :
    Function.Injective (exponents_dt71 (h := h) (s := s) (W := W)) := by
  rintro ⟨q, j, a, b⟩ ⟨q', j', a', b'⟩ he
  have hj := congrArg (fun p : Exponents => p.1) he
  have hi := congrArg (fun p : Exponents => p.2.1) he
  change j.val = j'.val at hj
  change q.val - j.val = q'.val - j'.val at hi
  have hlt := j.isLt
  have hlt' := j'.isLt
  have hmin := Nat.min_le_left q.val s.J
  have hmin' := Nat.min_le_left q'.val s.J
  have hq : q = q' := Fin.ext (by omega)
  subst q'
  have hv : j = j' := Fin.ext hj
  subst j'
  have hx : a = a' := Fin.ext (congrArg (fun p : Exponents => p.2.2.1) he)
  subst a'
  have hb : b = b' := seedExponent_injective_dt71 s.U (congrArg (fun p : Exponents => p.2.2.2) he)
  subst b'
  rfl
private def ambientMonomial_dt71 {h : ℕ} {s : Shape} {W : ℕ} (k : MonomialIndex_dt71 h s W) :
    ambient_dt71 h s W := by
  refine ⟨monomialAt (exponents_dt71 k), ?_⟩
  intro j i a e hbad
  rw [coeffAt_monomialAt (exponents_dt71 k) (j, i, a, e), ite_eq_right]
  intro he
  apply hbad
  simpa only [he] using exponents_eligible_dt71 k
private def coordinates_dt71 (h : ℕ) (s : Shape) (W : ℕ) :
    ambient_dt71 h s W →ₗ[L] (MonomialIndex_dt71 h s W → L) where
  toFun P k := coeffAt P (exponents_dt71 k).1 (exponents_dt71 k).2.1 (exponents_dt71 k).2.2.1 (exponents_dt71 k).2.2.2
  map_add' P Q := by
    funext k
    simp [coeffAt]
  map_smul' b P := by
    funext k
    simp [coeffAt, Polynomial.coeff_smul]
private theorem coordinates_monomial_dt71 {h : ℕ} {s : Shape} {W : ℕ} (k d : MonomialIndex_dt71 h s W) :
    coordinates_dt71 h s W (ambientMonomial_dt71 k) d = if k = d then 1 else 0 := by
  classical
  change coeffAt (monomialAt (exponents_dt71 k)) (exponents_dt71 d).1 (exponents_dt71 d).2.1
    (exponents_dt71 d).2.2.1 (exponents_dt71 d).2.2.2 = _
  simp only [coeffAt_monomialAt, (exponents_injective_dt71 h s W).eq_iff]
private def coordinateEquiv_dt71 (h : ℕ) (s : Shape) (W : ℕ) :
    ambient_dt71 h s W ≃ₗ[L] (MonomialIndex_dt71 h s W → L) := by
  classical
  refine LinearEquiv.ofBijective (coordinates_dt71 h s W) ⟨?_, ?_⟩
  · intro P Q hPQ
    apply Subtype.ext
    apply Polynomial.ext
    intro j
    apply Polynomial.ext
    intro i
    apply Polynomial.ext
    intro a
    apply MvPolynomial.ext
    intro e
    change coeffAt P j i a e = coeffAt Q j i a e
    by_cases he : trueEligible_dt71 h s W j i a e
    · obtain ⟨k, hk⟩ := exists_monomialIndex_dt71 he
      have hcoeff := congrFun hPQ k
      change coeffAt P (exponents_dt71 k).1 (exponents_dt71 k).2.1 (exponents_dt71 k).2.2.1
          (exponents_dt71 k).2.2.2 =
        coeffAt Q (exponents_dt71 k).1 (exponents_dt71 k).2.1 (exponents_dt71 k).2.2.1
          (exponents_dt71 k).2.2.2 at hcoeff
      simpa only [hk] using hcoeff
    · exact (P.property j i a e he).trans (Q.property j i a e he).symm
  · intro f
    refine ⟨∑ k, f k • ambientMonomial_dt71 k, ?_⟩
    funext d
    rw [map_sum]
    simp [Finset.sum_apply, coordinates_monomial_dt71, mul_ite]
theorem finrank_ambient_dt71 (h : ℕ) (s : Shape) (W : ℕ) :
    Module.finrank L (ambient_dt71 h s W) = triangle s.U * shapeSum s (trueWidth_dt71 h s W) := by
  rw [(coordinateEquiv_dt71 h s W).finrank_eq, Module.finrank_pi]
  unfold MonomialIndex_dt71
  rw [Fintype.card_sigma]
  calc
    _ = ∑ q : Fin (s.B + 1), ∑ j : Fin (min q.val s.J + 1),
        triangle s.U * trueWidth_dt71 h s W q j := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.card_prod, Fintype.card_fin, card_seedIndex_dt71, Nat.mul_comm]
    _ = _ := by
      unfold shapeSum
      simp only [Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun q => ∑ j : Fin (min q s.J + 1),
        triangle s.U * trueWidth_dt71 h s W q j)]
      apply Finset.sum_congr rfl
      intro q _
      exact Fin.sum_univ_eq_sum_range (fun j => triangle s.U * trueWidth_dt71 h s W q j)
        (min q s.J + 1)
theorem trueWidth_eq_add_dt71 {h : ℕ} {s : Shape} {W q j : ℕ} (hh : h ≤ 131083)
    (hw : rawWidthCond_dt71 h s W) (hq : q ≤ s.B) (hj : j ≤ min q s.J) :
    trueWidth_dt71 h s W q j = W + 1 + j - q * (125861) + 2 * h * (s.B + s.J - q) := by
  have hdegree : 125861+2*h = (125861) + 2 * h := by omega
  have hcredit : q * (2 * h) + (s.B + s.J - q) * (2 * h) = (s.B + s.J) * (2 * h) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hraw := hw q hq j hj
  rw [trueWidth_dt71, hdegree, Nat.mul_add, Nat.mul_comm (2 * h) (s.B + s.J - q)]
  omega
end K1_14_1_5
end
end
section
noncomputable section
set_option autoImplicit true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1200000
namespace K1_14_1_6
open K1 K1_14 K1_14_1 Polynomial
open scoped BigOperators Polynomial
private abbrev SeedIdx_dt71 (U : ℕ) := Σ a : Fin (U+1), Fin (U+1-a.val)
private def seedExp_dt71 {U : ℕ} (i : SeedIdx_dt71 U) : Fin 2 →₀ ℕ :=
  (finTwoArrowEquiv' ℕ).symm (i.1.val, i.2.val)
private theorem exists_seedIdx_dt71 {U : ℕ} {e : Fin 2 →₀ ℕ} (he : seedWeight e ≤ U) :
    ∃ i : SeedIdx_dt71 U, seedExp_dt71 i = e := by
  let pair := finTwoArrowEquiv' ℕ e
  have hw : pair.1 + pair.2 ≤ U := by
    simpa only [pair, seedWeight, Equiv.symm_apply_apply, ← finTwoArrowEquiv'_sum_eq (d := pair)]
      using he
  refine ⟨⟨⟨pair.1, by omega⟩, ⟨pair.2, ?_⟩⟩, ?_⟩
  · change pair.2 < U+1-pair.1
    omega
  · exact (finTwoArrowEquiv' ℕ).symm_apply_apply e
private abbrev preimage_dt71 (s : Shape) : Submodule L Source := (localSpan s).comap (cut s)
private theorem gen_mem_dt71 (s : Shape) (q k a : ℕ) (e : Fin 2 →₀ ℕ)
    (hq : q ≤ s.B) (hk : k ≤ min q s.J) (he : seedWeight e ≤ s.U) :
    localGen q (min q s.J) k a e ∈ preimage_dt71 s := by
  change cut s _ ∈ localSpan s
  have hd : min q s.J ≤ q := min_le_left _ _
  by_cases ha : a < s.m + min q s.J - (q+2*k)
  · obtain ⟨i, rfl⟩ := exists_seedIdx_dt71 he
    exact Submodule.subset_span
      ⟨(⟨⟨q, Nat.lt_succ_of_le hq⟩, ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨a, ha⟩⟩⟩, i), rfl⟩
  · rw [LinearMap.mem_ker.mp (high_gen s q (min q s.J) k a e (by omega))]
    exact (localSpan s).zero_mem
private theorem shifted_mono_mem_dt71 (s : Shape) (a b j : ℕ) (e : Fin 2 →₀ ℕ)
    (hq : b+j ≤ s.B) (hj : j ≤ s.J) (he : seedWeight e ≤ s.U) :
    seedC (MvPolynomial.monomial e 1) * sx^a * shiftedY^b * sv^j ∈ preimage_dt71 s := by
  let q := b+j
  let d := min q s.J
  have hd : d ≤ q := min_le_left _ _
  have hjd : j ≤ d := le_min (Nat.le_add_left _ _) hj
  let p := seedC (MvPolynomial.monomial e 1) * sx^a * sv^j * shiftedY^(q-d)
  have hpow : shiftedY^b = shiftedY^(q-d) * shiftedY^(d-j) := by
    rw [← pow_add, show q-d+(d-j) = b by dsimp only [q] at *; omega]
  have hexpand : p * (sy + sx*sv)^(d-j) ∈ preimage_dt71 s := by
    apply mul_add_pow_mem
    intro k hk
    have hV : d-k = j+(d-j-k) := by omega
    have hgen := gen_mem_dt71 s q k (a+(d-j-k)) e hq (by omega) he
    change localGen q d k (a+(d-j-k)) e ∈ _ at hgen
    rw [localGen, hV] at hgen
    dsimp only [p]
    rw [collect_adapted]
    exact hgen
  dsimp only [p] at hexpand
  change (seedC (MvPolynomial.monomial e 1) * sx^a * sv^j * shiftedY^(q-d)) *
    shiftedY^(d-j) ∈ preimage_dt71 s at hexpand
  rw [move_v (seedC (MvPolynomial.monomial e 1) * sx^a), mul_assoc
    (seedC (MvPolynomial.monomial e 1) * sx^a), ← hpow] at hexpand
  exact hexpand
private theorem translated_mono_mem_dt71 (s : Shape) (x r : L) (a b j : ℕ) (e : Fin 2 →₀ ℕ)
    (hq : b+j ≤ s.B) (hj : j ≤ s.J) (he : seedWeight e ≤ s.U) :
    seedC (MvPolynomial.monomial e 1) * (sx + algebraMap L Source x)^a *
      (shiftedY + algebraMap L Source r)^b * sv^j ∈ preimage_dt71 s := by
  let p := seedC (MvPolynomial.monomial e 1) * sv^j
  have h : (p * (shiftedY + algebraMap L Source r)^b) *
      (sx + algebraMap L Source x)^a ∈ preimage_dt71 s := by
    apply mul_shift_pow_mem
    intro t _
    have h' : (p * sx^t) * (shiftedY + algebraMap L Source r)^b ∈ preimage_dt71 s := by
      apply mul_shift_pow_mem
      intro k hk
      dsimp only [p]
      rw [move_v]
      exact shifted_mono_mem_dt71 s t k j e (by omega) hj he
    rw [mul_right_comm]
    exact h'
  rw [mul_right_comm p] at h
  dsimp only [p] at h
  rw [move_v] at h
  exact h
private theorem atPhysical_mem_dt71 (h : ℕ) (s : Shape) (W : ℕ) (x r : L)
    (P : ambient_dt71 h s W) : cut s (atPhysical x r P.val) ∈ localSpan s := by
  change P.val ∈ (preimage_dt71 s).comap (atPhysical x r).toLinearMap
  apply mem_of_monomials
  intro j b a e hne
  have hel : trueEligible_dt71 h s W j b a e := by
    by_contra hn
    exact hne (P.property j b a e hn)
  obtain ⟨hq, hj, he, _⟩ := hel
  change atPhysical x r _ ∈ preimage_dt71 s
  rw [← product_eq_monomial, seed_scalar, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul]
  apply (preimage_dt71 s).smul_mem
  simp only [map_mul, map_pow, physical_x, physical_y, physical_v, physical_seed]
  exact translated_mono_mem_dt71 s x r a b j e hq hj he
def nodeMap_dt71 (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) (i : I) :
    ambient_dt71 h s W →ₗ[L] localSpan s :=
  LinearMap.codRestrict (localSpan s)
    (((cut s).comp (atPhysical (nodeL i) (word i)).toLinearMap).domRestrict (ambient_dt71 h s W))
    (atPhysical_mem_dt71 h s W (nodeL i) (word i))
end K1_14_1_6
end
end
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
namespace K1_14_1_8
open K1 K1_14 K1_14_1 Polynomial
open scoped Polynomial BigOperators nonZeroDivisors
private def coeffLin_dt71 (j i a : ℕ) (e : Fin 2 →₀ ℕ) : Source →ₗ[L] L where
  toFun P := coeffAt P j i a e
  map_add' P Q := by simp [coeffAt]
  map_smul' r P := by simp [coeffAt]
private theorem source_ext_dt71 {P Q : Source}
    (heq : ∀ j i a e, coeffAt P j i a e = coeffAt Q j i a e) : P = Q :=
  Polynomial.ext fun j => Polynomial.ext fun i => Polynomial.ext fun a =>
    MvPolynomial.ext _ _ fun e => heq j i a e
private theorem seed_exp_le_dt71 (e : Fin 2 →₀ ℕ) (k : Fin 2) : e k ≤ seedWeight e := by
  rw [seedWeight, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ k)
instance completeFinite_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) : Module.Finite L (complete_dt71 Crt word s W) := by
  classical
  let A := W + (s.B+s.J)*(2*h) + s.J
  let T := Fin (s.J+1) × Fin (s.B+1) × Fin (A+1) × (Fin 2 → Fin (s.U+1))
  let f : complete_dt71 Crt word s W →ₗ[L] (T → L) :=
    LinearMap.pi fun t => (coeffLin_dt71 t.1 t.2.1 t.2.2.1
      (Finsupp.equivFunOnFinite.symm fun k => (t.2.2.2 k : ℕ))).comp
      (complete_dt71 Crt word s W).subtype
  apply Module.Finite.of_injective f
  intro P Q hPQ
  apply Subtype.ext
  apply source_ext_dt71
  intro j i a e
  by_cases he : trueEligible_dt71 h s W j i a e
  · obtain ⟨hB, hJ, hU, hA⟩ := he
    let t : T := ⟨⟨j, by omega⟩, ⟨i, by omega⟩, ⟨a, by dsimp [A]; omega⟩,
      fun k => ⟨e k, Nat.lt_succ_of_le ((seed_exp_le_dt71 e k).trans hU)⟩⟩
    have ht := congrFun hPQ t
    change coeffAt (P : Source) j i a (Finsupp.equivFunOnFinite.symm (e : Fin 2 → ℕ)) =
      coeffAt (Q : Source) j i a (Finsupp.equivFunOnFinite.symm (e : Fin 2 → ℕ)) at ht
    simpa only [Finsupp.equivFunOnFinite_symm_coe] using ht
  · exact (P.property.1.1 j i a e he).trans (Q.property.1.1 j i a e he).symm
private instance evaluatedFinite_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) : Module.Finite FX (evaluated_dt71 Crt word s W) := by
  change Module.Finite FX
    (Submodule.span FX ((complete_dt71 Crt word s W).map centerEval.toLinearMap : Set Jet))
  exact Module.Finite.of_fg ((Module.Finite.iff_fg.mp inferInstance).span (A := FX))
def boundaryDegree_dt71 (h : ℕ) (s : Shape) (W : ℕ) (t : Position) : ℕ :=
  W + (s.B+s.J)*(2*h) + t.1 - (t.2.1+t.1)*(125861+2*h)
def boundaryMap_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) : complete_dt71 Crt word s W →ₗ[L] (Position → L) :=
  LinearMap.pi fun t =>
    (coeffLin_dt71 t.1 t.2.1 (boundaryDegree_dt71 h s W t) t.2.2).comp (complete_dt71 Crt word s W).subtype
theorem sourceCoord_degree_dt71 {h} {D : PoleData h} {Crt : CRTLift D} {word : I → L}
    {s W} (P : complete_dt71 Crt word s W) (t : Position) :
    (sourceCoord (P : Source) t).natDegree ≤ boundaryDegree_dt71 h s W t := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro a ha
  change coeffAt (P : Source) t.1 t.2.1 a t.2.2 = 0
  apply P.property.1.1
  intro he
  have hw := he.2.2.2
  unfold boundaryDegree_dt71 at ha
  omega
theorem boundary_rank_le_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) :
    Module.finrank L (boundaryMap_dt71 Crt word s W).range ≤
      Module.finrank FX (evaluated_dt71 Crt word s W) := by
  classical
  let F := boundaryMap_dt71 Crt word s W
  let b := Module.finBasis L F.range
  have hex (k : Fin (Module.finrank L F.range)) :
      ∃ P : complete_dt71 Crt word s W, F P = (b k : Position → L) := (b k).property
  choose P hP using hex
  have hli : LinearIndependent L (fun k t =>
      (sourceCoord (P k : Source) t).coeff (boundaryDegree_dt71 h s W t)) := by
    change LinearIndependent L (F ∘ P)
    have heq : F ∘ P = fun k => ((b k : F.range) : Position → L) := funext hP
    rw [heq]
    exact b.linearIndependent.map' F.range.subtype F.range.ker_subtype
  have heval : LinearIndependent FX (fun k => centerEval (P k : Source)) := by
    apply LinearIndependent.of_comp jetCoords
    have hf : jetCoords ∘ (fun k => centerEval (P k : Source)) =
        fun k t => algebraMap (Polynomial L) FX (sourceCoord (P k : Source) t) :=
      funext fun k => funext fun t => coords_center (P k : Source) t
    rw [hf]
    exact independent_at_fraction (fun k => sourceCoord (P k : Source))
        (boundaryDegree_dt71 h s W) (fun k => sourceCoord_degree_dt71 (P k)) hli
  let u (k : Fin (Module.finrank L F.range)) : evaluated_dt71 Crt word s W :=
    ⟨centerEval (P k : Source), Submodule.subset_span ⟨_, (P k).property, rfl⟩⟩
  have hu : LinearIndependent FX u :=
    LinearIndependent.of_comp (evaluated_dt71 Crt word s W).subtype heval
  simpa [F] using hu.fintype_card_le_finrank
theorem strict_of_ker_dt71 {h} {D : PoleData h} {Crt : CRTLift D} {word : I → L} {s W}
    (P : (boundaryMap_dt71 Crt word s W).ker) {j i a e} (hn : coeffAt (P.1 : Source) j i a e ≠ 0) :
    a+(i+j)*(125861+2*h) < W+(s.B+s.J)*(2*h)+j := by
  have he : trueEligible_dt71 h s W j i a e := by
    by_contra hh
    exact hn (P.1.property.1.1 j i a e hh)
  have hw := he.2.2.2
  by_contra hlt
  have ha : a = boundaryDegree_dt71 h s W (j,i,e) := by
    unfold boundaryDegree_dt71
    dsimp
    omega
  exact hn (by rw [ha]; exact congrFun (LinearMap.mem_ker.mp P.property) (j,i,e))
theorem ker_step_le_dt71 {h} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) : Module.finrank L (boundaryMap_dt71 Crt word s (W+1)).ker ≤
      Module.finrank L (complete_dt71 Crt word s W) := by
  let F := boundaryMap_dt71 Crt word s (W+1)
  have hm (P : F.ker) : (P.1 : Source) ∈ complete_dt71 Crt word s W := by
    refine ⟨⟨?_, P.1.property.1.2⟩, P.1.property.2⟩
    intro j i a e hb
    by_contra hn
    have he : trueEligible_dt71 h s (W+1) j i a e := by
      by_contra hh
      exact hn (P.1.property.1.1 j i a e hh)
    have hl := strict_of_ker_dt71 P hn
    exact hb ⟨he.1, he.2.1, he.2.2.1, by omega⟩
  let f := ((complete_dt71 Crt word s (W+1)).subtype.comp F.ker.subtype).codRestrict
    (complete_dt71 Crt word s W) hm
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro P Q he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : complete_dt71 Crt word s W => (x : Source)) he
end K1_14_1_8
end
end
end

/- DobbyTightList71 -/
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P0_10_1
open K1 (I K node)
open K1_14 (L Shape Jet liftPoly jetAt shapeSum)
open K1_14_1 K1_14_1_5 Polynomial
open K1_14_1_2 (span_vanish_dt71 composed composed_degree_dt71 specialized_poles composed_contact)
open scoped Polynomial BigOperators
open K1_14_1_5 (finrank_ambient_dt71 trueWidth_dt71 trueWidth_eq_add_dt71)
private theorem zero_of_poles_and_hits_dt71 {h A : ℕ} {D : PoleData h}
    (hnode : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    {s : Shape} {W : ℕ} {Q : (Polynomial L)}
    (hdeg : Q.natDegree ≤ W+(s.B+s.J)*(2*h))
    (hpole : poleProduct D ^ (s.B+s.J) ∣ Q)
    (hits : Finset I) (hcard : A ≤ hits.card)
    (hcontact : ∀ k ∈ hits, (Polynomial.X-C (nodeL k)) ^ s.m ∣ Q)
    (hW : W < s.m*A) : Q = 0 := by
  by_contra hne
  obtain ⟨T, hT⟩ := hpole
  have hTne : T ≠ 0 := by intro he; simp [hT, he] at hne
  have hmonic : (poleProduct D).Monic := (D.monic 0).mul (D.monic 1)
  have hDdeg : (poleProduct D).natDegree = 2*h := by
    rw [poleProduct, natDegree_mul (D.monic 0).ne_zero (D.monic 1).ne_zero, D.degree, D.degree]
    omega
  have hTdeg : T.natDegree ≤ W := by
    rw [hT, natDegree_mul (pow_ne_zero _ hmonic.ne_zero) hTne, natDegree_pow, hDdeg] at hdeg
    omega
  have hroot (k : I) : IsCoprime (Polynomial.X-C (nodeL k)) (poleProduct D) := by
    refine (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    rw [dvd_iff_isRoot]
    simpa [IsRoot, poleProduct] using mul_ne_zero (hnode 0 k) (hnode 1 k)
  have hcontacts (k : I) (hk : k ∈ hits) : (Polynomial.X-C (nodeL k)) ^ s.m ∣ T :=
    ((hroot k).pow.dvd_of_dvd_mul_left (hT ▸ hcontact k hk))
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  have hh := K1_11.eq_zero_of_many_contacts hits nodeL hinj s.m T hcontacts
    (hTdeg.trans_lt (hW.trans_le (Nat.mul_le_mul_left _ hcard)))
  exact hTne hh
theorem contact_vanish_dt71 {h A : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hnode : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (z : K) (S : (Polynomial K)) (hres : MarkResidues D z S)
    (hdeg : (liftPoly S).natDegree ≤ 125861+2*h)
    (hits : Finset I) (hcard : A ≤ hits.card)
    (hhits : ∀ k ∈ hits, (liftPoly S).eval (nodeL k) = word k)
    (s : Shape) (W : ℕ) (hW : W < s.m*A) (P : Jet)
    (hP : P ∈ evaluated_dt71 Crt word s W) : jetAt P z S = 0 := by
  apply span_vanish_dt71 z S _ hP
  intro Q hQ
  obtain ⟨⟨ha, hc⟩, hp⟩ := hQ
  exact zero_of_poles_and_hits_dt71 hnode (composed_degree_dt71 ha _ _ hdeg)
    (specialized_poles Crt hres hp) hits hcard
    (fun k hk => composed_contact hc _ _ k (hhits k hk)) hW
theorem ambient_bound_dt71 {h : ℕ} (hhi : h ≤ 131083) (s : Shape) (W : ℕ)
    (hw : rawWidthCond_dt71 h s W) :
    rawVolumeAt_dt71 h s W + poleCredit h s ≤ Module.finrank L (ambient_dt71 h s W) := by
  rw [finrank_ambient_dt71]
  have hsum : shapeSum s (trueWidth_dt71 h s W) =
      shapeSum s (fun q j => W + 1 + j - q * (125861)) +
        2 * h * shapeSum s (fun q _ => s.B + s.J - q) := by
    unfold shapeSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro j hj
    exact trueWidth_eq_add_dt71 hhi hw (by simpa using hq) (by simpa using hj)
  simp only [hsum, rawVolumeAt_dt71, poleCredit, Nat.mul_add, Nat.mul_assoc, Nat.le_refl]
end P0_10_1
end
end
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P0_10_1
open K1 (I)
open K1_14 (L Shape Jet)
open K1_14_1 Polynomial
open K1_14_1_4 (Bounded forward_apply rawBlock_degree quotient_positions_dt71 rawOrdinate rawVelocity
  substitute_C substitute_X)
open scoped Polynomial BigOperators
open K1_14_1_4 (bounded_mono bounded_add bounded_sum bounded_mul bounded_jetConstant bounded_y bounded_v bounded_pow crt_degree ambient_degree_dt71)
open K1_14_1_4 (rawPosition specialized_center specialized_leading specialized doubleMap)
private theorem forward_bounded_dt71 {h} (hpos : 0 < h) (hh : h ≤ 131082) {D : PoleData h} (Crt : CRTLift D)
    {s W P} (hp : P ∈ ambient_dt71 h s W) :
    Bounded (125861) (125861-1) (W+(s.B+s.J)*(2*h)) (forward Crt P) := by
  let u := 125861
  let v := u-1
  have huv : v+1 = u := by rfl
  have hd : 125861+2*h = 2*h+u := by dsimp [u]; omega
  have hy : Bounded u v (2*h+u) (rawOrdinate D Crt) :=
    bounded_add (bounded_mul (bounded_jetConstant (rawBlock_degree D).le) (bounded_y u v))
      (bounded_jetConstant ((crt_degree D Crt).trans (by omega)))
  have hv : Bounded u v (2*h+v) (rawVelocity D Crt) := by
    have hh' : (rawBlock D).derivative.natDegree ≤ 2*h-1 :=
      (natDegree_derivative_le _).trans (by rw [rawBlock_degree])
    refine bounded_add (bounded_add
      (bounded_mul (bounded_jetConstant (rawBlock_degree D).le) (bounded_v u v)) ?_) ?_
    · exact bounded_mono (bounded_mul (bounded_jetConstant hh') (bounded_y u v)) (by omega)
    · exact bounded_jetConstant (((natDegree_derivative_le _).trans
        (Nat.sub_le_sub_right (crt_degree D Crt) 1)).trans (by omega))
  change Bounded u v _ (forward Crt P)
  rw [forward_apply, P.as_sum_support_C_mul_X_pow, map_sum]
  apply bounded_sum
  intro j hj
  rw [map_mul, map_pow, (P.coeff j).as_sum_support_C_mul_X_pow]
  simp only [substitute_C, substitute_X]
  simp only [map_sum, map_mul, map_pow, Finset.sum_mul]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply]
  apply bounded_sum
  intro i hi
  have hdeg := ambient_degree_dt71 hp (mem_support_iff.mp hi)
  have hw : ((P.coeff j).coeff i).natDegree + (2*h+u)*i + (2*h+v)*j ≤
      W+(s.B+s.J)*(2*h) := by
    have hjmul : j*(2*h+u) = (2*h+v)*j+j := by
      rw [show 2*h+u = (2*h+v)+1 by omega, Nat.mul_add, Nat.mul_one, Nat.mul_comm j (2*h+v)]
    rw [hd, Nat.add_mul, hjmul, Nat.mul_comm i (2*h+u)] at hdeg
    omega
  apply bounded_mono (bounded_mul (bounded_mul ?_ (bounded_pow hy i)) (bounded_pow hv j)) hw
  exact bounded_jetConstant natDegree_map_le
theorem rawPosition_zero_dt71 {h} (hpos : 0 < h) (hh : h ≤ 131082) {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) {s W P} (hP : P ∈ evaluated_dt71 Crt word s W) (j i : ℕ)
    (hw : W < (125861)*i+(125861-1)*j) : rawPosition Crt j i P = 0 := by
  have hsub : evaluated_dt71 Crt word s W ≤ LinearMap.ker (rawPosition Crt j i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    apply LinearMap.mem_ker.mpr
    rcases hA.2 with ⟨Q, hQ⟩
    have hz := quotient_positions_dt71 s W (forward_bounded_dt71 hpos hh Crt hA.1.1) hQ j i hw
    change ((specialized Crt (centerEval A)).coeff j).coeff i = 0
    rw [specialized_center, hQ]
    simp only [map_mul, doubleMap, coe_mapRingHom, Polynomial.map_C, jetConstant,
      RingHom.comp_apply, coeff_C_mul, coeff_map, hz, map_zero, mul_zero]
  exact LinearMap.mem_ker.mp (hsub hP)
theorem leading_bound_dt71 {h : ℕ} (hl : 0 < h) (hh : h ≤ 131082)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ)
    (P : Jet) (hP : P ∈ evaluated_dt71 Crt word s W) (hn : P ≠ 0) :
    (P.leadingCoeff.natDegree + P.natDegree)*(125861) ≤ W+P.natDegree := by
  let j := P.natDegree
  let i := P.leadingCoeff.natDegree
  change (i+j)*(125861) ≤ W+j
  have huv : 125861 = (125861-1)+1 := by omega
  have he : (i+j)*(125861) = (125861)*i+(125861-1)*j+j := by
    have hj : j*(125861) = (125861-1)*j+j := by
      calc
        j*(125861) = j*((125861-1)+1) := congrArg (j*·) huv
        _ = (125861-1)*j+j := by ring
    rw [Nat.add_mul, hj, Nat.mul_comm i]
    omega
  rw [he]
  by_contra! hw
  have hz := rawPosition_zero_dt71 hl hh Crt word hP j i (by omega)
  obtain ⟨hj, hi, hn'⟩ := specialized_leading Crt hn
  change ((specialized Crt P).coeff j).coeff i = 0 at hz
  have hj' : (specialized Crt P).natDegree = j := hj
  have hi' : (specialized Crt P).leadingCoeff.natDegree = i := hi
  rw [← hj', coeff_natDegree, ← hi', coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn')) hz
end P0_10_1
end
end
section
noncomputable section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P0_10_1
open K1 (I)
open K1_14 (L FX Shape Jet shapeSum triangle seedHasse)
open K1_14_1 K1_14_1_3 Polynomial
open scoped Polynomial BigOperators
open K1_14_1_6 (Low localSpan generators nodeMap_dt71 localSpan_finrank)
open K1_14_1_3 (evaluatedHasse evaluatedHasse_eq centerEval_clear)
theorem physical_bound_dt71 (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) :
    Module.finrank L (ambient_dt71 h s W) ≤
      physicalDebit s + Module.finrank L (contacted_dt71 h word s W) := by
  classical
  by_cases hzero : Module.finrank L (ambient_dt71 h s W) = 0
  · simp [hzero]
  have : Module.Finite L (ambient_dt71 h s W) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hzero)
  have : Module.Finite L (localSpan s) :=
    Module.Finite.span_of_finite L (Set.finite_range (generators s))
  let f : ambient_dt71 h s W →ₗ[L] (I → localSpan s) :=
    LinearMap.pi (K1_14_1_6.nodeMap_dt71 h word s W)
  let g : LinearMap.ker f →ₗ[L] contacted_dt71 h word s W :=
    LinearMap.codRestrict (contacted_dt71 h word s W)
      ((ambient_dt71 h s W).subtype.comp (LinearMap.ker f).subtype) (by
        intro P
        refine ⟨P.val.property, ?_⟩
        intro i a b j e hab
        have hz := LinearMap.mem_ker.mp P.property
        exact congrArg (fun z : I → localSpan s => (z i).val (Low.mk j b a e hab)) hz)
  have hg : Function.Injective g := by
    intro P Q hPQ
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun R : contacted_dt71 h word s W => R.val) hPQ
  have hle : contacted_dt71 h word s W ≤ ambient_dt71 h s W := inf_le_left
  have : Module.Finite L (contacted_dt71 h word s W) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hker := LinearMap.finrank_le_finrank_of_injective hg
  have hnull := f.finrank_range_add_finrank_ker
  have htarget : Module.finrank L (I → localSpan s) ≤ physicalDebit s := by
    rw [Module.finrank_pi_fintype]
    calc
      (∑ _ : I, Module.finrank L (localSpan s)) ≤
          ∑ _ : I, (shapeSum s (fun q k => s.m + min q s.J - (q + 2*k))) * triangle s.U :=
        Finset.sum_le_sum (fun _ _ => localSpan_finrank s)
      _ = physicalDebit s := by
        rw [Finset.sum_const, Finset.card_univ, ProximityPrize.Benchmark.IRSProfile.card_index,
          smul_eq_mul, physicalDebit]
        ac_rfl
  have hrange := (LinearMap.range f).finrank_le.trans htarget
  omega
theorem evaluated_shift_dt71 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s : Shape} {W : ℕ} {P : Jet} (hP : P ∈ evaluated_dt71 Crt word s W) (i : Fin 2) (r : ℕ) :
    seedHasse i r P ∈ evaluated_dt71 Crt word s (W+2*h*r) := by
  let target := evaluated_dt71 Crt word s (W+2*h*r)
  have hsub : evaluated_dt71 Crt word s W ≤ target.comap (evaluatedHasse i r) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨Q, hQ, rfl⟩
      change evaluatedHasse i r (centerEval Q) ∈ target
      have hmem : cleared D i r Q ∈ complete_dt71 Crt word s (W+2*h*r) :=
        ⟨⟨ambient_cleared_dt71 D hQ.1.1 i r, K1_14_1_3_1.proof h D word s Q hQ.1.2 i r⟩,
          K1_14_1_3_2.proof h D Crt s Q hQ.2 i r⟩
      have he : centerEval (cleared D i r Q) ∈ target :=
        Submodule.subset_span ⟨cleared D i r Q, hmem, rfl⟩
      rw [centerEval_clear] at he
      have hn : algebraMap (Polynomial L) FX (D.block i ^ (2*r)) ≠ 0 := by
        rw [← map_zero (algebraMap (Polynomial L) FX)]
        exact (IsFractionRing.injective (Polynomial L) FX).ne (pow_ne_zero (2*r) (D.monic i).ne_zero)
      exact (target.smul_mem_iff hn).mp he)
  rw [← evaluatedHasse_eq]
  exact hsub hP
end P0_10_1
end
end
end
