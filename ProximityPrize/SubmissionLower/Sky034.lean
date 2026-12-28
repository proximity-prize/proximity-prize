import ProximityPrize.SubmissionLower.Sky032
set_option linter.all false
set_option Elab.async false

section AgMerge_Sky033
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
abbrev T7000 : ℕ := 178363
def Cstat (k : ℕ) : ℕ :=
  max (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k))
theorem Cstat_upper {k : ℕ} (hk : k ≤ 136504) : Cstat k ≤ 546500 := by
  unfold Cstat
  apply max_le
  · omega
  have hd : 0 < T7000 - k := by unfold T7000;omega
  have hh := (Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
      546499*(T7000-k) by unfold T7000 n7000;omega)
  omega
structure Data71 where
  overhead : ℕ
  word : I → K
structure Decode (M : Data71) (Γ : Finset K) where
  scalar : K → Polynomial K
  distinct : Set.InjOn scalar (Γ : Set K)
  degree : ∀ z ∈ Γ, (scalar z).natDegree ≤ b7000 + M.overhead
  hits : ∀ z ∈ Γ, T7000 ≤ (univ.filter fun i : I => (scalar z).eval (node i) = M.word i).card
def staticJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), 0]
lemma staticJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem curve_proper_cut_count (M : Data71) {Γ : Finset K}
    (_F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} (_hc : Chamber4 c.1) {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg4 C c := by
  classical
  let cs : Fin 4 → Class4 := ![c, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
    (by simpa [cs] using hD) hprop Γ_C (fun γ => pointKer4 (pt γ)) (fun _ => 1)
    (fun a ha b hb heq => hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
    (fun γ hγ => point_component4_poly4 hP hdim (honC γ hγ) hprop (honD γ hγ))
  have hsum : ∑ γ ∈ Γ_C, ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card : ℚ) := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv
def lowerJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, 0, 0]
lemma lowerJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma eval_lowerJetPoint_eq_static (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (lowerJetPoint M F γ) f = MvPolynomial.eval (staticJetPoint M F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · change lowerJetPoint M F γ 2 ^ m 2 = staticJetPoint M F γ 2 ^ m 2
    rw [hE m hm, pow_zero, pow_zero]
  · change lowerJetPoint M F γ 3 ^ m 3 = staticJetPoint M F γ 3 ^ m 3
    rw [hZ m hm, pow_zero, pow_zero]
theorem static_curve_count_constY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} {c : BaseField}
    (hY : MvPolynomial.X 0 - MvPolynomial.C c ∈ C)
    (pt : K → Fin 4 → BaseField)
    (hpt0 : ∀ γ ∈ Γ, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    Γ_C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have h1 := RingHom.mem_ker.mp (honC a ha hY)
  have h2 := RingHom.mem_ker.mp (honC b hb hY)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h1 h2
  rw [hpt0 a (hsub ha)] at h1
  rw [hpt0 b (hsub hb)] at h2
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
  exact F.distinct (hsub ha) (hsub hb)
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem static_curve_count_gen (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) := by
  classical
  set m := M.overhead
  set k := b7000 + m
  have hkT : k < T7000 := by dsimp only [k, m, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, m, b7000, p7000]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, b7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_count M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (M.word i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPoint, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPoint, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (M.word i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_count M F hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem static_curve_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
    (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _ => rfl) hdeg_pos hsub honC
lemma one_le_curveDeg4_of_nonconstY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hd : 1 ≤ P.1)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {γ : K} (hγ : γ ∈ Γ) (honC : C ≤ pointKer4 (pt γ))
    (hY : MvPolynomial.X 0 - MvPolynomial.C (pt γ 0) ∉ C) :
    1 ≤ curveDeg4 C (P, 0) := by
  have hcap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C (pt γ 0)) (P, 0) :=
    hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
  have hc := curve_proper_cut_count M F hP hdim hCh hcap hY pt hinj (Γ_C := {γ})
    (Finset.singleton_subset_iff.mpr hγ)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact honC)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; simp)
  simpa using hc
end
end Atlas71.Static
end

/- AtlasStaticLower71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
theorem static_lower_irred_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p7000)
    {R : Poly4} (hirr : Irreducible R)
    (hRcap : HasCap4 R ((d, d, 0, d), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * (d : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hRE : ∀ m ∈ R.support, m 2 = 0 := fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1
  by_cases hsep0 : MvPolynomial.pderiv 1 R = 0
  ·
    have hZ0 : ∀ m ∈ R.support, m 1 = 0 := by
      intro m hm
      by_contra hne
      have hpos : 0 < m 1 := Nat.pos_of_ne_zero hne
      have hlt : m 1 < p7000 := by
        have hm_cap := hRcap m hm
        simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
        omega
      let m' := m - Finsupp.single 1 1
      have hm_eq : m' + Finsupp.single 1 1 = m := by
        ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      have hc := congrArg (fun p : Poly4 => p.coeff m') hsep0
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
      have hm'1 : (m' 1 + 1 : ℕ) = m 1 := by
        have := congrFun (congrArg DFunLike.coe hm_eq) 1
        simp at this; omega
      change R.coeff m * ((m' 1 + 1 : ℕ) : BaseField) = 0 at hc
      rw [hm'1] at hc
      rcases mul_eq_zero.mp hc with h0 | h0
      · exact MvPolynomial.mem_support_iff.mp hm h0
      · exact natCast_ne_zero_baseField hpos hlt h0
    let r : Polynomial BaseField := ∑ m ∈ R.support, Polynomial.monomial (m 0) (R.coeff m)
    have hR_eq : R = Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r := by
      rw [R.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, hZ0 m hm, hRE m hm, hRZ m hm, pow_zero, pow_zero, pow_zero,
        mul_one, mul_one, mul_one]
    have hr_irr : Irreducible r := by
      have hne : r ≠ 0 := fun h0 => hirr.ne_zero (by rw [hR_eq, h0, map_zero])
      let ret : Poly4 →+* Polynomial BaseField :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
      have hret : ∀ p : Polynomial BaseField, ret (Polynomial.aeval (MvPolynomial.X 0) p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c => simp [ret, Polynomial.C_mul_X_pow_eq_monomial]
      refine ⟨fun hu => hirr.not_isUnit (by rw [hR_eq]; exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
        fun a b hab => ?_⟩
      have hmul : R = Polynomial.aeval (MvPolynomial.X 0) a * Polynomial.aeval (MvPolynomial.X 0) b := by
        rw [hR_eq, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)) := ha.map ret
        rwa [hret] at hu'
      · right
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)) := hb.map ret
        rwa [hret] at hu'
    have hcard1 : Γ_R.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have hev : ∀ γ ∈ Γ_R, r.eval (staticJetPoint M F γ 0) = 0 := by
        intro γ hγ
        have h0 := honR γ hγ
        rw [hR_eq] at h0
        have hcomp : ∀ p : Polynomial BaseField,
            MvPolynomial.eval (staticJetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
              p.eval (staticJetPoint M F γ 0) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n c => simp [Polynomial.eval_monomial]
        rwa [hcomp] at h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hev a ha)
      have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (staticJetPoint M F a 0)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h0
        exact one_ne_zero h0
      have hq_u : IsUnit q := (hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
      have hq_ne : q ≠ 0 := hq_u.ne_zero
      have hq_C : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
      have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
      have hb0 := hev b hb
      rw [hq, hq_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C] at hb0
      have hab_eq : staticJetPoint M F a 0 = staticJetPoint M F b 0 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
      exact staticJetPoint_injOn M F (hsub ha) (hsub hb) (by
        have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
          IsFractionRing.injective (Polynomial L) BaseField hab_eq
        have hs : F.scalar a = F.scalar b :=
          Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
        funext i; simp [staticJetPoint, hs])
    have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    have hnat : Γ_R.card ≤ Cstat k * d ^ 2 := hcard1.trans (Nat.mul_le_mul hC1 hd2)
    exact_mod_cast hnat
  ·
    let π : Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
    let ι2 : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hπι : ∀ p : MvPolynomial (Fin 2) BaseField, π (ι2 p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [π, ι2]
    have hιπ_free : ∀ f : Poly4, IsZFree f → (∀ m ∈ f.support, m 2 = 0) → ι2 (π f) = f := by
      intro f hfZ hfE
      rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
        hfE m hm, hfZ m hm, pow_zero, pow_zero, mul_one, mul_one]
      simp [π, ι2]
    have hR_irr2 : Irreducible (π R) := by
      refine ⟨fun hu => hirr.not_isUnit (by rw [← hιπ_free R hRZ hRE]; exact hu.map ι2.toRingHom), fun a b hab => ?_⟩
      have hmul : R = ι2 a * ι2 b := by rw [← hιπ_free R hRZ hRE, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left; simpa [hπι] using ha.map π.toRingHom
      · right; simpa [hπι] using hb.map π.toRingHom
    let C : Ideal Poly4 := Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R}
    have hker_sub : ∀ p : Poly4, p - ι2 (π p) ∈ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (ι2 (π p) + ι2 (π q)) = (p - ι2 (π p)) + (q - ι2 (π q)) by ring]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        have hid : p * MvPolynomial.X i - ι2 (π p) * ι2 (π (MvPolynomial.X i)) =
            (p - ι2 (π p)) * MvPolynomial.X i + ι2 (π p) * (MvPolynomial.X i - ι2 (π (MvPolynomial.X i))) := by
          ring
        rw [hid]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        fin_cases i
        · simp [π, ι2]
        · simp [π, ι2]
        · change MvPolynomial.X 2 - ι2 (π (MvPolynomial.X 2)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inr rfl)
        · change MvPolynomial.X 3 - ι2 (π (MvPolynomial.X 3)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inl rfl)
    have hC_eq : C = (Ideal.span {π R}).comap π.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro f (rfl | rfl | rfl)
        · simp [π]
        · simp [π]
        · exact Ideal.subset_span rfl
      · intro f hf
        rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        have hq' : π f = π R * q := hq
        have hspan_le : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ C :=
          Ideal.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
        have hιπ_mem : ι2 (π f) ∈ C := by
          rw [hq', map_mul, hιπ_free R hRZ hRE]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        have := Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
        rwa [sub_add_cancel] at this
    have hC_prime : C.IsPrime := by
      rw [hC_eq]
      have : (Ideal.span {π R}).IsPrime :=
        (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
      exact Ideal.IsPrime.comap π.toRingHom
    have hsep_nC : sepH 1 R ∉ C := by
      intro hmem
      rw [hC_eq, Ideal.mem_comap, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq' : π (sepH 1 R) = π R * q := hq
      have hd1 : (π (sepH 1 R)).degreeOf 1 < (π R).degreeOf 1 := by
        have hEq : π (sepH 1 R) = MvPolynomial.pderiv 1 (π R) := by
          rw [show sepH 1 R = MvPolynomial.pderiv 1 R by simp [sepH]]
          rw [R.as_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmon : MvPolynomial.monomial m (R.coeff m) =
              MvPolynomial.C (R.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, hRE m hm, hRZ m hm, pow_zero, pow_zero, mul_one, mul_one, mul_assoc]
          rw [hmon]
          simp [π, Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [hEq]
        have hpos1 : 0 < (π R).degreeOf 1 := by
          by_contra h0; push Not at h0
          have hz : MvPolynomial.pderiv 1 (π R) = 0 := by
            ext e; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
            have : e + Finsupp.single 1 1 ∉ (π R).support := by
              intro hmem'
              have := MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
              simp at this; omega
            rw [MvPolynomial.notMem_support_iff.mp this]; simp
          rw [← hEq] at hz
          have hsepZ := isZFree_sepH 1 hRZ
          have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
            simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
          have := hιπ_free (sepH 1 R) hsepZ hsepE
          rw [hz, map_zero] at this
          exact hsep0 (by simpa [sepH] using this.symm)
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos1]
        intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
        have hne_c : (π R).coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact he (by simp [h0])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      have hne_s : π (sepH 1 R) ≠ 0 := by
        intro h0
        have hsepZ := isZFree_sepH 1 hRZ
        have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
        have := hιπ_free (sepH 1 R) hsepZ hsepE
        rw [h0, map_zero] at this
        exact hsep0 (by simpa [sepH] using this.symm)
      have hq_ne : q ≠ 0 := fun h0 => hne_s (by rw [hq', h0, mul_zero])
      have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := 1) hR_irr2.ne_zero hq_ne
      rw [← hq'] at hdeg_mul
      omega
    let cs : Fin 4 → Class4 := ![((d, d, 0, d), 0), UClass4, J0Class4, ((d, d, 0, d), 0)]
    have hChD : Chamber4 (d, d, 0, d) := by unfold Chamber4; dsimp only; omega
    have hcov : CoversCoords4 cs :=
      ⟨⟨2, by simp [cs, J0Class4]⟩, ⟨2, by simp [cs, J0Class4]⟩,
       ⟨2, by simp [cs, J0Class4]⟩, ⟨1, by simp [cs, UClass4]⟩⟩
    have hP0_prime : (Ideal.span ({MvPolynomial.X 3} : Set Poly4)).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
    have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp [MvPolynomial.X_ne_zero]))
    have hdim3 : DimLE4 (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) 3 := by
      simpa using dimLE4_after_section hX3_reg dimLE4_bot
    have hX2_nP0 : MvPolynomial.X 2 ∉ Ideal.span ({MvPolynomial.X 3} : Set Poly4) := by
      rw [Ideal.mem_span_singleton]
      intro ⟨q, hq⟩
      have := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hq
      simp at this
    have hP1_prime : (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)).IsPrime := by
      let π32 : Poly4 →+* MvPolynomial (Fin 2) BaseField := π.toRingHom
      have heq : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) = RingHom.ker π32 := by
        apply le_antisymm
        · rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π32, π]
        · intro f hf
          have h0 : π f = 0 := RingHom.mem_ker.mp hf
          have hsub := hker_sub f
          rw [h0, map_zero, sub_zero] at hsub
          exact hsub
      rw [heq]; exact RingHom.ker_isPrime π32
    have hX2_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) (MvPolynomial.X 2)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
    have hP1_eq : Ideal.span ({MvPolynomial.X 3} : Set Poly4) ⊔ Ideal.span {MvPolynomial.X 2} =
        Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      rw [← Ideal.span_union]; congr 1
    have hdim2 : DimLE4 (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) 2 := by
      rw [← hP1_eq]; exact dimLE4_after_section hX2_reg hdim3
    have hR_nP1 : R ∉ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro hmem
      have hker : π R = 0 := by
        have hle : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ RingHom.ker π.toRingHom := by
          rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π]
        exact RingHom.mem_ker.mp (hle hmem)
      exact hR_irr2.ne_zero hker
    have hR_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) R) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
    have hC_sup : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ⊔ Ideal.span {R} = C := by
      dsimp only [C]; rw [← Ideal.span_union]; congr 1; ext x; simp [or_assoc, or_comm]
    have hdim1 : DimLE4 C 1 := by
      rw [← hC_sup]; exact dimLE4_after_section hR_reg hdim2
    have hdegC_le : curveDeg4 C ((d, d, 0, d), 0) ≤ (d : ℚ) ^ 2 := by
      have hstep0 := properCut4_poly4 cs ⊥ ({0, 2, 3} : Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
        (MvPolynomial.X 3) (by simpa [cs] using hasCap4_X_3) hX3_reg
      have hstep1 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3}) ({0, 3} : Finset (Fin 4)) 2 (by decide)
        (by simpa using hdim3) (MvPolynomial.X 2) (by simpa [cs, J0Class4] using hasCap4_X_2) hX2_reg
      have hstep2 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) ({0} : Finset (Fin 4)) 3 (by decide)
        (by simpa using hdim2) R (by simpa [cs] using hRcap) hR_reg
      rw [bot_sup_eq] at hstep0
      rw [hP1_eq] at hstep1
      rw [hC_sup] at hstep2
      have hbot := mixedDeg4_bot_eq_I4 cs (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
      have hfin : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      have hins1 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
      have hins2 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) := by decide
      rw [hfin] at hstep0; rw [hins1] at hstep1; rw [hins2] at hstep2
      have hcur := mixedDeg4_curve_eq_curveDeg4 hdim1 (cs := cs)
        (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
        (by
          have h1 : cs 1 = UClass4 := rfl
          have h2 : cs 2 = J0Class4 := rfl
          have h3 : cs 3 = ((d, d, 0, d), 0) := rfl
          rw [h1, h2, h3]
          simp only [leClass4, leCap4, addClass4, addCap4, UClass4, J0Class4, unitClass4, unitCap4]
          omega)
      have hI4 : I4 (cs 0) (cs 1) (cs 2) (cs 3) = (d : ℤ) ^ 2 := by
        simp only [cs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, I4, UClass4, J0Class4,
          M4, M4Z, cap4Z]
        ring
      calc curveDeg4 C ((d, d, 0, d), 0)
          = mixedDeg4 cs C {0} := hcur.symm
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) {0, 3} := hstep2
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0, 2, 3} := hstep1
        _ ≤ mixedDeg4 cs ⊥ Finset.univ := hstep0
        _ = (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := hbot
        _ = (d : ℚ) ^ 2 := by rw [hI4]; push_cast; rfl
    have honC : ∀ γ ∈ Γ_R, C ≤ pointKer4 (lowerJetPoint M F γ) := by
      intro γ hγ
      rw [show C = Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R} from rfl, Ideal.span_le]
      rintro f (rfl | rfl | rfl)
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · rw [SetLike.mem_coe, pointKer4, RingHom.mem_ker, eval_lowerJetPoint_eq_static M F γ hRZ hRE]
        exact honR γ hγ
    by_cases hconstY : ∃ c : BaseField, MvPolynomial.X 0 - MvPolynomial.C c ∈ C
    · obtain ⟨c, hc⟩ := hconstY
      have hc1 := static_curve_count_constY M F hc (lowerJetPoint M F) (fun _ _ => rfl) hsub honC
      have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
    · push Not at hconstY
      rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0, hγ0⟩
      · simp; positivity
      · have hdeg1 := one_le_curveDeg4_of_nonconstY M F hC_prime hdim1 hChD hd1
          (lowerJetPoint M F) (lowerJetPoint_injOn M F) (hsub hγ0) (honC γ0 hγ0)
          (hconstY (lowerJetPoint M F γ0 0))
        have hcnt := static_curve_count_gen M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
          ⟨fun _ => hd1, fun h => by omega⟩ hRcap (fun _ => hRE)
          (Ideal.subset_span (by simp)) hsep_nC
          (lowerJetPoint M F) (lowerJetPoint_injOn M F)
          (fun γ _ f hfZ hfE => eval_lowerJetPoint_eq_static M F γ hfZ (hfE rfl))
          hdeg1 hsub honC
        exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem static_lower_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ 546500 * (d0 : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hC_le_cp : (Cstat k : ℚ) ≤ 546500 := by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
  suffices hgen : ∀ (D : ℕ) (P : Poly4) (Γ_P : Finset K),
      P ≠ 0 → P.totalDegree ≤ D → D < p7000 →
      IsZFree P → (∀ m ∈ P.support, m 2 = 0) →
      Γ_P ⊆ Γ → (∀ γ ∈ Γ_P, MvPolynomial.eval (staticJetPoint M F γ) P = 0) →
      (Γ_P.card : ℚ) ≤ (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 by
    have htd_le : R.totalDegree ≤ d0 := by
      refine Finset.sup_le fun m hm => ?_
      have hm_cap := hRcap m hm
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hres := hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
      (fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
    have htdQ : (R.totalDegree : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast htd_le
    calc (Γ_R.card : ℚ) ≤ (Cstat k : ℚ) * (R.totalDegree : ℚ) ^ 2 := hres
      _ ≤ (546500 : ℚ) * (d0 : ℚ) ^ 2 :=
          mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
    by_cases htd0 : P.totalDegree = 0
    ·
      have hP_C : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hPne (by rw [hP_C, h0, map_zero])
      have hempty : Γ_P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have h0 := honP γ hγ
        rw [hP_C, MvPolynomial.eval_C] at h0
        exact hc0 h0
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible P
      · have hPcap : HasCap4 P ((P.totalDegree, P.totalDegree, 0, P.totalDegree), 0) := by
          intro m hm
          have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
          simp only [Support4Cap, Set.mem_ofPred_eq]
          have h2 := hPE m hm; have h3 := hPZ m hm
          omega
        exact static_lower_irred_count M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
          hirr hPcap hPsub honP
      ·
        have hnu : ¬ IsUnit P := by
          intro hu
          obtain ⟨u, hu⟩ := hu
          have h1 : (P * (u⁻¹ : Poly4ˣ)).totalDegree = 0 := by
            rw [← hu, Units.mul_inv]; simp
          rw [MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
          omega
        have hfac : ∃ A B : Poly4, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          exact hirr hnu
        obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hfac
        have hAne : A ≠ 0 := fun h0 => hPne (by rw [hAB, h0, zero_mul])
        have hBne : B ≠ 0 := fun h0 => hPne (by rw [hAB, h0, mul_zero])
        have hAtd_pos : 0 < A.totalDegree := by
          by_contra h0; push Not at h0
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr (fun h => hAne (by rw [hAC, h, map_zero]))).map MvPolynomial.C)
        have hBtd_pos : 0 < B.totalDegree := by
          by_contra h0; push Not at h0
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr (fun h => hBne (by rw [hBC, h, map_zero]))).map MvPolynomial.C)
        have htd_add : P.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hAB]; exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
        have hdeg_add_var : ∀ i : Fin 4, (A * B).degreeOf i = A.degreeOf i + B.degreeOf i :=
          fun i => MvPolynomial.degreeOf_mul_eq hAne hBne
        have hP3 : P.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPZ n hn))
        have hP2 : P.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPE n hn))
        have hAZ : IsZFree A := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hBZ : IsZFree B := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hAE : ∀ m ∈ A.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        have hBE : ∀ m ∈ B.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        let Γ_A := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) A = 0
        let Γ_B := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) B = 0
        have hcov : Γ_P ⊆ Γ_A ∪ Γ_B := by
          intro γ hγ
          have h0 := honP γ hγ
          rw [hAB, map_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
        have hcard_le : Γ_P.card ≤ Γ_A.card + Γ_B.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hA_cnt := ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have hB_cnt := ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        calc (Γ_P.card : ℚ) ≤ (Γ_A.card : ℚ) + (Γ_B.card : ℚ) := by exact_mod_cast hcard_le
          _ ≤ (Cstat k : ℚ) * (A.totalDegree : ℚ) ^ 2 + (Cstat k : ℚ) * (B.totalDegree : ℚ) ^ 2 :=
              add_le_add hA_cnt hB_cnt
          _ ≤ (Cstat k : ℚ) * ((A.totalDegree : ℚ) + (B.totalDegree : ℚ)) ^ 2 := by
              have hnnC : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
              have hnnAB : (0 : ℚ) ≤ 2 * (A.totalDegree : ℚ) * (B.totalDegree : ℚ) := by positivity
              nlinarith
          _ = (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 := by rw [htd_add]; push_cast; rfl
end
end Atlas71.Static
end

/- AtlasActive71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : Motion}
variable {w N t : ι → ℚ} {x y v R : ℚ}
def liftZero (B : Finset ι) (f : B → ℚ) (i : ι) : ℚ :=
  if h : i ∈ B then f ⟨i,h⟩ else 0
theorem liftZero_eq (f : J → ℚ) (i : J) : liftZero J f i = f i := by
  rw [liftZero,dif_pos i.property]
theorem sum_lift (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (f : ι → ℚ) : (∑ i ∈ I, w i*f i) = ∑ i ∈ J.attach, w i*f i := by
  rw [Finset.sum_attach J (fun i => w i*f i)]
  exact (sum_subset h (by intro i hi hn;rw [hw i hi hn,zero_mul])).symm
theorem Factor.inclusion {a : J → ℚ}
    (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.Factor J.attach (fun i => w i) (fun i => N i) a y) :
    P.Factor I w N (liftZero J a) y := by
  rcases ha with ⟨hy,hm⟩|⟨f,hf⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
  · left
    refine ⟨hy,?_⟩
    intro i hi
    unfold liftZero
    split
    next hj => exact hm ⟨i,hj⟩ (mem_attach ..)
    exact le_rfl
  · right;left
    refine ⟨liftZero J f,hf.degree,?_,?_,?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
      simp [liftZero,hj]
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
      left
      simp only [liftZero,dif_neg hj]
      exact div_nonneg (P.degree.le.trans hf.degree) P.degree.le
    rw [sum_lift h hw]
    simp only [liftZero_eq];exact hf.bezout
  right;right
  refine ⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j.property
  · rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
    exact h₁
  rw [sum_lift h hw,sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp only [liftZero_eq];exact h₃
theorem Layer.inclusion (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.Layer κ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.Layer κ I w t N R v := by
  obtain ⟨r₁,r₂,hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨r₁,r₂,hp,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,Factor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
end Iris71.Motion
end
end

/- AtlasLens71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
def topRate : ℚ := 88024/21672
def intrinsic (F : R) := staticFee slots F / Dual.V
theorem intrinsic_nn (F : R) : 0 ≤ intrinsic F :=
  div_nonneg (area_pos ..) Dual.V_pos.le
theorem intrinsic_dvd (hd : F ∣ H) (hn : H ≠ 0) : intrinsic F ≤ intrinsic H := by
  apply div_le_div_of_nonneg_right _ Dual.V_pos.le
  unfold staticFee
  rw [area_formula,area_formula]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (jetF_add slots) hd hn)) (by norm_num))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (idxF_add slots) hd hn)) (by norm_num))
theorem high_factor (F : R) : topRate * degreeOf 2 F ≤ intrinsic F := by
  have h₁ : degreeOf 2 F ≤ wt (jetF slots) F := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro d hd
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=jetF slots) hd)
  have h₂ : 2*degreeOf 2 F ≤ wt (idxF slots) F := by
    rw [MvPolynomial.degreeOf_eq_sup]
    obtain h | h := F.support.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨d,hd,he⟩ := F.support.exists_mem_eq_sup h (fun d => d 2)
    rw [he]
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=idxF slots) hd)
  rw [intrinsic,staticFee,area_formula,topRate,Dual.V]
  have h₃ : (degreeOf 2 F:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast h₁
  have h₄ : 2*(degreeOf 2 F:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast h₂
  linarith only [h₃,h₄]
structure Lens (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] where
  e : (τ ⊕ ν) ≃ Fin 5
  u : (Fin 3 ⊕ ι) ≃ τ
  lim : ι → ℕ
  n : ℕ
  card : Fintype.card τ = n+2
  add : n+Fintype.card ν = 3
  coeff : ℚ
  positive : 0 < coeff
  magnitude : R → ℚ
  price : ∀ {F : R}, F ≠ 0 → faceRate u e lim F = magnitude F
  rel : ∀ F : R, coeff * intrinsic F ≤ magnitude F
  dvd : ∀ {F H : R}, F ∣ H → H ≠ 0 → magnitude F ≤ magnitude H
  primary : ∀ {P axis}, Parent P axis → independent e P
  bill : ℚ → Bool → Ideal R → ℚ
  nn : ∀ {P axis E}, 0 < E → Parent P axis → 0 ≤ bill E axis P
  degree : ∀ {P axis E G C}, ScaleEq G C E → Parent P axis →
    bill E axis P / (E*Dual.V) * (spaceMass (n+2) lim:ℚ) / (unitC C)^2 *
      normal2 axis G C = deg (P.map (generic e Ω)) (paddedBox u (Param Ω ν) lim)
def baseLens : Lens (Fin 3) (Fin 0) (Fin 2) where
  e := slots
  u := threeSlots
  lim := rest orderBoth limits
  n := 1
  card := Fintype.card_fin _
  add := by simp
  coeff := 1
  positive := zero_lt_one
  magnitude := intrinsic
  price := alignBoth.first_rate _
  rel := by intro F;rw [one_mul]
  dvd := intrinsic_dvd
  primary := fun hp => independent_slots hp.seeds
  bill := fun E axis P => multiplier axis E*degreeG P
  nn := fun he hp => mul_nonneg (mult_pos he _).le (degreeG_nn hp)
  degree := degree_jet
def Pane.rate (p : Pane) (F : R) := 3/4 * intrinsic F +
  (wt (seedF slots (p.o (.inl 0))) F:ℚ)*88024 / (4*((rest p.o limits 0:ℚ)+1))
def Pane.lens (p : Pane) : Lens (Fin 4) (Fin 1) (Fin 1) where
  e := p.e
  u := fourSlots
  lim := rest p.o limits
  n := 2
  card := Fintype.card_fin _
  add := by simp
  coeff := 3/4
  positive := by norm_num
  magnitude := p.rate
  price := p.h.other_rate _
  rel := by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
  dvd := by
    intro F H hd hn
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (intrinsic_dvd hd hn) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wt_divisor (seedF_add slots _) hd hn)) (by norm_num)
  primary := fun hp => p.ind hp.prime hp.seeds
  bill := p.actual
  nn := p.actual_nn
  degree := p.weight_parent
end Iris71.Geo
end
end
end AgMerge_Sky033

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasLensControl71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
abbrev π := generic l₀.e Ω
abbrev image (P : Ideal R) := P.map l₀.π
abbrev D := paddedBox l₀.u Fν l₀.lim
abbrev W := spaceMass (l₀.n+2) l₀.lim
structure Compatible (Q : Motion) (E : ℚ) : Prop where
  size : Q.dim = l₀.n + 2
  heavy : Q.E = E
  volume : Q.V = Dual.V
  threshold : Q.Y ≤ l₀.coeff * topRate
  staticCost : E * Dual.V ≤ Q.C * l₀.coeff
def Screen (Q : Motion) (P : Ideal R) := ∃ F d, PlaneLaw P F d ∧ Q.Y ≤ l₀.magnitude F
theorem direct : Restriction l₀.π := restricted l₀.e Ω
theorem prime (hp : Parent P axis) : (l₀.image P).IsPrime :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).1
theorem center (hp : Parent P axis) : (l₀.image P).comap l₀.π = P :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).2
theorem dim_eq (hp : Parent P axis) : dim (l₀.image P) = l₀.n := by
  have he := generic_dimension l₀.e hp.prime (l₀.primary hp)
  rw [hp.size] at he
  have := l₀.add
  unfold image π
  omega
theorem probe (q : Weigh N G C) (hp : Parent P axis) :
    Nonempty (Probe N l₀.π (l₀.image P) (l₀.n+2) (normal2 axis G C)) := by
  have ha := l₀.add
  obtain ⟨p,_⟩ := q.parent l₀.direct (l₀.prime hp) (n:=l₀.n+2)
    (r:=Fintype.card ν) (axis:=axis) (by rw [l₀.center hp];exact hp)
    (by rw [l₀.dim_eq hp,l₀.center hp,hp.size];exact ha) (by omega)
  exact ⟨p⟩
theorem cost_nonneg (F : R) : 0 ≤ l₀.magnitude F :=
  (mul_nonneg l₀.positive.le (intrinsic_nn F)).trans (l₀.rel F)
theorem price_eq (h : F ≠ 0) :
    rate l₀.u l₀.D l₀.n l₀.W (l₀.π F) = l₀.magnitude F := by
  have he := l₀.price h
  rw [faceRate,l₀.card,Nat.add_sub_cancel] at he
  exact he
theorem charge_eq (hs : ScaleEq G C E) (hm : l₀.Compatible Q E) (hp : Parent P axis) :
    Atlas71.Multi.charge Q.E Q.V l₀.W C (l₀.bill E axis P) * normal2 axis G C = deg (l₀.image P) l₀.D := by
  rw [Atlas71.Multi.charge,hm.heavy,hm.volume]
  refine Eq.trans ?_ (l₀.degree hs hp)
  unfold Atlas71.Physical.factor
  ring
theorem floor (hm : l₀.Compatible Q E) (h : l₀.Screen Q P) (hF : F ≠ 0) (hP : F ∈ P) :
    Q.Y ≤ l₀.magnitude F ∧ Q.Y * degreeOf 2 F ≤ l₀.magnitude F := by
  have he : Q.Y * degreeOf 2 F ≤ l₀.magnitude F := calc
    _ ≤ l₀.coeff * topRate * degreeOf 2 F := mul_le_mul_of_nonneg_right hm.threshold (Nat.cast_nonneg _)
    _ ≤ l₀.coeff * intrinsic F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (high_factor _) l₀.positive.le
    _ ≤ _ := l₀.rel F
  refine ⟨?_,he⟩
  by_cases hd : degreeOf 2 F = 0
  · obtain ⟨f,d,hf,hc⟩ := h
    exact hc.trans (l₀.dvd ((hf.test F hd).mp hP) hF)
  exact (le_mul_of_one_le_right Q.degree.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)).trans he
theorem axis_control (hm : l₀.Compatible Q E) (h : l₀.Screen Q P)
    (q : Weigh N G C) (hp : Parent P true) (hf : Prime F) (hs : SmallFactor F) :
    (van N P F:ℚ)/C ≤ l₀.magnitude F / Q.Y := by
  by_cases ht : F ∈ P
  · have hc := l₀.floor hm h hf.ne_zero ht
    obtain ⟨f,d,hf',_⟩ := h
    obtain ⟨i,hi⟩ := factor_deriv hs hf
    have hd : jetPlaces.card = dim P := by rw [hp.size];decide
    have hu := Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
      hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
    apply le_trans (b:=((max (degreeOf 2 F) 1:ℕ):ℚ))
    · apply (div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
      rw [mul_comm]
      exact_mod_cast hu
    rw [le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
    exact max_le hc.2 hc.1
  rw [Nat.eq_zero_of_not_pos (mt (van_pos N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
  exact div_nonneg (l₀.cost_nonneg _) Q.degree.le
end Lens
end Iris71.Geo
end
end

/- AtlasLensTargets71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
def Invoices (Q : Motion) (U₀ : Finset κ) (M : κ → Ideal R) (count : κ → ℚ) : Prop :=
  ∀ F : R, Prime F → Fixed F → SmallFactor F →
    staticFee slots F < Q.L → ∀ I ⊆ U₀, (∀ i ∈ I, F ∈ M i) →
    (∑ i ∈ I, count i) ≤ Q.A * staticFee slots F ^ 3
theorem targets (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i)) :
    Nonempty (Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D l₀.W
      w (fun i => normal2 (ax i) G C)) := by
  refine ⟨⟨l₀.direct,hs.pos,hm.size,fun i => (l₀.probe q (hp i)).some,fun i _ => l₀.dim_eq (hp i),?_,?_,?_⟩⟩
  · intro i hi j hj he
    exact hn hi hj ((l₀.center (hp i)).symm.trans ((congrArg (Ideal.comap l₀.π) he).trans (l₀.center (hp j))))
  · intro i hi
    rw [hw i hi];exact l₀.nn hs.large (hp i)
  intro i hi
  rw [hw i hi]
  exact (l₀.charge_eq hs hm (hp i)).le
theorem static_bound (hm : l₀.Compatible Q E) (F : R) :
    Q.E * staticFee slots F ≤ Q.C * l₀.magnitude F := by
  rw [hm.heavy]
  calc
    _ = E * Dual.V * intrinsic F := by rw [intrinsic,Dual.V];ring
    _ ≤ Q.C * l₀.coeff * intrinsic F := mul_le_mul_of_nonneg_right hm.staticCost (intrinsic_nn _)
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (l₀.rel _) Q.constant.le
theorem order_eq (q : Parent P axis) (F : R) :
    (van N ((l₀.image P).comap l₀.π) F:ℚ)/C = (van N P F:ℚ)/C := by rw [l₀.center q]
theorem fixed_bill (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i) (hc : Invoices Q U₀ M count)
    (hf : Prime F) (hh : Fixed F) (hb : SmallFactor F) :
    Q.Factor U₀ w count (orders N l₀.π (fun i => l₀.image (M i)) C F) (l₀.magnitude F) := by
  let I := U₀.filter (fun i => F ∈ M i)
  refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
    fun ht => hc F hf hh hb ht I (filter_subset _ _) (fun i h => (mem_filter.mp h).2),
    l₀.static_bound hm F,?_⟩)
  rw [mul_sum,show I = U₀.filter (fun i => F ∈ M i) from rfl,Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  rw [Multi.orders,l₀.center (hp i)]
  split
  · rw [mul_comm Q.E]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),← hs.ratio]
    exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
  next he =>
    rw [Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
      Nat.cast_zero,zero_div,mul_zero]
theorem touching (q : Weigh N G C) (hp : Parent P false) : Touch N l₀.π (l₀.image P) C := by
  obtain ⟨f,hf,hd⟩ := (show OneLight P from hp.light)
  rw [Touch,l₀.center hp]
  rcases hd with hd|hd
  · exact ⟨f,hf,3,q.first,hd⟩
  · exact ⟨f,hf,4,q.second,hd⟩
end Lens
end Iris71.Geo
end
end

/- AtlasLensFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem volume_eq (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    d₀ 0 = l₀.W := p.volume
theorem layer_ne (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    N.V j₀ ≠ ⊥ := by
  intro he
  have h : liftSystem Fν l₀.π (N.V j₀) = ⊥ := by simp [liftSystem,he]
  apply p.pos
  rw [h]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
theorem per_factor (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π (N.V j₀)), l₀.π F ∣ f) :
    Q.Factor U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e (l₀.layer_ne p) hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_bill q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_control hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
end Lens
end Iris71.Geo
end
end

/- AtlasLensSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem layer (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.Layer ℕ U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_motion p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_factor q hs hm p hbox hp hl h.some hc)
theorem Invoices.lift (hc : Invoices Q U₀ M count) {I : Finset κ} (hi : I ⊆ U₀) :
    Invoices Q I.attach (fun j => M j) (fun j => count j) := by
  intro F hf hh hb hl S hS hs
  have h := hc F hf hh hb hl (S.image Subtype.val)
    (by intro i h;obtain ⟨k,_,rfl⟩ := mem_image.mp h;exact hi k.property)
    (by intro i h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact hs k hk)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h
theorem source (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) : Q.Source ℕ rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_⟩
  intro I hI _ i hi hR
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hR
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.Layer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.layer (M:=fun k : J => M k) (ax:=fun k => ax k) q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (hc.lift hU) (fun k _ => (hp' k).2.2.2)
end Lens
end Iris71.Geo
end
end

/- AtlasPaneSum71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment (E b r : ℚ) (P : Ideal R) (k : ℕ) := share b k r (p.cost E P k)
theorem pay_nn (hs : 0 < E) (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : Child P k) :
    0 ≤ p.payment E b r P k := by
  have := p.child_nonneg hs hp
  unfold payment share
  split <;> positivity
theorem coarse (q : Weigh N G C) (hs : ScaleEq G C E) (hz : 0 ≤ z) (hs' : 0 < s)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (f i))
    (ht : ∀ i ∈ U₀, Early N C (M i) z s (t i)) (hl : ∀ i ∈ U₀, z ≤ t i) :
    CoarseSource rows z s (E*Dual.V) U₀ (fun i => p.actual E (f i) (M i)) t := by
  refine hF.coarse (L:=fun i => p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
    (fun i hi => p.site_parent q hs (hp i hi) (ht i hi)) hl
  intro i hi j hj h
  have h₁ := hp i hi
  have h₂ := hp j hj
  have h₃ := p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
  exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size]))
theorem child_compare (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i)) :
    ∀ i ∈ U₀, ∀ j ∈ U₀, p.image (M i) ≤ p.image (M j) → i = j := by
  intro i hi j hj h
  exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
    (p.child_ind (hp j hj)) h)
theorem pressure (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ childCap s) :
    Pressure rows z s b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) :=
  hF.pressure (L:=fun i => p.image (M i)) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    hs' hb (p.child_compare hn hp) (fun i hi => p.site_child q hs (hp i hi) (ht i hi))
    (fun i hi => (hp i hi).small) hl hr
end Pane
end Iris71.Geo
end
end

/- IrisDualRoot -/
section
namespace Iris71.Dual
structure Step where
  g : ℕ
  v : ℕ
  y : ℕ
def Step.large (a : Step) : Bool :=
  decide ((unit+timesUp 119700000 a.g)*unit ≤ a.v^2)
def Phase.recN (P : Phase) (g : ℕ) := reciprocalN (P.L₂*g)
def Phase.argument (P : Phase) (g h : ℕ) :=
  overUp (timesUp (timesUp g g) h) (P.recN g)
def Step.root (a : Step) (P : Phase) (h : ℕ) : Bool :=
  decide (P.recN a.g = 0 ∨ (P.argument a.g h)^3 * unit ≤ a.y^4)
def Step.top (a : Step) (P : Phase) (h : ℕ) : ℕ :=
  if P.recN a.g = 0 then 251*unit else
    min (251*unit) (timesUp 649064 (timesUp a.g h)+timesUp 167182 a.y)
variable {a : Step} {P : Phase} {z : Entry} {h t y : ℕ}
theorem Step.large_bound (hv : a.large = true) :
    1+val 119700000 * val a.g ≤ (val a.v)^2 := by
  apply le_trans (add_le_add le_rfl (le_timesUp _ _))
  rw [← val_unit, ← val_add]
  have h' := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true hv)
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  push_cast
  linarith only [h']
theorem root_bound (hv : t^3 * unit ≤ y^4) : (val t)^3 ≤ (val y)^4 := by
  have h' := Nat.cast_le (α := ℚ) |>.mpr hv
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  linarith only [h']
theorem Phase.recN_bound (P : Phase) (g : ℕ) :
    val (P.recN g) ≤ reciprocal (P.L₂*val g) :=
  reciprocalN_le (val_scale _ _).ge
theorem Phase.argument_bound (P : Phase) (g h : ℕ) (hu : 0 < P.recN g) :
    val g ^2 * val h / reciprocal (P.L₂*val g) ≤ val (P.argument g h) := by
  have hn := P.recN_bound g
  apply (div_le_iff₀ ((val_pos hu).trans_le hn)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (val_nn _))
  apply le_trans _ (le_overUp _ hu)
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem Step.top_bound (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : z.N ≤ val (a.top P h) := by
  have hn : z.N ≤ val (251*unit) := by rw [val_whole]; norm_num; exact hz.limit
  unfold top
  split
  · exact hn
  rename_i he
  rw [val_min,val_add]
  refine le_min hn ?_
  have hp : 0 < P.recN a.g := Nat.pos_of_ne_zero he
  have hx := (val_pos hp).trans_le (P.recN_bound _)
  have hy := root_bound ((of_decide_eq_true hu).resolve_left he)
  have ht : (val a.g ^ 2 * val h / reciprocal (P.L₂ * val a.g)) ^ 3 ≤ val a.y ^ 4 :=
    (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
      (P.argument_bound _ _ hp) _).trans hy
  apply le_trans (hb _ hg _ hh hx _ (val_nn a.y) ht)
  rw [mul_assoc]
  exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
theorem Step.sleeping_price (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : Price z (val 0) (val 0) (val (a.top P h)) :=
  ⟨by simpa using hz.front, by simpa using hz.reverseHalf, top_bound hz hb hg hh hu⟩
end Iris71.Dual
end

/- IrisDualProjected -/
section
namespace Iris71.Dual
def Phase.projectN (P : Phase) (W : Window) (d c : ℕ) :=
  P.payoutN W.r (P.directN W.r (timesUp 101000000 d) c)
variable {P : Phase} {W : Window} {z : Entry} {a : Step} {c d g : ℕ} {D : ℚ → ℚ}
theorem Phase.Projected.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < c) (hh : z.H ≤ val c) (hq : P.Projected z D)
    (hd : Active z (val W.r) → 0 < D (val W.r) ∧ D (val W.r) ≤ val d) :
    val (P.projectN W d c) * z.N ≤ z.Q := by
  apply Phase.Paid.localBound hp (hq _ hh) hz hi
  intro ht
  obtain ⟨hl,hr⟩ := hd ht
  exact P.directN_le W.r (mul_pos (val_pos (by decide)) hl)
    ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc
theorem Phase.Projected.low (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.C) (hg : z.G ≤ val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x)) :
    val (P.projectN W (lowDegreeN g) W.C) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hi.front (fun _ => ⟨lowDegree_pos _,lowDegreeN_bound g⟩)
theorem Phase.Projected.high (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H)
    (hg : z.G ≤ val g) (hx : 0 < val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => jetDegree x)) :
    val (P.projectN W (jetDegreeN g) W.H) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hh (fun _ => ⟨jetDegree_pos hx,jetDegreeN_bound g⟩)
theorem Phase.LargePaid.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H) (hg : z.G ≤ val a.g) (hx : 0 < val a.g)
    (hv : a.large = true) (hq : P.LargePaid z) :
    val (P.projectN W (invDegreeN a.g W.r a.v) W.H) * z.N ≤ z.Q := by
  apply (hq _ hg _ (val_nn _) (Step.large_bound hv)).bound hp hi hz hc hh
  intro ht
  have hr : 0 < W.r := Nat.pos_of_ne_zero fun h =>
    ht.2.1.ne' (by rw [h,val_zero])
  exact ⟨lt_of_lt_of_le (jetDegree_pos hx) (le_max_left _ _),invDegreeN_bound _ _ hr⟩
theorem floor_half {l b : ℕ} {x u : ℚ} (hl : val l ≤ x)
    (hv : x/2 ≤ u) (hb : u ≤ val b) :
    l ≤ 2*b ∧ u-x/2 ≤ val (b-l/2) := by
  constructor
  · apply val_le.mp
    rw [val_scale]
    norm_num
    linarith only [hl,hv,hb]
  · rw [val_ramp]
    apply le_max_of_le_right
    linarith only [hl,hb,val_half l]
end Iris71.Dual
end

/- IrisDualLow -/
section
namespace Iris71.Dual
open Certificate
def Score.low (s : Score) (P : Phase) (W : Window) (l g : ℕ) : Bool :=
  let u := P.lowRateN g
  let q := P.projectN W (lowDegreeN g) W.C
  s.direct P .base l u W.C 364898893 0 q &&
    (if l ≤ W.g then s.direct P .weak l u (min W.C W.h) (251*unit) 0 q else true) &&
    (if l ≤ 2*W.H then s.direct P .front l u W.H (251*unit) 0 q else true)
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {l g n ρ : ℕ}
theorem Score.low_sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hl : val l ≤ z.G) (hg : z.G ≤ val g) (hcase : LowCase z.family n ρ)
    (hb : ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val n))
    (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x))
    (hs : (w.atTime p W.t).low P W l g = true) :
    z.N ≤ w.charge p z := by
  have hq' := Phase.Projected.low hp hi hz.toBasic hc hg hq
  have hb' := (hb _ hg).round hz.samples (P.lowRateN_bound _) le_rfl
  unfold low at hs
  dsimp only at hs
  obtain ⟨h₀₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h₀₁
  have side := fun h : l ≤ 2*W.H => by
    rw [ite_eq_left h] at h₂
    exact h₂
  generalize hf : z.family = f at hcase
  cases hcase with
  | medium =>
    have hG : z.G ≤ val W.g := by simpa [Entry.g,hf,Family.useG] using hi.g
    have hH : z.H ≤ val W.h := by simpa [Entry.h,hf,Family.useH] using hi.h
    rw [ite_eq_left (val_le.mp (hl.trans hG))] at h₁
    exact direct_sound hb' hz hf (by rw [val_min]; exact le_min hi.front hH) hl hq' hi.right h₁
  | front =>
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    exact direct_sound hb' hz hf hH hl hq' hi.right (side (floor_half hl hz.front hH).1)
  | cheap => exact direct_sound hb' hz hf hi.front hl hq' hi.right h₀
end Iris71.Dual
end

/- IrisDualHigh -/
section
namespace Iris71.Dual
open Certificate
def Score.high (s : Score) (P : Phase) (W : Window) (l : ℕ) (a : Step) : Bool :=
  if l ≤ W.G ∧ l ≤ 2*W.H then
    let h := W.H-l/2
    let q := P.projectN W (invDegreeN a.g W.r a.v) W.H
    a.large && a.root P h &&
      s.direct P .full l (P.properRateN a.g) W.H (251*unit) 0
        (P.projectN W (jetDegreeN a.g) W.H) &&
      s.direct P .full l («over» unit (graphCostN a.g h)) W.H (251*unit) 0 q &&
      s.direct P .full l 0 W.H (a.top P h) 0 q
  else true
def Step.check (a : Step) (s : Score) (P : Phase) (W : Window) (l : ℕ) :=
  s.low P W l a.g && s.high P W l a
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {a : Step} {l : ℕ}
theorem Price.round_zero {x : ℚ} {u : ℕ} (h : Price z x 0 251)
    (hn : 0 ≤ z.N) (hu : val u ≤ x) : Price z (val u) (val 0) (val (251*unit)) := by
  have hr : Price z x 0 (val (251*unit)) := by rw [val_whole]; norm_num; exact h
  exact hr.round hn hu val_zero.le
theorem Step.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val l ≤ z.G)
    (hx : 0 < z.G) (hg : z.G ≤ val a.g) (hr : Linked P z)
    (hs : a.check (w.atTime p W.t) P W l = true) :
    z.N ≤ w.charge p z := by
  have hx' := hx.trans_le hg
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hs
  have high := fun hf : z.family = .full => by
    have hG : z.G ≤ val W.G := by simpa [Entry.sG,hf,Family.strongG] using hi.G
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    have hJ : z.J ≤ val W.H := by simpa [Entry.sJ,hf,Family.strongJ] using hi.J
    obtain ⟨hlt,hh⟩ := floor_half hl hz.front hH
    have hj := (floor_half hl hz.reverseHalf hJ).2
    have hlg := val_le.mp (hl.trans hG)
    rw [Score.high,ite_eq_left (And.intro hlg hlt)] at h₁
    simp only [Bool.and_eq_true] at h₁
    exact And.intro hH (And.intro hh (And.intro hj h₁))
  cases hr with
  | low hf hb hq => exact Score.low_sound hp hi hz hc hl hg hf hb hq h₀
  | proper hf hb hq =>
    obtain ⟨hH,_,_,⟨⟨⟨_,hs⟩,_⟩,_⟩⟩ := high hf
    have hq' := Phase.Projected.high hp hi hz.toBasic hd hH hg hx' hq
    have hb' := (hb _ hg).round_zero hz.samples (P.properRateN_bound _)
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | graph hf hb hq =>
    obtain ⟨hH,hh,_,⟨⟨⟨⟨hv,_⟩,_⟩,hs⟩,_⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := (hb _ hg _ hh).round_zero hz.samples (graphRateN_bound _ hx')
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | dormant hf hb hq =>
    obtain ⟨hH,_,hj,⟨⟨⟨⟨hv,hu⟩,_⟩,_⟩,hs⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := Step.sleeping_price hz hb hg hj hu
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
end Iris71.Dual
end

/- IrisDualPlan -/
section
namespace Iris71.Dual
open Certificate Finset
structure Strip where
  size : ℕ
  step : ℕ → Step
def Strip.left (S : Strip) (i : ℕ) := if i = 0 then 15000000 else (S.step (i-1)).g
def Strip.check (S : Strip) (s : Score) (P : Phase) (W : Window) : Bool :=
  decide (0 < S.size ∧ 2*W.C ≤ (S.step (S.size-1)).g) &&
    allN S.size fun i => (S.step i).check s P W (S.left i)
structure Plan where
  atlas : Atlas
  row : ℕ → ℕ
  strip : ℕ → Strip
  w : Weights
private def pcIf {α : Type} (c : Bool) (t e : α) : α := Bool.casesOn (motive := fun _ => α) c e t
private def pcMin (a b : ℕ) : ℕ := Bool.casesOn (motive := fun _ => ℕ) (Nat.ble a b) b a
private def pcMax (a b : ℕ) : ℕ := Bool.casesOn (motive := fun _ => ℕ) (Nat.ble a b) a b
private def pcTimes (x y : ℕ) : ℕ := Nat.div (Nat.mul x y) 100000000
private def pcOver (x y : ℕ) : ℕ := Nat.div (Nat.mul x 100000000) y
private def pcTimesUp (x y : ℕ) : ℕ := Nat.add (pcTimes x y) 1
private def pcOverUp (x y : ℕ) : ℕ := Nat.add (pcOver x y) 1

private def pcRecip (z : ℕ) : ℕ :=
  let e := Nat.sub 100000000 (Nat.add (Nat.div z 274860000) 1)
  pcMin 11235955 (Nat.div (Nat.mul (Nat.mul 1000 e) e) (Nat.mul 4001 (Nat.add 100000000 e)))

private structure WinCtx where
  k500 : ℕ
  PC : ℕ
  PC2 : ℕ
  PL : ℕ
  PL0 : ℕ
  PL2 : ℕ
  Ps : ℕ
  Paxis : ℕ
  r : ℕ
  br : ℕ
  eta : ℕ
  cart : ℕ
  allowR : ℕ
  r2lim : ℕ
  baseInc : ℕ
  capC : ℕ
  capH : ℕ
  twoH : ℕ
  twoR : ℕ
  invBase : ℕ
  WG : ℕ
  WH : ℕ
  Wg : ℕ
  Wh : ℕ
  WC : ℕ
  sX : ℕ
  sg : ℕ
  sH : ℕ
  shH : ℕ
  sJ : ℕ

private def pcPayout (c : WinCtx) (q : ℕ) : ℕ := pcMin c.eta (pcMax c.cart q)
private def pcLine (c : WinCtx) (d : ℕ) : ℕ := pcOver (pcTimes c.br (pcRecip (Nat.mul c.PL d))) d
private def pcProjC (c : WinCtx) (d : ℕ) : ℕ := pcPayout c (pcMin (pcLine c (pcTimesUp 101000000 d)) c.capC)
private def pcProjH (c : WinCtx) (d : ℕ) : ℕ := pcPayout c (pcMin (pcLine c (pcTimesUp 101000000 d)) c.capH)

private def pcPassBase (c : WinCtx) (h j q : ℕ) : Bool :=
  Nat.ble 10000000000000000 (Nat.add (Nat.add (Nat.mul c.sX q) (Nat.mul c.sH h)) (Nat.mul c.sJ j))

private def pcPassFront (c : WinCtx) (h j q : ℕ) : Bool :=
  Nat.ble 10000000000000000 (Nat.add (Nat.add (Nat.mul c.sX q) (Nat.mul c.shH h)) (Nat.mul c.sJ j))

private def pcPassFull (c : WinCtx) (g h j q : ℕ) : Bool :=
  Nat.ble 10000000000000000
    (Nat.add (Nat.add (Nat.add (Nat.mul c.sX q) (Nat.mul c.sg g)) (Nat.mul c.shH h)) (Nat.mul c.sJ j))

private def pcPassFam (c : WinCtx) (f : Family) (g h j q : ℕ) : Bool :=
  match f with
  | .full | .weak => pcPassFull c g h j q
  | .front => pcPassFront c h j q
  | .back | .base => pcPassBase c h j q

private def pcPerDeg (l u b top : ℕ) : ℕ :=
  pcMax (pcOver l top) (pcOver (pcTimes l u) (Nat.sub b (Nat.div l 2)))

private def pcDirectBase (c : WinCtx) (l u b top q sq : ℕ) : Bool :=
  let g := pcPerDeg l u b top
  let g2 := Nat.div g 2
  pcPassBase c (pcMax (Nat.add g2 u) sq) g2 q

private def pcDirectWeak (c : WinCtx) (l u b top q sq : ℕ) : Bool :=
  let g := pcPerDeg l u b top
  let g2 := Nat.div g 2
  pcPassFull c g (pcMax (Nat.add g2 u) sq) g2 q

private def pcDirectFront (c : WinCtx) (l u b top q sq : ℕ) : Bool :=
  let g := pcPerDeg l u b top
  let g2 := Nat.div g 2
  pcPassFront c (pcMax (Nat.add g2 u) sq) g2 q

private def pcDirectFull (c : WinCtx) (l u b top q sq : ℕ) : Bool :=
  let g := pcPerDeg l u b top
  let g2 := Nat.div g 2
  pcPassFull c g (pcMax (Nat.add g2 u) sq) g2 q

private def pcDirectFullZero (c : WinCtx) (l top q sq : ℕ) : Bool :=
  let g := pcOver l top
  let g2 := Nat.div g 2
  pcPassFull c g (pcMax g2 sq) g2 q

private def pcSmall (c : WinCtx) (P : Phase) : Bool :=
  let q := pcPayout c 0
  let sm := pcMax 6000000 (pcTimesUp P.proper (Nat.add c.WC 3500000000))
  let x := Nat.add (pcMax c.WG c.WH) 3800000000
  let cv := pcTimesUp P.curve (pcTimesUp x x)
  pcPassBase c (pcOver 100000000 sm) 0 q &&
    pcPassBase c 0 (pcOver 100000000 3030000) q &&
    pcPassFront c (pcOver 100000000 cv) 0 q

private def pcAllowed (c : WinCtx) (a : Axis) : Bool :=
  match a.family with
  | .full => Nat.ble a.G c.WG && Nat.ble a.H c.WH && Nat.ble a.J c.WH
  | .weak => Nat.ble a.G c.Wg && Nat.ble a.H c.Wh && Nat.ble a.J c.WC
  | .front => Nat.ble a.H c.WH && Nat.ble a.J c.WC
  | .back => Nat.ble a.H c.WC && Nat.ble a.J c.WH
  | .base => Nat.ble a.H c.WC && Nat.ble a.J c.WC

private def pcIndiv (k500 q g m : ℕ) : ℕ :=
  pcMax g (pcOver (pcTimes m q) k500)

private def pcAxisPasses (c : WinCtx) (a : Axis) : Bool :=
  pcIf (pcAllowed c a)
    (let q :=
      pcIf (Nat.beq a.z 0) (pcPayout c 0)
        (let tang := pcTimes a.root c.r
         let tk := a.tick
         let inc :=
           pcIf (Nat.ble (Nat.mul a.z c.PC2) c.r2lim && Nat.ble (Nat.mul tk c.r) c.PC)
             (pcMax tang (Nat.add c.baseInc (pcTimes a.z (Nat.sub c.PC (Nat.mul tk c.r)))))
             tang
         pcPayout c (pcTimes c.Paxis (Nat.sub inc c.allowR)))
     pcPassFam c a.family (pcIndiv c.k500 q a.g a.G)
       (pcMax (pcIndiv c.k500 q a.h a.H) (pcTimes c.Ps q))
       (pcIndiv c.k500 q a.j a.J) q)
    true

private def pcAxesLoop (c : WinCtx) (D : Catalog) (n : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true)
    (fun _ ih i => pcAxisPasses c (D.item i) && ih (Nat.add i 1))
    n

private def pcStepCheck (c : WinCtx) (l g v y : ℕ) : Bool :=
  let ld := pcMax 1000000000 (pcTimesUp 610000000 g)
  let uLow := pcOver (Nat.mul 6813 (pcRecip (Nat.mul c.PL0 ld))) ld
  let qLow := pcProjC c ld
  let sqLow := pcTimes c.Ps qLow
  pcDirectBase c l uLow c.WC 364898893 qLow sqLow &&
    pcIf (Nat.ble l c.Wg) (pcDirectWeak c l uLow (pcMin c.WC c.Wh) 25100000000 qLow sqLow) true &&
    pcIf (Nat.ble l c.twoH) (pcDirectFront c l uLow c.WH 25100000000 qLow sqLow) true &&
    pcIf (Nat.ble l c.WG && Nat.ble l c.twoH)
      (let h := Nat.sub c.WH (Nat.div l 2)
       let gg := pcTimesUp g g
       let rg := pcRecip (Nat.mul c.PL2 g)
       let largeOk := Nat.ble (Nat.mul (Nat.add 100000000 (pcTimesUp 119700000 g)) 100000000) (Nat.mul v v)
       let rootOk :=
         pcIf (Nat.beq rg 0) true
           (let arg := pcOverUp (pcTimesUp gg h) rg
            let y2 := Nat.mul y y
            Nat.ble (Nat.mul (Nat.mul (Nat.mul arg arg) arg) 100000000) (Nat.mul y2 y2))
       largeOk && rootOk &&
         (let jd := pcTimesUp 364500000 g
          let qJet := pcProjH c jd
          let uProp := pcOver (Nat.mul 37247 rg)
            (pcMax (pcTimesUp 3720000000 g) (Nat.add (pcTimesUp 1330000000 gg) 200000000))
          pcDirectFull c l uProp c.WH 25100000000 qJet (pcTimes c.Ps qJet) &&
            (let invD := pcMax jd (pcMax c.invBase (Nat.add (pcTimesUp 182300000 g) (pcOverUp (Nat.add 100000000 v) c.twoR)))
             let qInv := pcProjH c invD
             let sqInv := pcTimes c.Ps qInv
             let gh := pcTimesUp g h
             let gc := Nat.add (Nat.add (pcTimesUp 216123 gg) (pcTimesUp 4387 (pcTimesUp h h))) (pcTimesUp 359 gh)
             let uGraph := pcOver 100000000 gc
             let top := pcIf (Nat.beq rg 0) 25100000000
               (pcMin 25100000000 (Nat.add (pcTimesUp 649064 gh) (pcTimesUp 167182 y)))
             pcDirectFull c l uGraph c.WH 25100000000 qInv sqInv &&
               pcDirectFullZero c l top qInv sqInv)))
      true

private def pcStripLoop (c : WinCtx) (S : Strip) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ ih i l =>
      let a := S.step i
      let g := a.g
      pcStepCheck c l g a.v a.y && ih (Nat.add i 1) g)
    n

private def pcWinCheck (A : Plan) (P : Phase) (p : Parameters) (D : Catalog)
    (k500 PC2 narrowP : ℕ) (useCartNarrow useAllow : Bool) (i : ℕ) : Bool :=
  let W := A.atlas.window i
  Nat.ble 1 W.C && Nat.ble 1 W.H &&
    (let s := A.w.atTime p W.t
     let r := pcIf (Nat.ble W.l 820000) 0 (Nat.sub W.l 250000)
     let br := Nat.mul P.base r
     let eta :=
       pcIf (Nat.ble r 1100000) (Nat.mul P.early r)
         (pcIf (Nat.ble 1175000 r) (Nat.mul P.late (Nat.add r 205000)) (Nat.mul P.late r))
     let cSz := pcIf (Nat.ble 4000000 r && useCartNarrow) narrowP P.C
     let cDen := pcOverUp cSz r
     let cart := pcOver (pcTimes br (pcRecip (Nat.mul P.L cDen))) cDen
     let al := pcIf useAllow (pcMin P.loss (Nat.sub 1565000000 (Nat.mul 307 r))) P.loss
     let allowR := pcTimesUp al r
     let r2lim := Nat.mul (Nat.mul 52152 (Nat.mul r r)) 100000000
     let baseInc := pcOver (pcTimes (Nat.mul 52152 r) r) P.C
     let capC := pcOver br (Nat.mul 8 W.C)
     let capH := pcOver br (Nat.mul 8 W.H)
     let twoH := Nat.mul 2 W.H
     let twoR := Nat.mul 2 r
     let invBase := pcOverUp 200000000 r
     let c : WinCtx :=
       ⟨k500, P.C, PC2, P.L, P.L₀, P.L₂, P.s, P.axis,
        r, br, eta, cart, allowR, r2lim, baseInc, capC, capH, twoH, twoR, invBase,
        W.G, W.H, W.g, W.h, W.C, s.X, s.g, s.H, Nat.add s.h s.H, s.J⟩
     let S := A.strip i
     pcSmall c P &&
       pcAxesLoop c D D.size 0 &&
       (Nat.ble 1 S.size && Nat.ble (Nat.mul 2 W.C) (S.step (Nat.sub S.size 1)).g &&
         pcStripLoop c S S.size 0 15000000))

private def pcWinLoop (A : Plan) (P : Phase) (p : Parameters) (D : Catalog)
    (k500 PC2 narrowP : ℕ) (useCartNarrow useAllow : Bool) (n : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true)
    (fun _ ih i => pcWinCheck A P p D k500 PC2 narrowP useCartNarrow useAllow i && ih (Nat.add i 1))
    n

private def pcCheck (A : Plan) (k : ℕ) (P : Phase) (p : Parameters) (D : Catalog) : Bool :=
  Nat.ble 1 P.C && Nat.ble 10000000000000000 (Nat.mul A.w.X (P.payoutN 5060000 0)) &&
    (let k500 := Nat.mul k 500000
     let PC2 := Nat.mul P.C P.C
     let narrowP := Nat.div (Nat.add (Nat.mul 100 P.C) 100) 101
     let useCartNarrow := Nat.ble P.C 2000000000
     let useAllow := Nat.ble P.L 51786 && Nat.ble P.C 1800000000
     pcWinLoop A P p D k500 PC2 narrowP useCartNarrow useAllow A.atlas.size 0)

def Plan.check (A : Plan) (k : ℕ) (P : Phase) (p : Parameters) (D : Catalog) : Bool :=
  pcCheck A k P p D
def Plan.fits (A : Plan) (b : Bin) (n : ℕ) : Bool :=
  A.atlas.covers b.table A.row && A.w.check b n
structure Bound (P : Phase) (p : Parameters) (D : Catalog) (b : Bin) (n : ℕ) : Prop where
  result : ∀ {ι : Type*} {I : Finset ι} {r : ι → Entry},
    b.table.Valid → Upper I r b.table → Totals p b r I →
    (∀ i ∈ I, (r i).Basic) → (∀ i ∈ I, Local P D (r i)) →
    (∑ i ∈ I, (r i).N) ≤ val n
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {S : Strip} {A : Plan} {D : Catalog} {b : Bin} {n : ℕ}
theorem Strip.cover (hs : 0 < S.size) (hl : val 15000000 ≤ z.G)
    (hu : z.G ≤ val (S.step (S.size-1)).g) :
    ∃ i < S.size, val (S.left i) ≤ z.G ∧ z.G ≤ val (S.step i).g := by
  by_contra! h
  have hh : ∀ i < S.size, val (S.step i).g < z.G := by
    intro i
    induction i with
    | zero => exact fun hi => h _ hi hl
    | succ i ih =>
      intro hi
      exact h _ hi (by simpa [left] using (ih (Nat.lt_of_succ_lt hi)).le)
  exact (hh (S.size-1) (Nat.sub_lt hs (by decide))).not_ge hu
theorem Strip.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val 15000000 ≤ z.G) (hr : Linked P z)
    (hs : S.check (w.atTime p W.t) P W = true) :
    z.N ≤ w.charge p z := by
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true hu
  have hh : z.G ≤ val (2*W.C) := by
    rw [val_scale]
    norm_num
    linarith only [hz.front,hi.front]
  obtain ⟨i,hh',hl',hg⟩ := cover h₀ hl (hh.trans (val_le.mpr h₁))
  exact Step.sound hp hi hz hc hd hl' ((val_pos (by decide)).trans_le hl) hg hr
    (allN_eq.mp hv i hh')
private theorem pcAdd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem pcMul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem pcSub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem pcDiv_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem pcIf_true {α : Type} (t e : α) : pcIf true t e = t := rfl
private theorem pcIf_false {α : Type} (t e : α) : pcIf false t e = e := rfl

private theorem pcBle_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

private theorem pcBeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hb) h

private theorem pcMin_eq (a b : ℕ) : pcMin a b = min a b := by
  unfold pcMin
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, min_eq_left h]
  · rw [pcBle_false h, min_eq_right (Nat.le_of_not_ge h)]

private theorem pcMax_eq (a b : ℕ) : pcMax a b = max a b := by
  unfold pcMax
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, max_eq_right h]
  · rw [pcBle_false h, max_eq_left (Nat.le_of_not_ge h)]

private theorem pcTimes_eq (x y : ℕ) : pcTimes x y = times x y := rfl
private theorem pcOver_eq (x y : ℕ) : pcOver x y = «over» x y := rfl
private theorem pcTimesUp_eq (x y : ℕ) : pcTimesUp x y = timesUp x y := rfl
private theorem pcOverUp_eq (x y : ℕ) : pcOverUp x y = overUp x y := rfl

private theorem pcRecip_eq (z : ℕ) : pcRecip z = reciprocalN z := by
  unfold pcRecip reciprocalN unit
  rw [pcMin_eq]
  rfl

private def mkWinCtx (k : ℕ) (P : Phase) (W : Window) (s : Score) : WinCtx :=
  ⟨k * 500000, P.C, P.C * P.C, P.L, P.L₀, P.L₂, P.s, P.axis,
   W.r, P.base * W.r, P.etaN W.r, P.cartN W.r, timesUp (P.allowanceN W.r) W.r,
   52152 * (W.r * W.r) * unit, «over» (times (52152 * W.r) W.r) P.C,
   «over» (P.base * W.r) (8 * W.C), «over» (P.base * W.r) (8 * W.H),
   2 * W.H, 2 * W.r, overUp (2 * unit) W.r,
   W.G, W.H, W.g, W.h, W.C, s.X, s.g, s.H, s.h + s.H, s.J⟩

private theorem pcPayout_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (q : ℕ) :
    pcPayout (mkWinCtx k P W s) q = P.payoutN W.r q := by
  unfold pcPayout Phase.payoutN mkWinCtx
  rw [pcMin_eq, pcMax_eq]

private theorem pcLine_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (d : ℕ) :
    pcLine (mkWinCtx k P W s) d = P.lineN W.r d := by
  unfold pcLine Phase.lineN mkWinCtx
  rw [pcOver_eq, pcTimes_eq, pcRecip_eq]
  rfl

private theorem pcProjC_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (d : ℕ) :
    pcProjC (mkWinCtx k P W s) d = P.projectN W d W.C := by
  unfold pcProjC Phase.projectN Phase.directN
  rw [pcPayout_eq, pcMin_eq, pcLine_eq, pcTimesUp_eq]
  rfl

private theorem pcProjH_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (d : ℕ) :
    pcProjH (mkWinCtx k P W s) d = P.projectN W d W.H := by
  unfold pcProjH Phase.projectN Phase.directN
  rw [pcPayout_eq, pcMin_eq, pcLine_eq, pcTimesUp_eq]
  rfl

private theorem pcPassFam_eq (k : ℕ) (P : Phase) (W : Window) (s : Score)
    (f : Family) (g h j q : ℕ) :
    pcPassFam (mkWinCtx k P W s) f g h j q = s.pass f g h j q := by
  apply Bool.eq_iff_iff.mpr
  cases f <;>
    simp only [pcPassFam, pcPassFull, pcPassFront, pcPassBase, Score.pass, mkWinCtx,
      Family.useG, Family.useH, unit, Nat.ble_eq, decide_eq_true_eq,
      pcAdd_eq, pcMul_eq, Bool.false_eq_true, ite_true, ite_false,
      Nat.add_mul, Nat.mul_zero, Nat.add_zero] <;>
    constructor <;> intro H <;> omega

private theorem pcPerDeg_eq (l u b top : ℕ) : pcPerDeg l u b top = perDegree l u b top := by
  unfold pcPerDeg perDegree
  rw [pcMax_eq, pcOver_eq, pcOver_eq, pcTimes_eq, pcSub_eq, pcDiv_eq]

private theorem pcDirectBase_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (l u b top q : ℕ) :
    pcDirectBase (mkWinCtx k P W s) l u b top q (times P.s q) = s.direct P .base l u b top 0 q := by
  unfold pcDirectBase Score.direct
  simp only [pcPerDeg_eq, pcMax_eq, pcDiv_eq, pcAdd_eq]
  have hpass := pcPassFam_eq k P W s .base (perDegree l u b top)
    (max (perDegree l u b top / 2 + u) (times P.s q)) (perDegree l u b top / 2) q
  simpa [pcPassFam, times] using hpass

private theorem pcDirectWeak_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (l u b top q : ℕ) :
    pcDirectWeak (mkWinCtx k P W s) l u b top q (times P.s q) = s.direct P .weak l u b top 0 q := by
  unfold pcDirectWeak Score.direct
  simp only [pcPerDeg_eq, pcMax_eq, pcDiv_eq, pcAdd_eq]
  have hpass := pcPassFam_eq k P W s .weak (perDegree l u b top)
    (max (perDegree l u b top / 2 + u) (times P.s q)) (perDegree l u b top / 2) q
  simpa [pcPassFam, times] using hpass

private theorem pcDirectFront_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (l u b top q : ℕ) :
    pcDirectFront (mkWinCtx k P W s) l u b top q (times P.s q) = s.direct P .front l u b top 0 q := by
  unfold pcDirectFront Score.direct
  simp only [pcPerDeg_eq, pcMax_eq, pcDiv_eq, pcAdd_eq]
  have hpass := pcPassFam_eq k P W s .front (perDegree l u b top)
    (max (perDegree l u b top / 2 + u) (times P.s q)) (perDegree l u b top / 2) q
  simpa [pcPassFam, times] using hpass

private theorem pcDirectFull_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (l u b top q : ℕ) :
    pcDirectFull (mkWinCtx k P W s) l u b top q (times P.s q) = s.direct P .full l u b top 0 q := by
  unfold pcDirectFull Score.direct
  simp only [pcPerDeg_eq, pcMax_eq, pcDiv_eq, pcAdd_eq]
  have hpass := pcPassFam_eq k P W s .full (perDegree l u b top)
    (max (perDegree l u b top / 2 + u) (times P.s q)) (perDegree l u b top / 2) q
  simpa [pcPassFam, times] using hpass

private theorem pcDirectFullZero_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (l b top q : ℕ) :
    pcDirectFullZero (mkWinCtx k P W s) l top q (times P.s q) = s.direct P .full l 0 b top 0 q := by
  unfold pcDirectFullZero Score.direct
  have hp : perDegree l 0 b top = «over» l top := by
    unfold perDegree times «over»; simp
  rw [hp]
  simp only [pcOver_eq, pcMax_eq, pcDiv_eq]
  have hpass := pcPassFam_eq k P W s .full («over» l top)
    (max («over» l top / 2) (times P.s q)) («over» l top / 2) q
  simpa [pcPassFam, times] using hpass

private theorem pcSmall_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) :
    pcSmall (mkWinCtx k P W s) P = s.small P W := by
  unfold pcSmall Score.small Phase.smallN Phase.curveN
  simp only [pcPayout_eq, pcMax_eq, pcTimesUp_eq, pcOver_eq, pcAdd_eq]
  have h1 := pcPassFam_eq k P W s .base 0 («over» unit (max 6000000 (timesUp P.proper (W.C + 35 * unit)))) 0 (P.payoutN W.r 0)
  have h2 := pcPassFam_eq k P W s .base 0 0 («over» unit 3030000) (P.payoutN W.r 0)
  have h3 := pcPassFam_eq k P W s .front 0 («over» unit (timesUp P.curve (timesUp (max W.G W.H + 38 * unit) (max W.G W.H + 38 * unit)))) 0 (P.payoutN W.r 0)
  simp only [pcPassFam] at h1 h2 h3
  have hWC : (mkWinCtx k P W s).WC = W.C := rfl
  have hWG : (mkWinCtx k P W s).WG = W.G := rfl
  have hWH : (mkWinCtx k P W s).WH = W.H := rfl
  rw [hWC, hWG, hWH]
  change (pcPassBase (mkWinCtx k P W s) («over» unit (max 6000000 (timesUp P.proper (W.C + 35 * unit)))) 0 (P.payoutN W.r 0) &&
          pcPassBase (mkWinCtx k P W s) 0 («over» unit 3030000) (P.payoutN W.r 0) &&
          pcPassFront (mkWinCtx k P W s) («over» unit (timesUp P.curve (timesUp (max W.G W.H + 38 * unit) (max W.G W.H + 38 * unit)))) 0 (P.payoutN W.r 0)) = _
  rw [h1, h2, h3]

private theorem pcAllowed_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (a : Axis) :
    pcAllowed (mkWinCtx k P W s) a = a.allowed W := by
  apply Bool.eq_iff_iff.mpr
  unfold pcAllowed Axis.allowed mkWinCtx
  cases a.family <;> simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, and_assoc]

private theorem pcAxisPasses_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (a : Axis) :
    pcAxisPasses (mkWinCtx k P W s) a = a.passes k s P W := by
  unfold pcAxisPasses Axis.passes
  rw [pcAllowed_eq]
  cases ha : a.allowed W
  · simp [pcIf_false]
  · simp only [Bool.not_true, Bool.false_or, pcIf_true]
    have hq :
      (pcIf (Nat.beq a.z 0) (pcPayout (mkWinCtx k P W s) 0)
        (let tang := pcTimes a.root (mkWinCtx k P W s).r
         let tk := a.tick
         let inc :=
           pcIf (Nat.ble (Nat.mul a.z (mkWinCtx k P W s).PC2) (mkWinCtx k P W s).r2lim &&
                 Nat.ble (Nat.mul tk (mkWinCtx k P W s).r) (mkWinCtx k P W s).PC)
             (pcMax tang (Nat.add (mkWinCtx k P W s).baseInc (pcTimes a.z (Nat.sub (mkWinCtx k P W s).PC (Nat.mul tk (mkWinCtx k P W s).r)))))
             tang
         pcPayout (mkWinCtx k P W s) (pcTimes (mkWinCtx k P W s).Paxis (Nat.sub inc (mkWinCtx k P W s).allowR))))
      = P.payoutN W.r (a.rate P W.r) := by
      unfold Axis.rate Axis.income
      by_cases hz : a.z = 0
      · simp [hz, pcIf_true, pcPayout_eq]
      · rw [pcBeq_false hz, pcIf_false, if_neg hz]
        dsimp only
        rw [pcPayout_eq, pcTimes_eq, pcSub_eq]
        have hPaxis : (mkWinCtx k P W s).Paxis = P.axis := rfl
        have hallowR : (mkWinCtx k P W s).allowR = timesUp (P.allowanceN W.r) W.r := rfl
        have hr : (mkWinCtx k P W s).r = W.r := rfl
        have hPC : (mkWinCtx k P W s).PC = P.C := rfl
        have hPC2 : (mkWinCtx k P W s).PC2 = P.C * P.C := rfl
        have hr2 : (mkWinCtx k P W s).r2lim = 52152 * (W.r * W.r) * unit := rfl
        have hbi : (mkWinCtx k P W s).baseInc = «over» (times (52152 * W.r) W.r) P.C := rfl
        rw [hPaxis, hallowR, hr, hPC, hPC2, hr2, hbi]
        congr 1; congr 1; congr 1
        simp only [pcMax_eq, pcTimes_eq, pcAdd_eq, pcSub_eq, pcMul_eq]
        have hcond :
          (Nat.ble (a.z * (P.C * P.C)) (52152 * (W.r * W.r) * unit) &&
           Nat.ble (a.tick * W.r) P.C) = true ↔
          (a.z * P.C ^ 2 ≤ 52152 * W.r ^ 2 * unit ∧ a.tick * W.r ≤ P.C) := by
          simp only [Bool.and_eq_true, Nat.ble_eq, sq]
        by_cases hc : a.z * P.C ^ 2 ≤ 52152 * W.r ^ 2 * unit ∧ a.tick * W.r ≤ P.C
        · rw [hcond.mpr hc, pcIf_true, if_pos hc]
        · have hcf : (Nat.ble (a.z * (P.C * P.C)) (52152 * (W.r * W.r) * unit) && Nat.ble (a.tick * W.r) P.C) = false :=
            Bool.eq_false_iff.mpr (mt hcond.mp hc)
          rw [hcf, pcIf_false, if_neg hc]
    rw [hq]
    have hi : ∀ g m, pcIndiv (mkWinCtx k P W s).k500 (P.payoutN W.r (a.rate P W.r)) g m =
        individual k (P.payoutN W.r (a.rate P W.r)) g m := by
      intro g m
      unfold pcIndiv individual mkWinCtx
      rw [pcMax_eq, pcOver_eq, pcTimes_eq]
    have hPs : (mkWinCtx k P W s).Ps = P.s := rfl
    rw [hi, hi, hi, hPs, pcTimes_eq, pcMax_eq, pcPassFam_eq]

private theorem pcAxesLoop_sound (k : ℕ) (P : Phase) (W : Window) (s : Score) (D : Catalog) :
    ∀ n i, pcAxesLoop (mkWinCtx k P W s) D n i = true →
      ∀ j, i ≤ j → j < i + n → (D.item j).passes k s P W = true := by
  intro n
  induction n with
  | zero => intro i _ j h1 h2; omega
  | succ n ih =>
    intro i h j h1 h2
    dsimp only [pcAxesLoop] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact (pcAxisPasses_eq k P W s (D.item i)).symm.trans h.1
    · rw [pcAdd_eq] at h
      exact ih (i + 1) h.2 j hlt (by omega)

private theorem pcStepCheck_eq (k : ℕ) (P : Phase) (W : Window) (s : Score) (l : ℕ) (a : Step) :
    pcStepCheck (mkWinCtx k P W s) l a.g a.v a.y = a.check s P W l := by
  unfold pcStepCheck Step.check Score.low Score.high
  dsimp only
  have hPL0 : (mkWinCtx k P W s).PL0 = P.L₀ := rfl
  have hPL2 : (mkWinCtx k P W s).PL2 = P.L₂ := rfl
  have hPs : (mkWinCtx k P W s).Ps = P.s := rfl
  have hWC : (mkWinCtx k P W s).WC = W.C := rfl
  have hWg : (mkWinCtx k P W s).Wg = W.g := rfl
  have hWh : (mkWinCtx k P W s).Wh = W.h := rfl
  have hWG : (mkWinCtx k P W s).WG = W.G := rfl
  have hWH : (mkWinCtx k P W s).WH = W.H := rfl
  have htwoH : (mkWinCtx k P W s).twoH = 2 * W.H := rfl
  have htwoR : (mkWinCtx k P W s).twoR = 2 * W.r := rfl
  have hinvB : (mkWinCtx k P W s).invBase = overUp (2 * unit) W.r := rfl
  have hld : pcMax 1000000000 (pcTimesUp 610000000 a.g) = lowDegreeN a.g := by
    unfold lowDegreeN unit; rw [pcMax_eq, pcTimesUp_eq]
  rw [hld, hPL0, hPL2, hPs, hWC, hWg, hWh, hWG, hWH, htwoH, htwoR, hinvB]
  have huL : pcOver (Nat.mul 6813 (pcRecip (Nat.mul P.L₀ (lowDegreeN a.g)))) (lowDegreeN a.g) = P.lowRateN a.g := by
    unfold Phase.lowRateN; rw [pcOver_eq, pcRecip_eq, pcMul_eq, pcMul_eq]
  rw [huL, pcProjC_eq, pcTimes_eq, pcMin_eq, pcDirectBase_eq, pcDirectWeak_eq, pcDirectFront_eq]
  have h1 : pcIf (Nat.ble l W.g) (s.direct P .weak l (P.lowRateN a.g) (min W.C W.h) 25100000000 0 (P.projectN W (lowDegreeN a.g) W.C)) true =
      (if l ≤ W.g then s.direct P .weak l (P.lowRateN a.g) (min W.C W.h) (251 * unit) 0 (P.projectN W (lowDegreeN a.g) W.C) else true) := by
    by_cases h : l ≤ W.g
    · rw [Nat.ble_eq.mpr h, pcIf_true, if_pos h]; rfl
    · rw [pcBle_false h, pcIf_false, if_neg h]
  have h2 : pcIf (Nat.ble l (2 * W.H)) (s.direct P .front l (P.lowRateN a.g) W.H 25100000000 0 (P.projectN W (lowDegreeN a.g) W.C)) true =
      (if l ≤ 2 * W.H then s.direct P .front l (P.lowRateN a.g) W.H (251 * unit) 0 (P.projectN W (lowDegreeN a.g) W.C) else true) := by
    by_cases h : l ≤ 2 * W.H
    · rw [Nat.ble_eq.mpr h, pcIf_true, if_pos h]; rfl
    · rw [pcBle_false h, pcIf_false, if_neg h]
  rw [h1, h2]
  congr 1
  by_cases hcond : l ≤ W.G ∧ l ≤ 2 * W.H
  · have hcb : (Nat.ble l W.G && Nat.ble l (2 * W.H)) = true := by
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hcond
    rw [hcb, pcIf_true, if_pos hcond]
    have hrg : pcRecip (Nat.mul P.L₂ a.g) = P.recN a.g := by
      unfold Phase.recN; rw [pcRecip_eq, pcMul_eq]
    have hlarge : Nat.ble (Nat.mul (Nat.add 100000000 (pcTimesUp 119700000 a.g)) 100000000) (Nat.mul a.v a.v) = a.large := by
      apply Bool.eq_iff_iff.mpr
      unfold Step.large unit
      rw [pcTimesUp_eq, pcAdd_eq, pcMul_eq, pcMul_eq, Nat.ble_eq, decide_eq_true_eq, sq]
    have hroot :
      pcIf (Nat.beq (P.recN a.g) 0) true
         (Nat.ble (Nat.mul (Nat.mul (Nat.mul (pcOverUp (pcTimesUp (pcTimesUp a.g a.g) (Nat.sub W.H (Nat.div l 2))) (P.recN a.g))
           (pcOverUp (pcTimesUp (pcTimesUp a.g a.g) (Nat.sub W.H (Nat.div l 2))) (P.recN a.g)))
           (pcOverUp (pcTimesUp (pcTimesUp a.g a.g) (Nat.sub W.H (Nat.div l 2))) (P.recN a.g))) 100000000)
           (Nat.mul (Nat.mul a.y a.y) (Nat.mul a.y a.y))) =
      a.root P (W.H - l / 2) := by
      apply Bool.eq_iff_iff.mpr
      unfold Step.root Phase.argument unit
      by_cases h0 : P.recN a.g = 0
      · simp [h0, pcIf_true]
      · rw [pcBeq_false h0, pcIf_false]
        simp only [pcOverUp_eq, pcTimesUp_eq, pcSub_eq, pcDiv_eq, pcMul_eq,
          Nat.ble_eq, decide_eq_true_eq, h0, false_or]
        have hp3 : ∀ x : ℕ, x ^ 3 = x * x * x := fun x => by ring
        have hp4 : ∀ x : ℕ, x ^ 4 = (x * x) * (x * x) := fun x => by ring
        rw [hp3, hp4]
    have htop :
      pcIf (Nat.beq (P.recN a.g) 0) 25100000000
         (pcMin 25100000000 (Nat.add (pcTimesUp 649064 (pcTimesUp a.g (Nat.sub W.H (Nat.div l 2)))) (pcTimesUp 167182 a.y))) =
      a.top P (W.H - l / 2) := by
      unfold Step.top unit
      by_cases h0 : P.recN a.g = 0
      · rw [Nat.beq_eq.mpr h0, pcIf_true, if_pos h0]
      · rw [pcBeq_false h0, pcIf_false, if_neg h0, pcMin_eq, pcAdd_eq, pcTimesUp_eq, pcTimesUp_eq, pcTimesUp_eq, pcSub_eq, pcDiv_eq]
    have hjd : pcTimesUp 364500000 a.g = jetDegreeN a.g := rfl
    have huP : pcOver (Nat.mul 37247 (P.recN a.g))
        (pcMax (pcTimesUp 3720000000 a.g) (Nat.add (pcTimesUp 1330000000 (pcTimesUp a.g a.g)) 200000000)) =
        P.properRateN a.g := by
      unfold Phase.properRateN areaCostN Phase.recN unit
      rw [pcOver_eq, pcMul_eq, pcMax_eq, pcAdd_eq, pcTimesUp_eq, pcTimesUp_eq, pcTimesUp_eq]
    have hinv : pcMax (jetDegreeN a.g) (pcMax (overUp (2 * unit) W.r)
        (Nat.add (pcTimesUp 182300000 a.g) (pcOverUp (Nat.add 100000000 a.v) (2 * W.r)))) =
        invDegreeN a.g W.r a.v := by
      unfold invDegreeN unit
      rw [pcMax_eq, pcMax_eq, pcAdd_eq, pcAdd_eq, pcTimesUp_eq, pcOverUp_eq]
    have hgc : pcOver 100000000
        (Nat.add (Nat.add (pcTimesUp 216123 (pcTimesUp a.g a.g))
          (pcTimesUp 4387 (pcTimesUp (Nat.sub W.H (Nat.div l 2)) (Nat.sub W.H (Nat.div l 2)))))
          (pcTimesUp 359 (pcTimesUp a.g (Nat.sub W.H (Nat.div l 2))))) =
        «over» unit (graphCostN a.g (W.H - l / 2)) := by
      unfold graphCostN unit
      rw [pcOver_eq, pcAdd_eq, pcAdd_eq, pcSub_eq, pcDiv_eq,
        pcTimesUp_eq, pcTimesUp_eq, pcTimesUp_eq, pcTimesUp_eq, pcTimesUp_eq, pcTimesUp_eq]
    rw [hrg, hlarge, hroot, hjd, huP, htop, pcProjH_eq, pcTimes_eq, pcDirectFull_eq, hinv,
      pcProjH_eq, pcTimes_eq, hgc, pcDirectFull_eq, pcDirectFullZero_eq (b := W.H)]
    have h251 : (25100000000 : ℕ) = 251 * unit := rfl
    rw [h251]
    simp only [Bool.and_assoc]
  · have hcb : (Nat.ble l W.G && Nat.ble l (2 * W.H)) = false := by
      by_cases h1' : l ≤ W.G
      · have h2' : ¬ l ≤ 2 * W.H := fun h2' => hcond ⟨h1', h2'⟩
        rw [Nat.ble_eq.mpr h1', pcBle_false h2']; rfl
      · rw [pcBle_false h1']; rfl
    rw [hcb, pcIf_false, if_neg hcond]

private theorem pcStripLoop_sound (k : ℕ) (P : Phase) (W : Window) (s : Score) (S : Strip) :
    ∀ n i, pcStripLoop (mkWinCtx k P W s) S n i (S.left i) = true →
      ∀ j, i ≤ j → j < i + n → (S.step j).check s P W (S.left j) = true := by
  intro n
  induction n with
  | zero => intro i _ j h1 h2; omega
  | succ n ih =>
    intro i h j h1 h2
    dsimp only [pcStripLoop] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact (pcStepCheck_eq k P W s (S.left i) (S.step i)).symm.trans h.1
    · rw [pcAdd_eq] at h
      have hl : S.left (i + 1) = (S.step i).g := by unfold Strip.left; simp
      rw [← hl] at h
      exact ih (i + 1) h.2 j hlt (by omega)

private theorem pcWinCheck_sound {A : Plan} {k : ℕ} {P : Phase} {p : Parameters} {D : Catalog} {i : ℕ}
    (h : pcWinCheck A P p D (Nat.mul k 500000) (Nat.mul P.C P.C)
      (Nat.div (Nat.add (Nat.mul 100 P.C) 100) 101)
      (Nat.ble P.C 2000000000) (Nat.ble P.L 51786 && Nat.ble P.C 1800000000) i = true) :
    let W := A.atlas.window i
    let s := A.w.atTime p W.t
    (0 < W.C ∧ 0 < W.H) ∧ s.small P W = true ∧ D.axes k s P W = true ∧ (A.strip i).check s P W = true := by
  unfold pcWinCheck at h
  dsimp only at h
  set W := A.atlas.window i
  set s := A.w.atTime p W.t
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hWC, hWH⟩, h⟩ := h
  rw [Nat.ble_eq] at hWC hWH
  have hr : pcIf (Nat.ble W.l 820000) 0 (Nat.sub W.l 250000) = W.r := by
    unfold Window.r
    by_cases hl : W.l ≤ 820000
    · rw [Nat.ble_eq.mpr hl, pcIf_true, if_pos hl]
    · rw [pcBle_false hl, pcIf_false, if_neg hl]; rfl
  have heta :
    pcIf (Nat.ble W.r 1100000) (Nat.mul P.early W.r)
       (pcIf (Nat.ble 1175000 W.r) (Nat.mul P.late (Nat.add W.r 205000)) (Nat.mul P.late W.r)) = P.etaN W.r := by
    unfold Phase.etaN
    by_cases h1 : W.r ≤ 1100000
    · rw [Nat.ble_eq.mpr h1, pcIf_true, if_pos h1]; rfl
    · rw [pcBle_false h1, pcIf_false, if_neg h1]
      by_cases h2 : 1175000 ≤ W.r
      · rw [Nat.ble_eq.mpr h2, pcIf_true, if_pos h2]; rfl
      · rw [pcBle_false h2, pcIf_false, if_neg h2]; rfl
  have hcSz :
    pcIf (Nat.ble 4000000 W.r && Nat.ble P.C 2000000000)
      (Nat.div (Nat.add (Nat.mul 100 P.C) 100) 101) P.C =
    (if 4000000 ≤ W.r ∧ P.C ≤ 2000000000 then P.narrow else P.C) := by
    unfold Phase.narrow
    by_cases hc : 4000000 ≤ W.r ∧ P.C ≤ 2000000000
    · have hcb : (Nat.ble 4000000 W.r && Nat.ble P.C 2000000000) = true := by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hc
      rw [hcb, pcIf_true, if_pos hc]; rfl
    · have hcb : (Nat.ble 4000000 W.r && Nat.ble P.C 2000000000) = false := by
        by_cases h1 : 4000000 ≤ W.r
        · rw [Nat.ble_eq.mpr h1, pcBle_false (fun h2 => hc ⟨h1, h2⟩)]; rfl
        · rw [pcBle_false h1]; rfl
      rw [hcb, pcIf_false, if_neg hc]
  have hcart :
    pcOver (pcTimes (Nat.mul P.base W.r) (pcRecip (Nat.mul P.L (pcOverUp
      (pcIf (Nat.ble 4000000 W.r && Nat.ble P.C 2000000000)
        (Nat.div (Nat.add (Nat.mul 100 P.C) 100) 101) P.C) W.r))))
      (pcOverUp (pcIf (Nat.ble 4000000 W.r && Nat.ble P.C 2000000000)
        (Nat.div (Nat.add (Nat.mul 100 P.C) 100) 101) P.C) W.r) =
    P.cartN W.r := by
    rw [hcSz]; unfold Phase.cartN Phase.lineN
    rw [pcOver_eq, pcTimes_eq, pcRecip_eq, pcOverUp_eq, pcMul_eq, pcMul_eq]
  have hal :
    pcIf (Nat.ble P.L 51786 && Nat.ble P.C 1800000000)
      (pcMin P.loss (Nat.sub 1565000000 (Nat.mul 307 W.r))) P.loss =
    P.allowanceN W.r := by
    unfold Phase.allowanceN
    by_cases hc : P.L ≤ 51786 ∧ P.C ≤ 1800000000
    · have hcb : (Nat.ble P.L 51786 && Nat.ble P.C 1800000000) = true := by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact hc
      rw [hcb, pcIf_true, if_pos hc, pcMin_eq, pcSub_eq, pcMul_eq]
    · have hcb : (Nat.ble P.L 51786 && Nat.ble P.C 1800000000) = false := by
        by_cases h1 : P.L ≤ 51786
        · rw [Nat.ble_eq.mpr h1, pcBle_false (fun h2 => hc ⟨h1, h2⟩)]; rfl
        · rw [pcBle_false h1]; rfl
      rw [hcb, pcIf_false, if_neg hc]
  simp only [hr, heta, hcart, hal] at h
  have hctx :
    WinCtx.mk (Nat.mul k 500000) P.C (Nat.mul P.C P.C) P.L P.L₀ P.L₂ P.s P.axis
      W.r (Nat.mul P.base W.r) (P.etaN W.r) (P.cartN W.r)
      (pcTimesUp (P.allowanceN W.r) W.r)
      (Nat.mul (Nat.mul 52152 (Nat.mul W.r W.r)) 100000000)
      (pcOver (pcTimes (Nat.mul 52152 W.r) W.r) P.C)
      (pcOver (Nat.mul P.base W.r) (Nat.mul 8 W.C))
      (pcOver (Nat.mul P.base W.r) (Nat.mul 8 W.H))
      (Nat.mul 2 W.H) (Nat.mul 2 W.r) (pcOverUp 200000000 W.r)
      W.G W.H W.g W.h W.C s.X s.g s.H (Nat.add s.h s.H) s.J = mkWinCtx k P W s := rfl
  rw [hctx] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, pcMul_eq, pcSub_eq] at h
  obtain ⟨⟨hsm, hax⟩, ⟨⟨hsz, hcov⟩, hst⟩⟩ := h
  refine ⟨⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  · rwa [← pcSmall_eq k P W s]
  · exact allN_eq.mpr fun j hj => pcAxesLoop_sound k P W s D D.size 0 hax j (Nat.zero_le _) (by omega)
  · unfold Strip.check
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, hcov⟩, allN_eq.mpr fun j hj => ?_⟩
    exact pcStripLoop_sound k P W s (A.strip i) (A.strip i).size 0 hst j (Nat.zero_le _) (by omega)

private theorem pcWinLoop_sound (A : Plan) (k : ℕ) (P : Phase) (p : Parameters) (D : Catalog) :
    ∀ n i, pcWinLoop A P p D (Nat.mul k 500000) (Nat.mul P.C P.C)
      (Nat.div (Nat.add (Nat.mul 100 P.C) 100) 101)
      (Nat.ble P.C 2000000000) (Nat.ble P.L 51786 && Nat.ble P.C 1800000000) n i = true →
      ∀ j, i ≤ j → j < i + n →
        let W := A.atlas.window j
        let s := A.w.atTime p W.t
        (0 < W.C ∧ 0 < W.H) ∧ s.small P W = true ∧ D.axes k s P W = true ∧ (A.strip j).check s P W = true := by
  intro n
  induction n with
  | zero => intro i _ j h1 h2; omega
  | succ n ih =>
    intro i h j h1 h2
    dsimp only [pcWinLoop] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact pcWinCheck_sound h.1
    · rw [pcAdd_eq] at h
      exact ih (i + 1) h.2 j hlt (by omega)

theorem Plan.local_bound {k : ℕ} (hd : D.valid = true) (ha : A.check k P p D = true)
    {i : ℕ} (hi : i < A.atlas.size) (hw : (A.atlas.window i).Inside z)
    (hz : z.Basic) (hc : Local P D z) (hk : z.Q ≤ rat 200 k) :
    z.N ≤ A.w.charge p z := by
  unfold Plan.check pcCheck at ha
  rw [Bool.and_eq_true, Bool.and_eq_true] at ha
  obtain ⟨⟨hP, hF'⟩, ha⟩ := ha
  rw [Nat.ble_eq] at hP hF'
  rw [pcMul_eq] at hF'
  have hp : 0 < P.C := by omega
  have hF : A.w.free P = true := by
    unfold Weights.free unit
    exact decide_eq_true hF'
  obtain ⟨⟨hh, hj⟩, hs, hx, hl⟩ := pcWinLoop_sound A k P p D A.atlas.size 0 ha i (Nat.zero_le _) (by omega)
  cases hc with
  | free ht hf hq => exact Weights.free_sound hp hF ht hz hf hq
  | small hc hq => exact Score.small_sound hp hw hz hc hq hs
  | axis hc ha => exact Catalog.sound hp hd hw hc ha hk hx
  | linked hc hg ha => exact Strip.sound hp hw hc hh hj hg ha hl
theorem Plan.sound {k : ℕ} (hd : D.valid = true) (ha : A.check k P p D = true)
    (hc : A.fits b n = true) (hk : b.upper ≤ k) : Bound P p D b n := by
  obtain ⟨hc',hn⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨?_⟩
  intro ι I r hv hu ht hz hl
  apply ht.bound (Weights.check.sound hn)
  intro z h
  obtain ⟨i,hi,hw⟩ := Atlas.exists_window hc' hv hu hz h
  refine local_bound hd ha hi hw (hz z h) (hl z h) ?_
  have hq := Finset.single_le_sum (f:=fun j => (r j).Q)
    (fun j hj => (hz j hj).charge) h
  exact hq.trans (ht.Q.trans ((rat_le (by decide : 0 < 200)).mpr hk))
end Iris71.Dual
end

/- IrisDualSource -/
section
namespace Iris71.Dual
open Certificate Finset
structure Sources (κ : Type*) {ι : Type*} (p : Parameters) (P : Phase) (D : Catalog)
    (I : Finset ι) (r : ι → Entry) (L : Layers (val p.mass)) (Q : ℚ) : Prop where
  basic : ∀ i ∈ I, (r i).Basic
  localBound : ∀ i ∈ I, Local P D (r i)
  total : (∑ i ∈ I, (r i).Q) ≤ Q
  pressure : Pressure L (val 250000) (val p.gap) (val 205000) Q
  sG : Motion.Source κ p.G L I (fun i => (r i).sG) (fun i => (r i).t) (fun i => (r i).N)
  sH : Motion.Source κ p.H L I (fun i => (r i).sH) (fun i => (r i).t) (fun i => (r i).N)
  sJ : Motion.Source κ p.H L I (fun i => (r i).sJ) (fun i => (r i).t) (fun i => (r i).N)
  g : Motion.Source κ p.g L I (fun i => (r i).g) (fun i => (r i).t) (fun i => (r i).N)
  h : Motion.Source κ p.h L I (fun i => (r i).h) (fun i => (r i).t) (fun i => (r i).N)
  H : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).H) (fun i => (r i).t)
  J : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).J) (fun i => (r i).t)
universe u v
variable {κ : Type v} {ι : Type u} {p : Parameters} {P : Phase} {D : Catalog} {I : Finset ι}
variable {r : ι → Entry} {L : Layers (val p.mass)} {Q : ℚ} {b : Bin} {n : ℕ}
theorem Sources.mass (h : Sources κ p P D I r L Q) {f : ι → ℚ} (hf : ∀ i ∈ I, 0 ≤ f i) :
    Mass I f (fun i => (r i).t) (val 250000) (val 5310000) :=
  ⟨hf,fun i hi => (h.basic i hi).time,fun i hi => (h.basic i hi).endTime⟩
theorem Sources.sum_bound (h : Sources κ p P D I r L Q)
    (hs : b.Selected L Q) (hv : Bin.Valid.{u,v,u,v,u,v,u,v,u} b p) (hd : Bound.{u} P p D b n) :
    (∑ i ∈ I, (r i).N) ≤ val n := by
  have g := hv.weakG hs.2 h.g (h.mass h.g.nonneg)
  have h' := hv.weakH hs.2 h.h (h.mass h.h.nonneg)
  have H := hv.coarse hs.2 h.H (h.mass h.H.nonneg)
  have J := hv.coarse hs.2 h.J (h.mass h.J.nonneg)
  apply hd.result hv.grid _ _ h.basic h.localBound
  · exact ⟨hv.strongG hs.2 h.sG,hv.strongH hs.2 h.sH,hv.strongH hs.2 h.sJ,
      g.pref,h'.pref,H.pref,J.pref⟩
  · exact ⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
      ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual
end

/- IrisConfig -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def cfg880G : Motion :=
  ⟨3, (15803 / 1000), (92151602049024 / 682029720077824), (88024 / 21672), (355535099409357 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates880G : Rates := ⟨1000000000000000000000, 4061646363971945367294, 2135202798808468712164, 2279444020102021958949, 2228967857251052743192, 1067553874214686212255, 194109345346224428379, 411026859625231792781⟩
theorem valid880G : rates880G.Valid cfg880G := by
  constructor <;> norm_num [rates880G, cfg880G, rat]
def cfg880H : Motion :=
  ⟨4, (15803 / 1000), (92151602049024 / 682029720077824), (88024 / 28896), (474046799212476 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates880H : Rates := ⟨1000000000000000000000, 3046234772978959025470, 2135202798808468712164, 2279444020102021958949, 1253794419703717168046, 1067553874214686212255, 258812460461632571172, 964639494536664273485⟩
theorem valid880H : rates880H.Valid cfg880H := by
  constructor <;> norm_num [rates880H, cfg880H, rat]
def cfg880g : Motion :=
  ⟨3, (15803 / 1000), (92151602049024 / 682029720077824), (95307986 / 24914673), (355535099409357 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates880g : Rates := ⟨1000000000000000000000, 3825375753476676173915, 2135202798808468712164, 2279444020102021958949, 1977187206247680438441, 1067553874214686212255, 194109345346224428379, 411026859625231792781⟩
theorem valid880g : rates880g.Valid cfg880g := by
  constructor <;> norm_num [rates880g, cfg880g, rat]
def cfg880h : Motion :=
  ⟨4, (15803 / 1000), (92151602049024 / 682029720077824), (23087077759 / 7830325800), (474046799212476 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates880h : Rates := ⟨1000000000000000000000, 2948418539494231517161, 2135202798808468712164, 2279444020102021958949, 1174567166823450313580, 1067553874214686212255, 258812460461632571172, 964639494536664273485⟩
theorem valid880h : rates880h.Valid cfg880h := by
  constructor <;> norm_num [rates880h, cfg880h, rat]
def cfg1080G : Motion :=
  ⟨3, (404 / 27), (92151602049024 / 682029720077824), (88024 / 21672), (2693087907104 / 1332089297027), 11,
    (1541308001784 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates1080G : Rates := ⟨1000000000000000000000, 4061646363971945367294, 2021702233562360076296, 2166492579202104697145, 2228967857251052743192, 1071618037135278514589, 183791112142032734209, 918769384299768172090⟩
theorem valid1080G : rates1080G.Valid cfg1080G := by
  constructor <;> norm_num [rates1080G, cfg1080G, rat]
def cfg1080H : Motion :=
  ⟨4, (404 / 27), (92151602049024 / 682029720077824), (88024 / 28896), (10772351628416 / 3996267891081), 11,
    (1541308001784 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates1080H : Rates := ⟨1000000000000000000000, 3046234772978959025470, 2021702233562360076296, 2166492579202104697145, 1253794419703717168046, 1071618037135278514589, 245054816189376978945, 1222794468964840214463⟩
theorem valid1080H : rates1080H.Valid cfg1080H := by
  constructor <;> norm_num [rates1080H, cfg1080H, rat]
def cfg1080g : Motion :=
  ⟨3, (404 / 27), (92151602049024 / 682029720077824), (95307986 / 24914673), (2693087907104 / 1332089297027), 11,
    (1541308001784 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates1080g : Rates := ⟨1000000000000000000000, 3825375753476676173915, 2021702233562360076296, 2166492579202104697145, 1977187206247680438441, 1071618037135278514589, 183791112142032734209, 918769384299768172090⟩
theorem valid1080g : rates1080g.Valid cfg1080g := by
  constructor <;> norm_num [rates1080g, cfg1080g, rat]
def cfg1080h : Motion :=
  ⟨4, (404 / 27), (92151602049024 / 682029720077824), (23087077759 / 7830325800), (10772351628416 / 3996267891081), 11,
    (1541308001784 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates1080h : Rates := ⟨1000000000000000000000, 2948418539494231517161, 2021702233562360076296, 2166492579202104697145, 1174567166823450313580, 1071618037135278514589, 245054816189376978945, 1222794468964840214463⟩
theorem valid1080h : rates1080h.Valid cfg1080h := by
  constructor <;> norm_num [rates1080h, cfg1080h, rat]
end Iris71.Certificate.Data
end
