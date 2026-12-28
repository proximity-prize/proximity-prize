import ProximityPrize.SubmissionLower.Sky032
import ProximityPrize.SubmissionLower.Sky046
import ProximityPrize.SubmissionLower.RevisedMoves
import ProximityPrize.SubmissionLower.Sky049
import ProximityPrize.SubmissionLower.Frost093
import ProximityPrize.SubmissionLower.RevisedRegister
import ProximityPrize.SubmissionLower.RevisedPrincipal
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedCount
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static72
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
abbrev T7000 : ℕ := 178353
def Cstat (k : ℕ) : ℕ :=
  max (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k))
theorem Cstat_upper {k : ℕ} (hk : k ≤ 136531) : Cstat k ≤ 547086 := by
  unfold Cstat
  apply max_le
  · omega
  have hd : 0 < T7000 - k := by unfold T7000;omega
  have hh := (Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
      547085*(T7000-k) by unfold T7000 n7000;omega)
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
    (F : Decode M Γ) (hlo : 970 ≤ M.overhead) (hhi : M.overhead ≤ 5460)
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
    (F : Decode M Γ) (hlo : 970 ≤ M.overhead) (hhi : M.overhead ≤ 5460)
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
end Atlas71.Static72
end

/- AtlasStaticLower71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static72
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
    (F : Decode M Γ) (hlo : 970 ≤ M.overhead) (hhi : M.overhead ≤ 5460)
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
    (F : Decode M Γ) (hlo : 970 ≤ M.overhead) (hhi : M.overhead ≤ 5460)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ 547086 * (d0 : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hC_le_cp : (Cstat k : ℚ) ≤ 547086 := by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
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
      _ ≤ (547086 : ℚ) * (d0 : ℚ) ^ 2 :=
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
end Atlas71.Static72
end
end AgMerge_RevisedCount

section AgMerge_RevisedPlane
set_option autoImplicit false
/- AtlasStaticPlane71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4 Support4Cap)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open Atlas71.Static72
variable {Q : Poly4} {H₀ : Flow.Raw}
structure Span72 (h : ℕ) : Prop where
  low : 970 ≤ h
  high : h ≤ 5460
theorem packet72 (pk : Ruling.Tuned.Agreement g w₀ Γ h) :
    ∃ M : Data71, ∃ D : Decode M Γ, M.overhead = h ∧ D.scalar = g := by
  obtain ⟨r,B,V,F,a,hC,hR,he⟩ := pk
  have hd : ∀ z ∈ Γ, (g z).natDegree ≤ 131071 + h := by
    intro z hz
    have hb := hC.degree z hz
    omega
  exact ⟨⟨h,r⟩,⟨g,hC.inj,hd,hR⟩,rfl,rfl⟩
theorem eval_static72 (M : Data71) (D : Decode M Γ) (hd : D.scalar = g)
    (w₀ z : K) (hs : ∀ m ∈ Q.support, m 3 = 0) :
    eval (staticJetPoint M D z) Q = eval (physicalPoint g w₀ z) (rename Fin.castSucc Q) := by
  rw [eval_four,MvPolynomial.eval_eq',MvPolynomial.eval_eq',←hd]
  refine sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · rfl
  change _ ^ m 3 = _ ^ m 3
  rw [hs m hm,pow_zero,pow_zero]
theorem static_plane_count72 (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) (hs : Γ' ⊆ Γ)
    (hn : F ≠ 0) (hw : degreeOf 2 F = 0) (hf : Fixed F) (hd : planeX F < p7000)
    (hz : ∀ z ∈ Γ', aeval (point g w₀ z) F = 0) :
    (Γ'.card:ℚ) ≤ 547086*(planeX F:ℚ)^2 := by
  obtain ⟨H,q⟩ := Flow.choose_lift hn
  obtain ⟨Q,hQ⟩ := q.four hf.2
  have he : Q ≠ 0 := by intro hh;rw [hh,map_zero] at hQ;exact q.live hQ.symm
  have hc := q.fourCap hQ le_rfl hw hf.1
  obtain ⟨M,D,hm,hD⟩ := packet72 pk
  apply static_lower_count M D (hm.symm ▸ ht.low) (hm.symm ▸ ht.high) hd he hc hs
  intro z h'
  rw [eval_static72 M D hD w₀ z (Koala7000.StaticDiff.isZFree_of_hasCap4 hc),hQ]
  exact q.zeros _ _ _ (hz z h')
end Iris71.Geo
end
end
end AgMerge_RevisedPlane

section AgMerge_RevisedGuide
set_option autoImplicit false
/- IrisRulingBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable {P J : Ideal (MvPolynomial σ Ω)} {B U : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {d w n h : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
variable {x : K → σ → Ω} {t u : Finset K} {s : K} {g : Decoders}
def Coverage (P : Ideal A) (E : (Fin 3 ⊕ ι) ≃ σ) (d w : ℕ) (a : ι → ℕ) : Prop :=
  ∀ i : σ, MvPolynomial.X i ∈ tile E d w a 2 ∨ ∃ c : Ω, MvPolynomial.X i - C c ∈ P
theorem Coverage.ladder (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136531, G l ∈ tile E d w a (5+l)) :
    Ladder P (tile E d w a 2) B G := by
  refine ⟨box_good ..,?_⟩
  intro J hp hj hd
  by_contra! h'
  have h : ∀ i : σ, ∃ c : Ω, MvPolynomial.X i - C c ∈ J := by
    intro i
    rcases q i with h|⟨c,hc⟩
    · by_contra! hn
      exact h' _ hn (fits_box hw h hB hG)
    · exact ⟨c,hj hc⟩
  choose b hb using h
  have hf : zeroLocus Ω J ⊆ {b} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    ext i
    have hu := hy _ (hb i)
    rw [map_sub,aeval_X,aeval_C] at hu
    exact sub_eq_zero.mp hu
  exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
    ((Set.finite_singleton _).subset hf))
theorem Coverage.price (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136531, G l ∈ tile E d w a (5+l))
    (hg : Agreement g s t h) (hd : h ≤ 5460) (hs : u ⊆ t)
    (hc : Reads x g u B G 136531) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65675^n * mixed J (List.replicate n (tile E d w a 2)) :=
  (q.ladder hw hB hG).total hg hd hs hc hb hi hp hle hdim hon
theorem Coverage.of_coordinates (hw : 1 ≤ w) (hd : 1 ≤ d)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, MvPolynomial.X (seedSlot E i) - C c ∈ P) :
    Coverage P E d w a := by
  intro i
  obtain ⟨i,rfl⟩ := E.surjective i
  rcases i with i|i
  · left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inl.injEq,reduceCtorEq,ite_false]
    fin_cases i <;> norm_num <;> omega
  · rcases ha i with h|h
    case inr => exact Or.inr h
    left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inr.injEq,reduceCtorEq,ite_false]
    refine ⟨by omega,by omega,?_⟩
    intro j
    split_ifs with h'
    · subst j;omega
    · omega
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingMotor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
namespace Motor
variable {M : Motor} {i : ℕ} {y : Polynomial L}
theorem succ_ne72 (h : i+1 ≤ 136531) : (↑(i+1:ℕ):BaseField) ≠ 0 := by
  have hn := nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
  intro he
  apply hn
  rw [←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct72 {x : Fin 5 → BaseField} (hx : x 0 = ι y) (hM : M.Regular)
    (he : M.Exact x) (hb : eval x M.B ≠ 0) (hi : i ≤ 136531) :
    eval x (M.num i) = eval x M.B ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x M.loss = dX (eval x M.B) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,←show M.turn M.B = _ from hM,he]
  induction i with
  | zero => rw [num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,hasse_step]
    apply mul_left_cancel₀ (succ_ne72 hi)
    rw [←mul_assoc,mul_inv_cancel₀ (succ_ne72 hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Motor
end Iris71.Geo.Ruling
end
end

/- IrisRulingImplicit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
variable {g : Decoders} {s z : K} {Γ : Finset K} {H : Raw}
theorem Motor.sample72 (M : Motor) (hm : M.Regular)
    (he : M.Exact (physicalPoint g s z))
    (hb : eval (point g s z) (includeRaw M.B) ≠ 0) {i : ℕ} (hi : i ≤ 136531) :
    eval (point g s z) (includeRaw (M.num i)) = eval (point g s z) (includeRaw M.B) ^ i *
      embed (Polynomial.hasseDeriv i (g z)) := by
  rw [←aeval_eq_eval,raw_eval] at hb
  rw [←aeval_eq_eval,raw_eval,raw_eval]
  have hn : eval (physicalPoint g s z) M.B ≠ 0 := fun h => hb (by rw [h,map_zero])
  rw [M.correct72 (y:=liftPoly (g z)) rfl hm he hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
theorem implicit_reads72 (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0) :
    Tuned.Reads (point g s) g Γ (includeRaw (implicitMotor H).B)
      (fun i => includeRaw ((implicitMotor H).num i)) 136531 := by
  intro z hm i hi
  refine Motor.sample72 _ (implicit_regular _) ?_ (hb z hm) hi
  apply implicit_exact (y:=liftPoly (g z)) (c:=algebraMap K L (z-s)) (n:=p7000)
  have he := hz z hm
  rw [raw_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
  exact he
end Iris71.Geo.Ruling
end
end

/- IrisRulingJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w n h : ℕ} {M : Motor}
variable {J : Ideal JetRing} {g : Decoders} {s : K} {t Γ : Finset K} {F : R}
theorem jets_inj (hg : Agreement g s t h) (hs : Γ ⊆ t) : Set.InjOn (jets g s) ↑Γ := by
  obtain ⟨r,B,V,F,a,q,_⟩ := hg
  intro x hx y hy he
  apply q.inj (hs hx) (hs hy)
  exact embed_injective (congrFun he 0)
theorem jet_price (q : Speed M d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Agreement g s t h) (hh : h ≤ 5460) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hc : Reads (point g s) g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136531)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw M.B) ≠ 0) :
    (Γ.card:ℚ) ≤ 65675^n * mixed J (List.replicate n (tile threeSlots d w (fun _ => 0) 2)) := by
  obtain ⟨A,hA,ha⟩ := pull_jet q.tile_B
  choose G hG hg' using fun i => pull_jet (q.tile_G i)
  have he : Coverage J threeSlots d w (fun _ => 0) :=
    Coverage.of_coordinates q.positive (q.positive.trans q.range) (fun i => Fin.elim0 i)
  refine he.price q.range hA (fun i _ => hG i) hg hh hs ?_ ?_
    (jets_inj hg hs) hp le_rfl hn hon
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact hb z hz
theorem static_price (hw : 1 ≤ w) (hd : w ≤ d)
    (hF : includeRaw H ∈ boxSpace slots Ω d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Agreement g s t h) (hh : h ≤ 5460) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65675^n *
      mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _ => 0) 2)) := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hq := implicit_speed (bound_raw.mpr hF) hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  exact jet_price hq hp hn hg hh hs hon (implicit_reads72 hz he) he
theorem jet_mass (hw : 1 ≤ w) (hd : w ≤ d) (hF : Bound H d w ![0,0])
    (hp : J.IsPrime) (hn : dim J = 1) (hg : Agreement g s t h) (hh : h ≤ 5460) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    mass (jets g s) Γ 1 J ≤ 65675 * mixed J [stage d w] := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hc := implicit_reads72 hz he
  have hq := implicit_speed hF hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  obtain ⟨A,hA,ha⟩ := pull_jet hq.tile_B
  choose G hG hg' using fun i => pull_jet (hq.tile_G i)
  have hh' : Coverage J threeSlots (2*d) (2*w) (fun _ => 0) :=
    Coverage.of_coordinates hq.positive (hq.positive.trans hq.range) (fun i => Fin.elim0 i)
  have hu := hh'.ladder hq.range hA (fun i _ => hG i)
  rw [←pow_one (65675:ℚ)]
  refine hu.mass_bound hg hh hs ?_ ?_ (jets_inj hg hs) hp le_rfl hn
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact he z hz
end Iris71.Geo.Ruling.Tuned
end
end
/- IrisRulingVisible -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {d w h : ℕ} {J : Ideal JetRing}
variable {g : Decoders} {s : K} {t Γ : Finset K} {f : JetRing}
theorem first_partial (hf : f ∈ J) {y : Fin 3 → Ω} (hy : y ∈ zeroLocus Ω J)
    (hv : visible f y) : ∃ i, partials f i ∈ J ∧ partials f (i+1) ∉ J := by
  by_contra! hn
  have he (i : ℕ) : partials f i ∈ J := by
    induction i with
    | zero => exact hf
    | succ i ih => exact hn i ih
  obtain ⟨i,hi⟩ := hv
  exact hi (hy _ (he i))
theorem visible_curve (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 1) (hm : f ∈ J)
    (hg : Agreement g s t h) (hh : h ≤ 5460) (hs : Γ ⊆ t)
    (hv : ∀ z ∈ Γ, visible f (jets g s z)) :
    mass (jets g s) Γ 1 J ≤ 65676 * mixed J [stage d w] := by
  let U := Γ.filter fun z => jets g s z ∈ zeroLocus Ω J
  have hu : U ⊆ Γ := filter_subset _ _
  have hu' (z : K) (hz : z ∈ U) : jets g s z ∈ zeroLocus Ω J := (mem_filter.mp hz).2
  rw [mass_filter]
  change mass _ U _ _ ≤ _
  have hd' : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,mass,sum_empty]
    exact mul_nonneg (by norm_num) (mixed_nonneg hd' hn.le)
  obtain ⟨i,hi,hi'⟩ := first_partial hm (hu' z hz) (hv z (hu hz))
  let p z := aeval (jets g s z) (partials f (i+1)) = 0
  let V := U.filter p
  let W := U.filter fun z => ¬p z
  have h₀ : V ⊆ U := filter_subset _ _
  have h₁ : W ⊆ U := filter_subset _ _
  have h₂ : mass (jets g s) V 1 J ≤ mixed J [stage d w] :=
    mass_curve hp hn (jets_inj hg (h₀.trans (hu.trans hs))) (stage_good d w)
      (partials_mem hf hq (i+1)) hi' (fun _ hz => (mem_filter.mp hz).2)
  obtain ⟨F,hF,hb⟩ := partials_raw hf hq i
  have h₃ : mass (jets g s) W 1 J ≤ 65675 * mixed J [stage d w] := by
    refine jet_mass hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
    · intro z hz
      rw [hF,partials_eval];exact hu' z (h₁ hz) _ hi
    intro z hz
    rw [hF,partials_from,partials_eval];exact (mem_filter.mp hz).2
  rw [mass_subdivide J _ U 1 p]
  change mass (jets g s) V 1 J + mass (jets g s) W 1 J ≤ _
  linarith only [h₂,h₃]
theorem visible_singular (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2) (hm : f ∈ J)
    (hu : pderiv 2 f ∉ J) (hg : Agreement g s t h) (hh : h ≤ 5460) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hv : ∀ z ∈ Γ, visible f (jets g s z))
    (he : ∀ z ∈ Γ, aeval (jets g s z) (pderiv 2 f) = 0) :
    (Γ.card:ℚ) ≤ 65676 / 4 * mixed J [stage d w,stage d w] := by
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hp hu hn
  have hl : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  have hc : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65676 * mixed I [stage d w] := by
    intro I hi
    obtain ⟨hi',hj,_,hd'⟩ := hL.has I hi
    exact visible_curve hw hd hf hq hi' hd' (hj hm) hg hh hs hv
  obtain ⟨H₁,he₁,hb₁⟩ := partials_raw hf hq 1
  have h₁ := bound_raw.mp hb₁
  rw [he₁,fromJet_mem] at h₁
  have ha := box_good Atlas71.Physical.threeSlots Ω d w (fun _ => 0)
  have hi : (boxSpace Atlas71.Physical.threeSlots Ω d w (fun _ => 0))^4 ≤ stage d w := by
    unfold stage tile
    rw [show 2*(2*d) = 4*d by omega,show 2*(2*w) = 4*w by omega]
    intro u h
    exact box_pow Atlas71.Physical.threeSlots h
  have hu' := mixed_mono hl hn.le (ha.pow 4) (stage_good d w) hi
  rw [mixed_pow hl hn.le ha 4,Nat.cast_ofNat] at hu'
  have ht := mass_cut hL hl rfl ha h₁ hc (by norm_num)
    (fun z hz => thick_one.mpr (he z hz))
  rw [Nat.cast_one,one_mul] at ht
  linarith only [hu',ht,mass_card hp hn hz]
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingVertical -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {f : JetRing} {y : Fin 3 → Ω} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {h : ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
theorem invisible_count (hp : J.IsPrime) (hn : dim J = 2) (he : J = Ideal.span {f})
    (hu : pderiv 2 f ∉ J) (hd : f.totalDegree < p7000)
    (hg : Agreement g s t h) (hs : Γ ⊆ t) (hv : ∀ z ∈ Γ, ¬visible f (jets g s z)) :
    (Γ.card:ℚ) ≤ (f.totalDegree:ℚ)^2 := by
  obtain ⟨L,hl⟩ := proper_cut (n:=1) hp hu hn
  have hi : Γ.card ≤ L.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun z => vertical (jets g s z))
    · exact fun z hz => List.mem_toFinset.mpr (vertical_member hp hn he hu hd (hv z hz) hl)
    obtain ⟨r,A,B,F,a,q,_⟩ := hg
    intro z hz z' hz' h
    exact q.inj (hs hz) (hs hz') (embed_injective (vertical_anchor h))
  have hv' : ProperList [std] := by simpa [ProperList] using standard_good (Fin 3) Ω
  have hs' : (L.length:ℚ) ≤ (L.map (fun I => mixed I [std])).sum := by
    have hh := hl.has
    clear hi hl
    induction L with
    | nil => simp
    | cons I L ih =>
      obtain ⟨hI,_,_,hd'⟩ := hh I (List.mem_cons_self ..)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      linarith only [jet_line_pos hI hd',ih (fun _ hi => hh _ (List.mem_cons_of_mem _ hi))]
  have hm : pderiv 2 f ∈ std^f.totalDegree := by
    rw [standard_pow,mem_restrictTotalDegree]
    exact (partial_smaller (fun h => hu (h.symm ▸ J.zero_mem))).le
  have ht := hl.globals [std] _ hv' rfl ((standard_good ..).pow _) hm
  have hf : f ≠ 0 := fun h => hu (by rw [h,map_zero];exact J.zero_mem)
  have h₁ := ordinary_deg J
  rw [deg,hn,List.replicate_succ,List.replicate_succ,List.replicate_zero,he,
    affineDegree_span_singleton hf] at h₁
  rw [mixed_pow hv' hn.le (standard_good ..),he,h₁,←sq] at ht
  exact le_trans (by exact_mod_cast (hi.trans L.toFinset_card_le)) (hs'.trans ht)
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingSingular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
theorem singular_price (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2)
    (he : J = Ideal.span {f}) (hu : pderiv 2 f ∉ J) (hc : f.totalDegree < p7000)
    (hg : Agreement g s t h) (hh : h ≤ 5460) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (h₀ : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0) :
    (Γ.card:ℚ) ≤ 65676 / 4 * mixed J [stage d w,stage d w] + (f.totalDegree:ℚ)^2 := by
  let p z := visible f (jets g s z)
  let U := Γ.filter p
  let W := Γ.filter fun z => ¬p z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hF : f ∈ J := by rw [he];exact Ideal.mem_span_singleton_self _
  have hu' : ∀ z ∈ U, aeval (jets g s z) (pderiv 2 f) = 0 := by
    intro z hz
    have hm := h₀ z (hU hz)
    rw [hf,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval] at hm
    exact hm
  have h₁ := visible_singular hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
    (fun z h => hz z (hU h)) (fun z h => (mem_filter.mp h).2) hu'
  have h₂ := invisible_count hp hn he hu hc hg (hW.trans hs) (fun z h => (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  exact_mod_cast (card_filter_add_card_filter_not p).symm
end Iris71.Geo.Ruling.Tuned
end
end
end AgMerge_RevisedGuide

section AgMerge_RevisedStone
set_option autoImplicit false
/- AtlasStaticRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
theorem static_limit (hf : staticFee slots (fromJet f) ≤ 247000) : f.totalDegree < p7000 := by
  have hh := (static_width_bound f).trans hf
  have hk : (f.totalDegree:ℚ) < 2130706433 := by
    norm_num [Link.c,θ] at hh
    linarith
  exact_mod_cast hk
theorem partial_free (hw : 0 < degreeOf 2 f) (hd : f.totalDegree < p7000) :
    pderiv 2 f ∉ Ideal.span {f} := by
  have hn : pderiv 2 f ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (nat_ne hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
  rw [Ideal.mem_span_singleton]
  exact fun h => (partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
theorem large_stage (hw : 0 < degreeOf 2 f) :
    mixed (Ideal.span {f}) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
      16*staticFee slots (fromJet f)^3/Dual.V^2 := by
  have hn : f ≠ 0 := by rintro rfl;simp at hw
  apply (stage_cut (depth_live hw) (le_max_right ..) hn (depth_mem f)).trans
  rw [Nat.cast_max,depth_fee]
  exact stage_arithmetic (depth_index f) le_rfl
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneJet71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
abbrev RawJet := MvPolynomial (Fin 3) BaseField
def rawPart (i : Fin 5) : Fin 3 := if h : i.val < 3 then ⟨i.val,h⟩ else 0
theorem retract (f : JetRing) : rename rawPart (fromJet f) = f := by
  have he : rawPart ∘ xSlot slots = id := by funext i;fin_cases i <;> rfl
  rw [fromJet,rename_rename,he,rename_id];rfl
theorem jet_prime (hp : Prime (fromJet f)) : Prime f := by
  apply Dew71.descend_prime fromJet.toRingHom hp
  intro q hq
  have hh : rename rawPart (fromJet f) ∣ rename rawPart (fromJet q) := map_dvd _ hq
  rwa [retract,retract] at hh
theorem raw_exists (he : includeRaw H = fromJet f) : ∃ A : RawJet,wide₃ A = f := by
  refine ⟨rename rawPart H,?_⟩
  rw [map_rename]
  change rename rawPart (includeRaw H) = _
  rw [he,retract]
def pj (g : Decoders) (s z : K) : Fin 3 → BaseField := physicalPoint g s z ∘ xSlot slots
theorem jet_eval (A : RawJet) :
    aeval (jets g s z) (wide₃ A) = algebraMap BaseField Ω (eval (pj g s z) A) := by
  rw [aeval_eq_eval,map_eval]
  rfl
theorem two_base : (2:BaseField) ≠ 0 := by
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by decide : 2 < 2130706433)
    ((CharP.cast_eq_zero_iff BaseField 2130706433 2).mp (by simpa using h))
theorem field_pj (hD : D.g = g) (s z : K) :
    Dew71.fieldJet BaseField ρ₀ D z = fun i => Dew71.stepSize 2 i * pj g s z i := by
  subst g
  funext i
  fin_cases i
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  change bX (liftPoly (D.g z)).derivative.derivative = 2 * bX (Polynomial.hasseDeriv 2 _)
  rw [←two_mul_hasse2,map_mul,map_ofNat]
theorem adjusted_eval (hD : D.g = g) (s z : K) (A : RawJet) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A) = eval (pj g s z) A := by
  rw [Dew71.adjust_eval,field_pj hD s z]
  have he : (fun i => Dew71.stepSize x₀ i * (Dew71.stepSize 2 i * pj g s z i)) = pj g s z := by
    funext i
    rw [←mul_assoc]
    unfold Dew71.stepSize
    split <;> simp [two_base]
  rw [he]
theorem adjusted_zero (hD : D.g = g) (hA : wide₃ A = f)
    (hz : aeval (jets g s z) f = 0) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A) = 0 := by
  rw [adjusted_eval hD s z]
  rwa [←hA,jet_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hz
theorem adjusted_deriv (hD : D.g = g) (hA : wide₃ A = f)
    (hz : aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (pderiv 2 (Dew71.adjust x₀ A)) ≠ 0 := by
  rw [Dew71.adjust_deriv,map_mul,eval_C,adjusted_eval hD s z]
  rw [←hA,pderiv_map,jet_eval] at hz
  exact mul_ne_zero (inv_ne_zero two_base) (fun h => hz (by rw [h,map_zero]))
theorem proper_lift (hD : D.g = g) (s : K) (hA : wide₃ A = f)
    (he : Dew71.ProperThrough (Dew71.adjust x₀ A) (Dew71.fieldJet BaseField ρ₀ D) Γ) :
    ∃ Q : JetRing, ¬f ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ Γ,aeval (jets g s z) Q = 0 := by
  obtain ⟨Q,hq,hd,hu⟩ := he
  refine ⟨wide₃ (Dew71.adjust 2 Q),?_,?_,?_⟩
  · rw [←hA]
    intro h
    have hh := map_dvd (Dew71.adjust x₀) (Dew71.descend_dvd h)
    rw [Dew71.adjust_inverse (mul_inv_cancel₀ two_base)] at hh
    exact hq hh
  · rwa [Dew71.base_total,Dew71.adjust_total (mul_inv_cancel₀ two_base)]
  intro z hz
  have hh := hu z hz
  rw [field_pj hD s z] at hh
  rw [jet_eval,Dew71.adjust_eval,hh,map_zero]
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneRegular71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem short_limits (hf : staticFee slots (fromJet f) < 11) :
    f.totalDegree ≤ 204 ∧ depth f ≤ 40 := by
  have h₁ := (static_width_bound f).trans_lt hf
  rw [depth_fee] at hf
  have h₂ := ((depth_index f).jet_ge Dual.slope).trans_lt hf
  norm_num [Link.c,Plane.a,θ] at h₁ h₂
  have h₃ : (f.totalDegree:ℚ) < 205 := by linarith only [h₁]
  have h₄ : (depth f:ℚ) < 41 := by linarith only [h₂]
  have he : f.totalDegree < 205 := by exact_mod_cast h₃
  have he' : depth f < 41 := by exact_mod_cast h₄
  omega
theorem adjust_weights (hA : wide₃ A = f) :
    WeightCap Fin.val (depth f) (Dew71.adjust x₀ A) := by
  intro x hx
  rw [Dew71.index_sum]
  exact le_sup (f:=idxF threeSlots)
    (show x ∈ f.support by rw [←hA,Dew71.base_support];exact Dew71.adjust_support _ _ hx)
theorem regular_fork (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (∃ Q : JetRing, ¬f ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ Γ,aeval (jets g s z) Q = 0) ∨
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  obtain ⟨A,hA⟩ := raw_exists he
  obtain ⟨ht,hu⟩ := short_limits hf
  have hq : Prime A := Dew71.base_prime (F:=Ω) (by rwa [hA])
  have hq' := Dew71.adjust_prime (inv_mul_cancel₀ two_base) hq
  have hd : (Dew71.adjust x₀ A).totalDegree = f.totalDegree := by
    rw [Dew71.adjust_total (inv_mul_cancel₀ two_base),←hA,Dew71.base_total]
  have h₁ : 1 ≤ f.totalDegree := hv.trans_le (degreeOf_le_totalDegree ..)
  have h₂ := depth_limit f
  letI : Infinite BaseField := Infinite.of_injective bX (IsFractionRing.injective ..)
  have h₃ := Dew71.field_bound hw hq' (depth_live hv) hu (adjust_weights hA)
    (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) (c:=staticFee slots (fromJet f))
    (by rw [depth_fee,hd]) hs
    (fun z h => adjusted_zero hD hA (hz z h))
    (fun z h => adjusted_deriv hD hA (hb z h))
  exact h₃.imp_left (proper_lift hD s hA)
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneVisible71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
variable {Q : JetRing}
theorem stage_in (hv : 1 ≤ w) (hd : w ≤ d) (hq : Q.totalDegree ≤ 500) :
    Q ∈ (stage d w)^500 := by
  have hu (i : Fin 3) : MvPolynomial.X i ∈ stage d w := by
    rw [stage_box]
    exact box_X threeSlots (fun i => Fin.elim0 i) (by omega) (by omega) _
  exact Dew71.tile_map (stage d w) (AlgHom.id Ω JetRing) (stage_good d w).1 hu hq
theorem surf_dim (hp : Prime f) : dim (Ideal.span {f}) = 2 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
    (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  rw [Nat.card_fin] at hd
  exact Nat.succ.inj hd
theorem jet_sites (hz : ∀ z ∈ Γ, aeval (jets g s z) f = 0) :
    ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω (Ideal.span {f}) := by
  intro z h p hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [map_mul,hz z h,zero_mul]
theorem visible_proper (hp : Prime f) (hw : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet e) (hc : Bound H (extent f) (depth f) ![0,0])
    (hq : ¬f ∣ Q) (hd : Q.totalDegree ≤ 500) (hm : e = f ∨ e = Q)
    (hg : Agreement g s t h) (hh : h ≤ 5460) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0)
    (ht : ∀ z ∈ Γ,aeval (jets g s z) Q = 0)
    (hv : ∀ z ∈ Γ,visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 65676*500*(16*staticFee slots (fromJet f)^3/V^2) := by
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have hn := surf_dim hp
  have hu : Q ∉ Ideal.span {f} := fun he => hq (Ideal.mem_span_singleton.mp he)
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hi hu hn
  let M := stage (extent f) (depth f)
  have hgood : Good M := stage_good ..
  have hl : ProperList [M] := by simpa [ProperList] using hgood
  have hw' := depth_live hw
  have he' : depth f ≤ extent f := le_max_right ..
  have hc' : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65676 * mixed I [M] := by
    intro I h
    obtain ⟨hi',hj,hq',hd'⟩ := hL.has I h
    apply visible_curve hw' he' he hc hi' hd' _ hg hh hs hv
    rcases hm with rfl|rfl
    · exact hj (Ideal.mem_span_singleton_self _)
    exact hq'
  have hh' := mass_cut hL hl rfl (hgood.pow 500) (stage_in hw' he' hd) hc' (by norm_num)
    (fun z h => thick_one.mpr (ht z h))
  rw [Nat.cast_one,one_mul,mixed_pow hl hn.le hgood,Nat.cast_ofNat] at hh'
  have hb := mass_card hi hn (jet_sites hz)
  have h₁ : mixed (Ideal.span {f}) [M,M] ≤ 16*staticFee slots (fromJet f)^3/V^2 :=
    large_stage hw
  linarith only [h₁,hb,hh']
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStonePrice71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
def trimRate (a : ℕ) := ((a:ℚ)*(a+1)+500000)*4/V^2
theorem size_floor (hw : 0 < degreeOf 2 f) : (1:ℚ) ≤ f.totalDegree := by
  exact_mod_cast (show 1 ≤ f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
theorem trim_nums {b x u v : ℚ} (ha : 75184 ≤ a) (hb : 1 ≤ b)
    (he : Link.c θ*b ≤ x)
    (h : (u ≤ 65676/4*(16*x^3/V^2) + b^2 ∧ v ≤ a*(a+1:ℚ)*(4*x^3/V^2)) ∨
       (u ≤ 547086*b^2 ∧ v ≤ 65676*500*(16*x^3/V^2))) :
    u + v ≤ trimRate a*x^3 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Link.c_pos Dual.slope).le
    (zero_le_one.trans hb)) he 3
  have hx : b^2 ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (5650000000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hn : 0 ≤ x := (mul_nonneg (Link.c_pos Dual.slope).le (zero_le_one.trans hb)).trans he
  have hr := mul_le_mul_of_nonneg_right hz (pow_nonneg hn 3)
  norm_num [trimRate,Link.c,θ,V] at hh h ⊢
  rcases h with h | h <;> linarith only [h.1,h.2,hh,hx,sq_nonneg b,hr]
theorem proper_num {x : ℚ} (ha : 75184 ≤ a) (hx : 0 ≤ x) :
    65676*500*(16*x^3/V^2) ≤ a*(a+1:ℚ)*(4*x^3/V^2) := by
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (65676*2000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ 4*x^3/V^2 by positivity)
  exact le_trans (le_of_eq (by ring)) hh
theorem regular_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hg : Agreement g s D.labels h) (hh : h ≤ 5460)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  rcases regular_fork hD hs hw hf hp hv he hz hb with ⟨Q,hq,hd,ht⟩ | hu
  · have ht' : ∀ z ∈ Γ,visible f (jets g s z) := fun z h => ⟨1,hb z h⟩
    exact (visible_proper hp hv he (static_bound he) hq hd (Or.inl rfl) hg hh hs hz ht ht').trans
      (proper_num hw.allow (area_pos ..))
  exact hu
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneRaw71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem raw_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f) (hg : Agreement g s D.labels h) (hh : h ≤ 5460)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  let test z := aeval (jets g s z) (pderiv 2 f) = 0
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hw' := depth_live hv
  have he' : depth f ≤ extent f := le_max_right ..
  have hc := static_limit (hf.le.trans (by norm_num))
  have hn := partial_free hv hc
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have ht : ∀ z ∈ U, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0 := by
    intro z h
    rw [he,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval]
    exact (mem_filter.mp h).2
  have hl₀ := singular_price hw' he' he (static_bound he) hi (surf_dim hp) rfl hn hc hg hh
    (hU.trans hs) (fun z h => jet_sites hz z (hU h)) ht
  have hl₁ := regular_price hD (hW.trans hs) hw hf hp hv he hg hh
    (fun z h => hz z (hW h)) (fun z h => (mem_filter.mp h).2)
  have hm := hl₀.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (large_stage hv) (show (0:ℚ) ≤ 65676/4 by norm_num)) _)
  refine le_trans (le_of_eq ?_) (trim_nums hw.allow (size_floor hv) (static_width_bound f)
    (Or.inl ⟨hm,hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneFlat71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem plane_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hw : degreeOf 2 e = 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) e = 0) :
    (Γ.card:ℚ) ≤ 547086*(e.totalDegree:ℚ)^2 := by
  have hn : fromJet e ≠ 0 := (map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr he
  have hw' : degreeOf 2 (fromJet e) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) e) = 0
    rwa [degreeOf_rename_of_injective jet_inj]
  rw [←jet_width e]
  exact static_plane_count72 hg hh hs hn hw' (fixed_jet e) (by rwa [jet_width])
    (fun z h => by rw [partials_eval];exact hz z h)
theorem partial_terminal (he : e ≠ 0) (hd : e.totalDegree < p7000) :
    ∃ i, partials e i ≠ 0 ∧ degreeOf 2 (partials e i) = 0 ∧
      (partials e i).totalDegree ≤ e.totalDegree := by
  induction heq₀ : e.totalDegree using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases hu : degreeOf 2 e = 0
    · exact ⟨0,he,hu,heq₀.le⟩
    have hn : pderiv 2 e ≠ 0 :=
      pderiv_ne_zero_of_natCast_ne_zero _ _
        (nat_ne (Nat.pos_of_ne_zero hu) ((degreeOf_le_totalDegree ..).trans_lt hd))
    have hp := partial_smaller hn
    obtain ⟨i,hi,hj,hk⟩ := ih _ (hp.trans_eq heq₀) hn (hp.trans hd) rfl
    have heq (m : ℕ) : partials e (m+1) = partials (pderiv 2 e) m := by
      induction m with
      | zero => rfl
      | succ m h => exact congrArg (pderiv 2) h
    exact ⟨i+1,by rw [heq];exact hi,by rw [heq];exact hj,
      by rw [heq];exact hk.trans (hp.trans_eq heq₀).le⟩
theorem missing_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,¬ visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 547086*(e.totalDegree:ℚ)^2 := by
  obtain ⟨i,hi,hj,hk⟩ := partial_terminal he hd
  refine (plane_price hg hh hs hi hj (hk.trans_lt hd) ?_).trans ?_
  · intro z h
    exact not_ne_iff.mp (fun hn => hz z h ⟨i,hn⟩)
  gcongr
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneDescent71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem extract_fixed (l : Lift (fromJet f) H) : ∃ e : JetRing, includeRaw H = fromJet e := by
  have hv (i : Fin 5) (h : degreeOf i (fromJet f) = 0) : degreeOf i (includeRaw H) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    exact fun m h' => degreeOf_le_iff.mp h.le m (l.small h')
  have hh : Fixed (includeRaw H) := ⟨hv _ (fixed_jet f).1,hv _ (fixed_jet f).2⟩
  obtain ⟨e,he⟩ := hh.of_jet
  exact ⟨e,he.symm⟩
theorem extract_size (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e) :
    e.totalDegree ≤ f.totalDegree ∧ Bound H (extent f) (depth f) ![0,0] := by
  have hm : fromJet f ∈ boxSpace slots Ω (extent f) (depth f) ![0,0] := by
    rw [fromJet_mem];exact depth_mem f
  constructor
  · rw [←jet_width,←jet_width,←he]
    exact Finset.sup_mono l.small
  rw [bound_raw,boxSpace,mem_restrictSupport_iff]
  rw [boxSpace,mem_restrictSupport_iff] at hm
  exact fun _ hx => hm (l.small hx)
theorem extract_zero (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e)
    (hz : aeval (point g s z) (fromJet f) = 0) : aeval (jets g s z) e = 0 := by
  rw [←partials_eval,←he,raw_eval,l.zeros _ _ _ hz,map_zero]
theorem descent_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e) (hq : ¬ f ∣ e)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (fromJet f) = 0) (ha : 75184 ≤ a) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  let test z := ¬visible e (jets g s z)
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  obtain ⟨hd,hc⟩ := extract_size l he
  have hn : e ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have hl₀ := missing_price hg hh (hU.trans hs) hn
    (hd.trans_lt (static_limit (hf.le.trans (by norm_num)))) (fun _ h => (mem_filter.mp h).2)
  have hl₀' : (U.card:ℚ) ≤ 547086*(f.totalDegree:ℚ)^2 := hl₀.trans (by gcongr)
  have hl₁ := visible_proper hp hv he hc hq (hd.trans ((short_limits hf).1.trans (by decide)))
    (Or.inr rfl) hg hh.high (hW.trans hs) (fun z h => by rw [←partials_eval];exact hz z (hW h))
    (fun z h => extract_zero l he (hz z (hW h))) (fun z h => not_not.mp (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (trim_nums ha (size_floor hv) (static_width_bound f)
    (Or.inr ⟨hl₀',hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneAll71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem scaled_support {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    (C u*f).support = f.support := by
  ext m
  rw [mem_support_iff,mem_support_iff,coeff_C_mul]
  exact ⟨right_ne_zero_of_mul,fun h => mul_ne_zero hu h⟩
theorem scaled_area {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    staticFee slots (fromJet (C u * f)) = staticFee slots (fromJet f) := by
  rw [staticFee,staticFee,jet_weight,jet_weight,jet_index_weight,jet_index_weight]
  simp only [wt,scaled_support hu]
theorem static_W (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f)) (hv : 0 < degreeOf 2 f)
    (hg : Agreement g s D.labels h) (hh : Span72 h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  obtain ⟨H,l⟩ := choose_lift hp.ne_zero
  obtain ⟨e,he⟩ := extract_fixed l
  by_cases hq : f ∣ e
  case neg => exact descent_price hg hh hs hf (jet_prime hp) hv l he hq hz hw.allow
  obtain ⟨u,hu,hu'⟩ := l.proportional (by rw [he];exact map_dvd fromJet hq)
  have hq' : Prime (C u*f) :=
    (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime (jet_prime hp)
  have he' : includeRaw H = fromJet (C u*f) := by rw [map_mul,fromJet,rename_C];exact hu'
  have hv' : 0 < degreeOf 2 (C u*f) := by
    rw [degreeOf_eq_sup,scaled_support hu,←degreeOf_eq_sup];exact hv
  have hz' : ∀ z ∈ Γ,aeval (jets g s z) (C u*f) = 0 := by
    intro z h
    rw [map_mul,←partials_eval g s z f,hz z h,mul_zero]
  rw [←scaled_area hu]
  exact raw_price hD hs hw (by rwa [scaled_area hu]) hq' hv' he' hg hh.high hz'
theorem static_jet (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f))
    (hg : Agreement g s D.labels h) (hh : Span72 h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  rcases eq_zero_or_pos (degreeOf 2 f) with hv|hv
  case inr => exact static_W hD hs hw hf hp hv hg hh hz
  have hq := jet_prime hp
  have hm : 1 ≤ f.totalDegree := by
    by_contra! ht
    obtain he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht))
    have hn : f.coeff 0 ≠ 0 := fun h => hq.ne_zero (he.trans (by rw [h,map_zero]))
    exact hq.not_isUnit (by rw [he];exact (isUnit_iff_ne_zero.mpr hn).map C)
  have ha := plane_price hg hh hs hq.ne_zero hv (static_limit (hf.le.trans (by norm_num)))
    (fun z h => by rw [←partials_eval];exact hz z h)
  have hn : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have hx := trim_nums hw.allow (by exact_mod_cast hm) (static_width_bound f)
    (u:=Γ.card) (v:=0) (Or.inr ⟨ha,by positivity⟩)
  rwa [add_zero] at hx
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneFinal71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
open Iris71.Certificate.Data
theorem static_choice (p : Agreement g s t h) (ht : 250590000000000000 = t.card)
    (hw : (h ≤ 1514 ∧ a = 76070) ∨ (h ≤ 5460 ∧ a = 83960)) :
    ∃ D : Dew71.Family, D.g = g ∧ D.labels = t ∧ Dew71.Window D a := by
  obtain ⟨r,B,U,F,b,q,hm,hd⟩ := p
  let m := if a = 76070 then 19012 else 20985
  have hl : 19012 ≤ m := by unfold m;split <;> decide
  have hu : m ≤ 20985 := by unfold m;split <;> decide
  have hf : ∀ {z}, z ∈ t → (g z).natDegree ≤ 94561+2*m := by
    intro z hz
    refine (q.degree z hz).trans ?_
    unfold m
    split <;> omega
  have htight : ∀ {z}, z ∈ t → (g z).natDegree ≤ 136531 := by
    intro z hz
    exact (q.degree z hz).trans (by omega)
  refine ⟨⟨r,g,t,ht,hm,m,hl,hu,hf,q.inj,htight⟩,rfl,rfl,?_⟩
  change (m = 19012 ∧ a = 76070) ∨ (m = 20985 ∧ a = 83960)
  unfold m
  split <;> omega

theorem static_tuned (p : Agreement g s t h) (ht : 250590000000000000 = t.card) (hh : Span72 h)
    {F : R} (hp : Prime F) (hf : Fixed F) (hc : staticFee slots F < 11) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (point g s z) F = 0) :
    (Γ.card:ℚ) ≤ trimRate 83960 * staticFee slots F^3 := by
  obtain ⟨D,hD,rfl,hw⟩ := static_choice (a:=83960) p ht (.inr ⟨hh.high,rfl⟩)
  obtain ⟨f,rfl⟩ := hf.of_jet
  exact static_jet hD hs hw hc hp p hh hz
end Iris71.Geo.Ruling.Tuned
end
end
end AgMerge_RevisedStone

set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Ruling.Tuned
variable {h : ℕ}

theorem fixed_rate (x y : ℚ) (hx : 0 ≤ x) (hl : x < 93/10) (hy : 95/100 ≤ y) :
    trimRate 83960 * x^3 ≤ y * (1/20 * (444/100*x)) * Settlement.scale := by
  have h : 0 ≤ trimRate 83960 := by norm_num [trimRate,Dual.V]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hl.le 2) hx) h
  have h₂ := mul_le_mul_of_nonneg_right hy hx
  norm_num [trimRate,Dual.V,Settlement.scale] at h₁ ⊢
  linarith only [h₁,h₂,hx]

theorem fixed_budget (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (th : Bounded N (z*unitC C) G C) (hl : 0 < E) (hu : E ≤ 20)
    (sel : Assignment N C z g w Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ v ∈ Δ, cut v ∈ A₀)
    (hf : ∀ P ∈ A₀, Fixed (φ P)) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 250590000000000000 = Γ.card) (y : ℚ) (hy : 95/100 ≤ y) :
    (Δ.card:ℚ)/Settlement.scale ≤ y * ∑ P ∈ A₀, divWeight E P := by
  have hx := stationary_sum hs he th
  rw [hs.total] at hx
  have hh₀ (P : Ideal R) (_ : P ∈ A₀) : 0 ≤ staticFee slots (φ P) := area_pos _ _
  have hy₀ : 0 ≤ y := by linarith
  have hb := fee_budget hs he th hl hu (1/20) (by norm_num) (by norm_num) (by intro h;norm_num at h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hy₀)
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  rw [seed_sum hs,mul_sum,mul_sum,sum_mul,← fiber_sum Δ cut hm]
  refine sum_le_sum fun P hP => ?_
  have hz := hh₀ P hP
  have hsmall := (single_le_sum hh₀ hP).trans_lt hx
  have hin : φ P ∈ P := by
    have h : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
    rwa [←hs.span P hP] at h
  have hon : On g w P (fiber Δ cut P) := by
    intro v hv F hF
    obtain ⟨h,he⟩ := fiber_mem.mp hv
    rw [←he] at hF
    exact sel.onMark v (hs₀ h) hF
  have hfit := static_tuned u hn hh (hs.prime P hP) (hf P hP) (hsmall.trans (by norm_num))
    (Γ:=fiber Δ cut P) ((filter_subset _ Δ).trans hs₀) (fun v hv => hon v hv _ hin)
  refine (hfit.trans (fixed_rate _ y hz hsmall hy)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)) hy₀)
    (by norm_num [Settlement.scale])

def loadFour (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ P ∈ (divisors Γ cut).image cut, divWeight E P

theorem divisor_total (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (sel : Assignment N C z g w Γ cut) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 250590000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    ((divisors Γ cut).card:ℚ)/Settlement.scale ≤ d.pay*loadFour Γ cut E + loss := by
  let D := divisors Γ cut
  let I₀ := D.image cut
  have hs : D ⊆ Γ := filter_subset _ _
  have he : ∀ P ∈ I₀, DivisorBox.Early N (z*unitC C) P := sel.divisors ss.scale
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun v => Fixed (φ (cut v))
  have h₁ := fixed_budget (hφ.sub hs₁) (fun _ h => he _ (hs₁ h)) b ss.scale.large hu sel
    ((filter_subset f D).trans hs) (fun v hv => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (fun _ h => (mem_filter.mp h).2) u hh hn d.pay hp
  obtain ⟨r,B,V,J,a,ch,hg,ha⟩ := u
  have hc : Quartz72.Input r g Γ B V J a w :=
    ⟨ch,hg,by have := hh.low;omega,by have := hh.high;omega⟩
  have hpay : 0 ≤ d.pay := by linarith only [hp]
  have h₂ := charge_travelling d hpay ss b hc sel ((filter_subset (fun v => ¬ f v) D).trans hs) (fun v hv => mem_filter.mpr
    ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) (fun _ h => (mem_filter.mp h).2) loss hl hw
  have hb := fee_budget (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) b ss.scale.large hu
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  rw [one_mul] at hb
  have ht := add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl loss)))
  rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
  have hw : (∑ P ∈ A₁, divWeight E P)+(∑ P ∈ A₂, divWeight E P) = loadFour Γ cut E :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [hw] at ht
end Iris71.Certificate.Corridor.Section
end
end
