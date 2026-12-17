import ProximityPrize.SubmissionLower.LowMoment89

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2
noncomputable section
open K1_14_1 (seedWeight)
open K1_14_1_7 (Seed SeedWindow)
open K1_13_4_2_3_1 (probe)
open scoped Polynomial BigOperators
private theorem inputTaylor2_add89 {F : Type} [Field F] (α : F) (P Q : TrueSource2 F) (e : Fin 3 →₀ ℕ) :
    inputTaylor2 α (P + Q) e = inputTaylor2 α P e + inputTaylor2 α Q e := by
  simp [inputTaylor2, MvPolynomial.coeff_add, map_add]

private theorem inputTaylor2_smul89 {F : Type} [Field F] (α r : F) (P : TrueSource2 F) (e : Fin 3 →₀ ℕ) :
    inputTaylor2 α (r • P) e = Polynomial.C (MvPolynomial.C r) * inputTaylor2 α P e := by
  have h1 : (r • P).coeff e = Polynomial.C (MvPolynomial.C r) * P.coeff e := by
    rw [MvPolynomial.coeff_smul]
    ext a
    simp [Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [inputTaylor2, h1]
  change (Polynomial.taylorAlgHom (MvPolynomial.C α)) (Polynomial.C (MvPolynomial.C r) * P.coeff e) = _
  rw [map_mul, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C]
  rfl

private theorem inputTaylor2_totalDegree89 {F : Type} [Field F] {B J U : ℕ} (α : F)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) (e : Fin 3 →₀ ℕ) (t : ℕ) :
    ((inputTaylor2 α P e).coeff t).totalDegree ≤ U := by
  have hc (a : ℕ) : ((P.coeff e).coeff a).totalDegree ≤ U := by
    apply Finset.sup_le
    intro u hu
    exact (hP e a u (MvPolynomial.mem_support_iff.mp hu)).2.2
  rw [inputTaylor2, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  rw [Polynomial.hasseDeriv_coeff]
  have he : ((k + t).choose t : Seed F) * (P.coeff e).coeff (k + t) * (MvPolynomial.C α) ^ k =
      MvPolynomial.C (((k + t).choose t : F) * α ^ k) * (P.coeff e).coeff (k + t) := by
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [he]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (by simpa only [MvPolynomial.totalDegree_C, zero_add] using hc (k + t))

private theorem inputTaylor2_clip89 {F : Type} [Field F] {U : ℕ} (α : F)
    {P : TrueSource2 F} (hP : Clipped2 U P) (e : Fin 3 →₀ ℕ) (t : ℕ) :
    ∀ u, ((inputTaylor2 α P e).coeff t).coeff u ≠ 0 → ∀ i, u i ≤ U := by
  intro u hu
  rw [inputTaylor2, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range, MvPolynomial.coeff_sum] at hu
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [Polynomial.hasseDeriv_coeff] at hk
  have he : ((k + t).choose t : Seed F) * (P.coeff e).coeff (k + t) * (MvPolynomial.C α) ^ k =
      MvPolynomial.C (((k + t).choose t : F) * α ^ k) * (P.coeff e).coeff (k + t) := by
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [he, MvPolynomial.coeff_C_mul] at hk
  exact hP e _ u (right_ne_zero_of_mul hk)


def raw89 {F : Type} [Field F] (α : F) (e : Fin 3 →₀ ℕ) (i : ℕ) :
    TrueSource2 F →ₗ[F] Seed F where
  toFun P := (inputTaylor2 α P e).coeff i
  map_add' P Q := by rw [inputTaylor2_add89, Polynomial.coeff_add]
  map_smul' r P := by
    rw [inputTaylor2_smul89, Polynomial.coeff_C_mul]
    simp only [RingHom.id_apply, MvPolynomial.smul_eq_C_mul]

def reduced89 {F : Type} [Field F] {B J : ℕ} (α : F) (side : Fin 2) (a b c : F)
    (r : LocalPoleIndex2 B J) : TrueSource2 F →ₗ[F] Seed F :=
  if r.2.1.val < jetOrder2 r.2.2.val then raw89 α r.2.2.val r.2.1.val
  else localProbe2 B J α side a b c r

theorem reduced89_bounded {F : Type} [Field F] {B J U x : ℕ} (α : F) (side : Fin 2)
    (a b c : F) (r : LocalPoleIndex2 B J)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) (hc : Clipped2 x P) :
    ClipWindow x (probeDegree89 r) side (reduced89 α side a b c r P) ∧
    SeedWindow U (probeDegree89 r) side (reduced89 α side a b c r P) := by
  unfold probeDegree89 reduced89
  split_ifs
  · constructor
    · intro u hu i
      simpa using inputTaylor2_clip89 α hc r.2.2.val r.2.1.val u hu i
    · intro u hu
      have hmem : u ∈ ((inputTaylor2 α P r.2.2.val).coeff r.2.1.val).support :=
        MvPolynomial.mem_support_iff.mpr hu
      have hsum : seedWeight u ≤ U :=
        (Finset.le_sup (f:=fun s : K1_14_1_7.Exponent => s.sum fun _ e => e) hmem).trans
          (inputTaylor2_totalDegree89 α hP _ _)
      rw [K1_14_1_7_2.seedWeight_add side u] at hsum
      exact ⟨le_trans (Nat.le_add_left _ _) hsum, by simpa using hsum⟩
  · exact ⟨localProbe2_clip α side a b c r hc,localProbe2_window α side a b c r hP⟩

theorem reduced89_sufficient {F : Type} [Field F] {B J : ℕ} (α : F) (side : Fin 2)
    (a b c : F) (P : TrueSource2 F)
    (zero : ∀ r : LocalPoleIndex2 B J, reduced89 α side a b c r P = 0)
    (r : LocalPoleIndex2 B J) : localProbe2 B J α side a b c r P = 0 := by
  by_cases low : r.2.1.val < jetOrder2 r.2.2.val
  · change probe r.1.val r.2.2.val r.2.1.val (clearedPart2 B J r.1.val α side a b c P) = 0
    change r.2.1.val < K1_13_4_2_3_1.weight r.2.2.val at low
    rw [probe, if_pos low]
    change r.2.1.val < jetOrder2 r.2.2.val at low
    unfold clearedPart2
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro e he
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst e
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hb : r.1.val ≤ B := Nat.lt_succ_iff.mp r.1.isLt
      have hh := Finset.mem_filter.mp r.2.2.property
      have hw := (mem_jetExpFinset.mp hh.1).2
      let d := r.2.2.val + Finsupp.single 0 k
      have wg : jetOrder2 d = jetOrder2 r.2.2.val := by simp [jetOrder2,d]
      have dg : grade2 d = r.1.val+k := by
        rw [← hh.2]
        simp [grade2,d]
        omega
      have le : r.1.val + k ≤ B := by omega
      have dm : d ∈ gradeExpFinset2 B J (r.1.val+k) :=
        Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨dg.le.trans le,wg.le.trans hw⟩,dg⟩
      have ilt : r.2.1.val < B + J - (r.1.val+k) := by omega
      have hzero := zero ⟨⟨r.1.val+k,Nat.lt_succ_of_le le⟩,⟨r.2.1.val,ilt⟩,⟨d,dm⟩⟩
      have hh' : r.2.1.val < jetOrder2 d := by rw [wg]; exact low
      rw [reduced89, if_pos hh'] at hzero
      change (inputTaylor2 α P d).coeff r.2.1.val = 0 at hzero
      dsimp only [d] at hzero
      rw [Polynomial.coeff_C_mul,hzero,mul_zero]
    · simp
  · have z := zero r
    rw [reduced89,if_neg low] at z
    exact z

end
end Koala6971.Order2

