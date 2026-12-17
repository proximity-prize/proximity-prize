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
  if r.2.1.val < jetOrder2 r.2.2.val + 7 then raw89 α r.2.2.val r.2.1.val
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

/- Unshifted rows in the extra band of seven Taylor orders.
   Based on gunjoh001 e02d44a6 LowProbes89 and Fast050.grade_probe_iff
   (Apache-2.0). For a homogeneous jet, conjugating canonical by the
   two weight scalings transports any common Taylor offset. -/
def reduced91 {F : Type} [Field F] {B J : ℕ} (α : F) (side : Fin 2) (a b c : F) :
    LocalRows91 B J → TrueSource2 F →ₗ[F] Seed F :=
  Sum.elim (reduced89 α side a b c)
    (fun r => raw89 α r.2.1.val (B+J-r.1.val+r.2.2.val))

theorem reduced91_bounded {F : Type} [Field F] {B J U x : ℕ} (α : F) (side : Fin 2)
    (a b c : F) (r : LocalRows91 B J)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) (hc : Clipped2 x P) :
    ClipWindow x (probeDegree91 r) side (reduced91 α side a b c r P) ∧
    SeedWindow U (probeDegree91 r) side (reduced91 α side a b c r P) := by
  rcases r with r|r
  · exact reduced89_bounded α side a b c r hP hc
  · let t := B + J - r.1.val + r.2.2.val
    let e := r.2.1.val
    change ClipWindow x 0 side ((inputTaylor2 α P e).coeff t) ∧
      SeedWindow U 0 side ((inputTaylor2 α P e).coeff t)
    constructor
    · intro u hu i
      simpa using inputTaylor2_clip89 α hc e t u hu i
    · intro u hu
      have hmem : u ∈ ((inputTaylor2 α P e).coeff t).support :=
        MvPolynomial.mem_support_iff.mpr hu
      have hsum : seedWeight u ≤ U :=
        (Finset.le_sup (f:=fun s : K1_14_1_7.Exponent => s.sum fun _ e => e) hmem).trans
          (inputTaylor2_totalDegree89 α hP _ _)
      rw [K1_14_1_7_2.seedWeight_add side u] at hsum
      exact ⟨le_trans (Nat.le_add_left _ _) hsum, by simpa using hsum⟩

open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (Exp weight grade canonical_X canonical_C canonical_support)
open scoped Pointwise

private def scale91 {R : Type*} [CommRing R] (t : R) (n : ℕ) : K1_13_4_2_3_1.Jets R →+* K1_13_4_2_3_1.Jets R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.C (t ^ (n - i.val)) * MvPolynomial.X i)
private theorem scale91_coeff {R : Type*} [CommRing R] (t : R) (n : ℕ) (G : K1_13_4_2_3_1.Jets R)
    (e : Exp) :
    (scale91 t n G).coeff e = t ^ ((n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2) * G.coeff e := by
  classical
  let k (d : Exp) := (n - 0) * d 0 + (n - 1) * d 1 + (n - 2) * d 2
  change (scale91 t n G).coeff e = t ^ k e * G.coeff e
  induction G using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, mul_add]
  | monomial d r =>
      have hmono : (∏ i : Fin 3, MvPolynomial.X i ^ d i) = (MvPolynomial.monomial d 1 : K1_13_4_2_3_1.Jets R) := by
        rw [← Finsupp.prod_fintype d _ (by simp)]
        exact (MvPolynomial.monic_monomial_eq d).symm
      rw [scale91, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype d _ (by simp)]
      simp_rw [mul_pow, ← map_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, hmono, ← map_prod, Finset.prod_pow_eq_pow_sum,
        Fin.sum_univ_three, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul]
      simp only [MvPolynomial.coeff_monomial]
      split
      · rename_i hd
        subst d
        simp [k, mul_comm]
      · simp
private theorem scale91_canonical {R : Type*} [CommRing R] (t : R) (G : K1_13_4_2_3_1.Jets R) :
    scale91 t 2 (canonical t G) = canonical 1 (scale91 t 3 G) := by
  have h : (scale91 t 2).comp (canonical t) = (canonical 1).comp (scale91 t 3) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [scale91]
    · intro i
      fin_cases i <;> simp [canonicalJet, scale91, pow_succ] <;> ring
  exact DFunLike.congr_fun h G

private theorem canonical_low91 {R : Type*} [CommRing R] (q t : ℕ)
    (G : K1_13_4_2_3_1.Jets (Polynomial R))
    (hG : ∀ e ∈ G.support, grade e = q)
    (low : ∀ e i, i < t + weight e → (G.coeff e).coeff i = 0) :
    ∀ e i, i < q + t + weight e → ((canonical Polynomial.X G).coeff e).coeff i = 0 := by
  let A := canonical (Polynomial.X : Polynomial R) G
  have hA : ∀ e ∈ A.support, grade e = q := by
    intro e he
    obtain ⟨d,hd,hg,_,_⟩ := canonical_support _ _ he
    exact hg.trans (hG d hd)
  have scale91_low (n m : ℕ) (P : K1_13_4_2_3_1.Jets (Polynomial R)) (hP : ∀ e ∈ P.support, grade e = q) (hn : 2 ≤ n) :
      MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (n * q + m)) ∣ scale91 Polynomial.X n P ↔
        ∀ e i, i < m + weight e → (P.coeff e).coeff i = 0 := by
    simp only [MvPolynomial.C_dvd_iff_dvd_coeff, Polynomial.X_pow_dvd_iff, scale91_coeff,
      Polynomial.coeff_X_pow_mul']
    have hshift (e : Exp) (he : e ∈ P.support) :
        (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2 + weight e = n * q := by
      rw [← hP e he]
      simp only [grade, weight, Nat.sub_zero]
      have h₁ : n - 1 + 1 = n := by omega
      have h₂ : n - 2 + 2 = n := by omega
      have hm₁ := congrArg (fun x => x * e 1) h₁
      have hm₂ := congrArg (fun x => x * e 2) h₂
      simp only [Nat.add_mul, Nat.one_mul] at hm₁ hm₂
      simp only [Nat.mul_add]
      omega
    constructor
    · intro h e i hi
      by_cases he : e ∈ P.support
      · let s := (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2
        have hs : s + weight e = n * q := hshift e he
        have hz := h e (s + i) (by omega)
        change (if s ≤ s + i then (P.coeff e).coeff (s + i - s) else 0) = 0 at hz
        simpa only [ite_eq_left (by omega : s ≤ s + i), show s + i - s = i by omega] using hz
      · simp [MvPolynomial.notMem_support_iff.mp he]
    · intro h e i hi
      by_cases he : e ∈ P.support
      · split
        · exact h e _ (by have := hshift e he; omega)
        · rfl
      · simp [MvPolynomial.notMem_support_iff.mp he]
  have small := (scale91_low 3 t G hG (by decide)).mpr low
  apply (scale91_low 2 (q+t) A hA (by decide)).mp
  rw [show 2*q+(q+t) = 3*q+t by omega]
  unfold A
  rw [scale91_canonical]
  simpa only [canonical_C] using map_dvd (canonical (1 : Polynomial R)) small

theorem reduced91_sufficient {F : Type} [Field F] {B J : ℕ} (α : F) (side : Fin 2)
    (a b c : F) (P : TrueSource2 F)
    (zero : ∀ r : LocalRows91 B J, reduced91 α side a b c r P = 0)
    (r : LocalPoleIndex2 B J) : localProbe2 B J α side a b c r P = 0 := by
  have raw (q : ℕ) (hq : q ≤ B) (e : Fin 3 →₀ ℕ) (he : e ∈ gradeExpFinset2 B J q)
      (i : ℕ) (hi : i < jetOrder2 e + 7) : (inputTaylor2 α P e).coeff i = 0 := by
    by_cases fit : i < B+J-q
    · have z := zero (.inl ⟨⟨q,Nat.lt_succ_of_le hq⟩,⟨i,fit⟩,⟨e,he⟩⟩)
      change reduced89 (B:=B) (J:=J) α side a b c ⟨⟨q,Nat.lt_succ_of_le hq⟩,⟨i,fit⟩,⟨e,he⟩⟩ P = 0 at z
      rw [reduced89,if_pos hi] at z
      exact z
    · have lt : i-(B+J-q) < jetOrder2 e+7-(B+J-q) := by omega
      have z := zero (.inr ⟨⟨q,Nat.lt_succ_of_le hq⟩,⟨e,he⟩,⟨i-(B+J-q),lt⟩⟩)
      change (inputTaylor2 α P e).coeff (B+J-q+(i-(B+J-q))) = 0 at z
      rwa [show B+J-q+(i-(B+J-q)) = i by omega] at z
  by_cases low : r.2.1.val < jetOrder2 r.2.2.val + 7
  · let q := r.1.val
    let G := clearedPart2 B J q α side a b c P
    have homogeneous : ∀ e ∈ G.support, grade e = q := by
      intro e he
      by_contra bad
      apply MvPolynomial.mem_support_iff.mp he
      unfold G clearedPart2
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro d hd
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right (fun h : d = e => bad (show grade2 e = q from h ▸ (Finset.mem_filter.mp hd).2))
    have rawG (e0 : Fin 3 →₀ ℕ) (i : ℕ) (hi : i < 7 + weight e0) :
        (G.coeff e0).coeff i = 0 := by
      have hb : q ≤ B := Nat.lt_succ_iff.mp r.1.isLt
      change i < 7 + jetOrder2 e0 at hi
      unfold G clearedPart2
      rw [MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro e he
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst e
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hh := Finset.mem_filter.mp he
        have hw := (mem_jetExpFinset.mp hh.1).2
        let d := e0 + Finsupp.single 0 k
        have wg : jetOrder2 d = jetOrder2 e0 := by simp [jetOrder2,d]
        have dg : grade2 d = q+k := by
          rw [← hh.2]
          simp [grade2,d]
          omega
        have le : q+k ≤ B := by omega
        have dm : d ∈ gradeExpFinset2 B J (q+k) :=
          Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨dg.le.trans le,wg.le.trans hw⟩,dg⟩
        have z := raw (q+k) le d dm i (by omega)
        dsimp only [d] at z
        rw [Polynomial.coeff_C_mul,z,mul_zero]
      · simp
    change probe q r.2.2.val r.2.1.val G = 0
    change r.2.1.val < weight r.2.2.val + 7 at low
    rw [probe]
    split
    · exact rawG _ _ (by omega)
    · exact canonical_low91 q 7 G homogeneous rawG _ _ (by omega)
  · have z := zero (.inl r)
    change reduced89 α side a b c r P = 0 at z
    rw [reduced89,if_neg low] at z
    exact z

end
end Koala6971.Order2
