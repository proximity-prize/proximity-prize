import ProximityPrize.SubmissionLower.LegacyPart168
set_option linter.all false
set_option Elab.async false

section AgMerge_CropWeight
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Pole
noncomputable section
open MvPolynomial Finset
open scoped Classical Pointwise

abbrev J (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R
abbrev Exp := Fin 3 →₀ ℕ
def wt (e : Exp) : ℕ := e 0 + 2 * e 1 + 3 * e 2
def idx (e : Exp) : ℕ := e 1 + 2 * e 2

variable {R : Type*} [CommRing R]
def small (P : J R) (n : ℕ) : Prop := ∀ e ∈ P.support, wt e ≤ n

theorem mon_eq (e : Exp) (c : R) :
    monomial e c = C c * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_three]
  ring

theorem small_add {P Q : J R} {n : ℕ} (hp : small P n) (hq : small Q n) : small (P+Q) n := by
  intro e he
  rcases mem_union.mp (support_add he) with h | h
  · exact hp _ h
  · exact hq _ h

theorem small_mul {P Q : J R} {n m : ℕ} (hp : small P n) (hq : small Q m) :
    small (P*Q) (n+m) := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  have ha' := hp _ ha
  have hb' := hq _ hb
  simp only [wt, Finsupp.add_apply] at ha' hb' ⊢
  omega

theorem small_c (c : R) (n : ℕ) : small (C c) n := by
  intro e he
  have he' : e = 0 := mem_singleton.mp (support_monomial_subset he)
  simp [he',wt]

theorem small_cx (c : R) (i : Fin 3) (n : ℕ) (h : i.val + 1 ≤ n) :
    small (C c * MvPolynomial.X i) n := by
  intro e he
  rw [MvPolynomial.X, C_mul_monomial] at he
  have he' : e = Finsupp.single i 1 := mem_singleton.mp (support_monomial_subset he)
  subst e
  fin_cases i <;> simp [wt] at h ⊢ <;> omega

theorem small_pow {P : J R} {n : ℕ} (h : small P n) (m : ℕ) :
    small (P^m) (n*m) := by
  induction m with
  | zero => simpa using small_c (1 : R) 0
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact small_mul ih h

def transform (H A B G D E : R) : Fin 3 → J R :=
  ![C H * MvPolynomial.X 0 + C G,
    C H * MvPolynomial.X 1 + C A * MvPolynomial.X 0 + C D,
    C H * MvPolynomial.X 2 + C A * MvPolynomial.X 1 + C B * MvPolynomial.X 0 + C E]

def fwd (H A B G D E : R) : J R →+* J R :=
  eval₂Hom C (transform H A B G D E)

theorem fwd_small (H A B G D E : R) {P : J R} {L : ℕ} (hP : small P L) :
    small (fwd H A B G D E P) L := by
  have h0 : small (transform H A B G D E 0) 1 :=
    small_add (small_cx _ 0 1 (by decide)) (small_c _ _)
  have h1 : small (transform H A B G D E 1) 2 :=
    small_add (small_add (small_cx _ 1 2 (by decide)) (small_cx _ 0 2 (by decide))) (small_c _ _)
  have h2 : small (transform H A B G D E 2) 3 :=
    small_add (small_add (small_add (small_cx _ 2 3 (by decide))
      (small_cx _ 1 3 (by decide))) (small_cx _ 0 3 (by decide))) (small_c _ _)
  rw [P.as_sum, map_sum]
  intro e he
  obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp (support_sum he)
  simp only [mon_eq, fwd, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X'] at hx'
  have hm := small_mul (small_mul (small_mul (small_c (P.coeff x) 0)
      (small_pow h0 (x 0))) (small_pow h1 (x 1))) (small_pow h2 (x 2))
  have h := hm e hx'
  have hxl := hP _ hx
  unfold wt at hxl
  omega

end
end Atlas71.Crop.Pole
end AgMerge_CropWeight

section AgMerge_CropInverse
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Pole
noncomputable section
open MvPolynomial

variable {R K : Type*} [CommRing R] [Field K]

/-- Numerators of the inverse triangular substitution at the scaled variables. -/
def nums (H A B G D E : R) : Fin 3 → J R :=
  let z₀ : J R := MvPolynomial.X 0 - C G
  let z₁ : J R := MvPolynomial.X 1 - C A * z₀ - C H * C D
  let z₂ : J R := MvPolynomial.X 2 - C A * z₁ - C B * C H * z₀ - C H ^ 2 * C E
  ![z₀,z₁,z₂]

def back (φ : R →+* K) (b : K) (z : Fin 3 → J R) : J R →+* J K :=
  eval₂Hom (C.comp φ) (fun j => C b ^ (j.val + 1) * MvPolynomial.map φ (z j))

theorem back_monomial (φ : R →+* K) (b : K) (z : Fin 3 → J R) (e : Exp) (a : R) :
    back φ b z (monomial e a) = C b ^ wt e *
      MvPolynomial.map φ (C a * z 0 ^ e 0 * z 1 ^ e 1 * z 2 ^ e 2) := by
  rw [mon_eq]
  simp only [back, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply,
    MvPolynomial.map_C, wt, pow_add, pow_mul]
  norm_num
  ring

theorem integral (φ : R →+* K) (H : R) (b : K) (hb : φ H * b = 1)
    (z : Fin 3 → J R) {Q : J R} {L : ℕ} (hQ : small Q L) (hd : C (H^L) ∣ Q) :
    ∃ U : J R, MvPolynomial.map φ U = back φ b z Q := by
  classical
  have hc : (C b : J K) * C (φ H) = 1 := by rw [mul_comm, ← map_mul, hb, map_one]
  have hterm (e : Exp) (he : e ∈ Q.support) :
      ∃ T : J R, MvPolynomial.map φ T = back φ b z (monomial e (Q.coeff e)) := by
    obtain ⟨V,hV⟩ := hd
    have hcoeff : Q.coeff e = H^L * V.coeff e := by rw [hV,coeff_C_mul]
    let B := C (V.coeff e) * z 0 ^ e 0 * z 1 ^ e 1 * z 2 ^ e 2
    refine ⟨C (H^(L-wt e)) * B,?_⟩
    have hsplit : (C (φ H) : J K)^L =
        C (φ H) ^ wt e * C (φ H) ^ (L-wt e) := by
      rw [← pow_add, Nat.add_sub_of_le (hQ _ he)]
    have hpow : (C b : J K)^wt e * C (φ H)^wt e = 1 :=
      by rw [← mul_pow,hc,one_pow]
    have hmul := congrArg (fun x => x * (C (φ H) ^ (L-wt e) * MvPolynomial.map φ B)) hpow
    rw [back_monomial,hcoeff]
    simp only [B, map_mul, map_pow, MvPolynomial.map_C] at hmul ⊢
    rw [hsplit]
    linear_combination -hmul
  choose! T hT using hterm
  refine ⟨∑ e ∈ Q.support, T e,?_⟩
  rw [map_sum, Finset.sum_congr rfl hT, ← map_sum, ← Q.as_sum]

private theorem calc0 {a b : R} (h : a*b = 1) (x g : R) : a*(b*(x-g))+g=x := by
  linear_combination (x-g) * h
private theorem calc1 {a b : R} (h : a*b = 1) (x z d t : R) :
    a*(b^2*(x-t*z-a*d)) + t*(b*z) + d = b*x := by
  linear_combination (b*(x-t*z-a*d)-d) * h
private theorem calc2 {a b : R} (h : a*b = 1) (x z y e t u : R) :
    a*(b^3*(x-t*y-u*a*z-a^2*e)) + t*(b^2*y) + u*(b*z) + e = b^2*x := by
  linear_combination (b^2*(x-t*y-u*a*z-a^2*e)-u*b*z-(1+a*b)*e) * h

theorem back_fwd_x (φ : R →+* K) (H A B G D E : R) (b : K) (hb : φ H * b = 1)
    (i : Fin 3) :
    back φ b (nums H A B G D E) (fwd H A B G D E (MvPolynomial.X i)) = C b ^ i.val * MvPolynomial.X i := by
  have hc : (C (φ H) : J K) * C b = 1 := by rw [← map_mul, hb, map_one]
  fin_cases i <;>
    simp only [fwd, eval₂Hom_X', transform, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, back, map_add, map_mul,
      eval₂Hom_C, RingHom.comp_apply, nums, map_sub, MvPolynomial.map_X, MvPolynomial.map_C,
      map_pow] <;> norm_num
  · exact calc0 hc _ _
  · exact calc1 hc _ _ _ _
  · exact calc2 hc _ _ _ _ _ _

theorem back_fwd_coeff (φ : R →+* K) (H A B G D E : R) (b : K) (hb : φ H * b = 1)
    (P : J R) (e : Exp) :
    (back φ b (nums H A B G D E) (fwd H A B G D E P)).coeff e =
      b ^ idx e * φ (P.coeff e) := by
  classical
  have hm (m : Exp) (a : R) :
      back φ b (nums H A B G D E) (fwd H A B G D E (monomial m a)) =
      monomial m (b ^ idx m * φ a) := by
    have hC : back φ b (nums H A B G D E) (fwd H A B G D E (C a)) = C (φ a) := by
      simp only [fwd, back, eval₂Hom_C, RingHom.comp_apply]
    rw [mon_eq,mon_eq]
    simp only [map_mul, map_pow, back_fwd_x φ H A B G D E b hb, hC, idx, pow_add, pow_mul]
    norm_num
    ring
  conv_lhs => rw [P.as_sum, map_sum, map_sum, coeff_sum]
  simp_rw [hm,coeff_monomial]
  by_cases he : e ∈ P.support
  · simp [he]
  · simp [he,notMem_support_iff.mp he]

theorem div_of_fwd [IsDomain R] (H A B G D E : R) (hH : H ≠ 0)
    {P : J R} {L : ℕ} (hP : small P L) (hd : C (H ^ L) ∣ fwd H A B G D E P)
    (e : Exp) : H ^ idx e ∣ P.coeff e := by
  let φ := algebraMap R (FractionRing R)
  have hinj : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  let b := (φ H)⁻¹
  have hb : φ H * b = 1 := mul_inv_cancel₀ ((map_ne_zero_iff φ hinj).mpr hH)
  obtain ⟨Q,hQ⟩ := integral φ H b hb (nums H A B G D E) (fwd_small _ _ _ _ _ _ hP) hd
  refine ⟨Q.coeff e,hinj ?_⟩
  have h := congrArg (fun T : J (FractionRing R) => T.coeff e) hQ
  change (MvPolynomial.map φ Q).coeff e = _ at h
  rw [coeff_map,back_fwd_coeff _ _ _ _ _ _ _ _ hb] at h
  rw [map_mul,map_pow,h,← mul_assoc,← mul_pow,hb,one_pow,one_mul]

end
end Atlas71.Crop.Pole
end AgMerge_CropInverse

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop.Diag
noncomputable section
open Atlas71.Crop.Pole MvPolynomial Finset
open Koala6971.Order2 (grade2)
open scoped Classical Pointwise

/-- A term can only pick up contributions from terms above it in both
ordinary degree and derivative degree. -/
def above (d e : Exp) : Prop :=
  grade2 e ≤ grade2 d ∧ e 1 + e 2 ≤ d 1 + d 2

def top {R : Type*} [CommRing R] (P : J R) (e : Exp) : Prop :=
  ∀ d ∈ P.support, above d e → wt d ≤ wt e

variable {R : Type*} [CommRing R] {P Q : J R} {d e : Exp} {a b : R}
def lower (d : Exp) (P : J R) : Prop :=
  ∀ e ∈ P.support, above d e ∧ wt e < wt d

def lead (d : Exp) (a : R) (P : J R) : Prop :=
  ∃ Q : J R, P = monomial d a + Q ∧ lower d Q

lemma lower_add (hp : lower d P) (hq : lower d Q) : lower d (P + Q) := by
  intro e he
  rcases mem_union.mp (support_add he) with h | h
  · exact hp _ h
  · exact hq _ h

lemma lower_mul (hp : lower d P) (hq : lower e Q) : lower (d+e) (P*Q) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have hm := hp _ hu
  have hn := hq _ hv
  simp only [above,grade2,wt,Finsupp.add_apply] at hm hn ⊢
  omega

lemma lower_monomial (hp : lower d P) (e : Exp) (b : R) :
    lower (d+e) (P*monomial e b) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have he : v = e := mem_singleton.mp (support_monomial_subset hv)
  subst v
  have hm := hp _ hu
  simp only [above,grade2,wt,Finsupp.add_apply] at hm ⊢
  omega

lemma lead_mul (hp : lead d a P) (hq : lead e b Q) : lead (d+e) (a*b) (P*Q) := by
  obtain ⟨p,rfl,hp⟩ := hp
  obtain ⟨q,rfl,hq⟩ := hq
  refine ⟨p*monomial e b + q*monomial d a + p*q,?_,?_⟩
  · rw [← monomial_mul_monomial]
    ring
  · apply lower_add _ (lower_mul hp hq)
    apply lower_add (lower_monomial hp e b)
    rw [add_comm d]
    exact lower_monomial hq _ _

lemma lead_pow (h : lead d a P) (n : ℕ) : lead (n • d) (a^n) (P^n) := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero,pow_zero]
    exact ⟨0,by rw [add_zero];rfl,by simp [lower]⟩
  | succ n ih =>
    rw [succ_nsmul,pow_succ,pow_succ]
    exact lead_mul ih h

lemma lower_c (d : Exp) (b : R) (h : 0 < wt d) : lower d (C b) := by
  intro x hx
  have he : x = 0 := mem_singleton.mp (support_monomial_subset hx)
  subst x
  simp [above,grade2,wt] at h ⊢
  exact h

lemma lower_cx (d : Exp) (j : Fin 3) (b : R)
    (h : above d (Finsupp.single j 1)) (h' : wt (Finsupp.single j 1) < wt d) :
    lower d (C b * MvPolynomial.X j) := by
  intro x hx
  rw [MvPolynomial.X,C_mul_monomial] at hx
  have he : x = Finsupp.single j 1 := mem_singleton.mp (support_monomial_subset hx)
  exact he.symm ▸ show above d (Finsupp.single j 1) ∧ wt (Finsupp.single j 1) < wt d from ⟨h,h'⟩

lemma transform_lead (H A B G D E : R) (i : Fin 3) :
    lead (Finsupp.single i 1) H (transform H A B G D E i) := by
  have hX (j : Fin 3) : C H * MvPolynomial.X j = monomial (Finsupp.single j 1) H := by
    rw [MvPolynomial.X,C_mul_monomial,mul_one]
  fin_cases i
  · change lead (Finsupp.single 0 1) H (transform H A B G D E 0)
    refine ⟨C G,?_,lower_c _ _ (by norm_num [wt,Finsupp.single_apply])⟩
    change C H * MvPolynomial.X 0 + C G = _
    rw [hX]
  · change lead (Finsupp.single 1 1) H (transform H A B G D E 1)
    refine ⟨C A * MvPolynomial.X 0 + C D,?_,
      lower_add (lower_cx _ _ _ (by norm_num [above,grade2,Finsupp.single_apply]) (by norm_num [wt,Finsupp.single_apply])) (lower_c _ _ (by norm_num [wt,Finsupp.single_apply]))⟩
    change C H * MvPolynomial.X 1 + C A * MvPolynomial.X 0 + C D = _
    rw [hX,add_assoc]
  · change lead (Finsupp.single 2 1) H (transform H A B G D E 2)
    refine ⟨C A * MvPolynomial.X 1 + C B * MvPolynomial.X 0 + C E,?_,
      lower_add (lower_add (lower_cx _ _ _ (by norm_num [above,grade2,Finsupp.single_apply]) (by norm_num [wt,Finsupp.single_apply]))
        (lower_cx _ _ _ (by norm_num [above,grade2,Finsupp.single_apply]) (by norm_num [wt,Finsupp.single_apply]))) (lower_c _ _ (by norm_num [wt,Finsupp.single_apply]))⟩
    change C H * MvPolynomial.X 2 + C A * MvPolynomial.X 1 + C B * MvPolynomial.X 0 + C E = _
    simp only [hX,add_assoc]

lemma monomial_lead (H A B G D E : R) (d : Exp) (a : R) :
    lead d (H^grade2 d * a) (fwd H A B G D E (monomial d a)) := by
  have hc : lead (0 : Exp) a (C a) := ⟨0,by rw [add_zero];rfl,by simp [lower]⟩
  have hp := lead_mul (lead_mul (lead_mul hc (lead_pow (transform_lead H A B G D E 0) (d 0)))
    (lead_pow (transform_lead H A B G D E 1) (d 1))) (lead_pow (transform_lead H A B G D E 2) (d 2))
  have hd : 0 + d 0 • (Finsupp.single (0 : Fin 3) (1:ℕ)) +
      d 1 • Finsupp.single 1 1 + d 2 • Finsupp.single 2 1 = d := by
    ext j
    fin_cases j <;> simp [Finsupp.single_apply]
  rw [hd,show a*H^d 0*H^d 1*H^d 2 = H^grade2 d*a by simp only [grade2,pow_add];ring] at hp
  rw [mon_eq]
  simp only [fwd,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
  exact hp

lemma top_coeff (H A B G D E : R) (P : J R) (e : Exp) (he : e ∈ P.support) (ht : top P e) :
    (fwd H A B G D E P).coeff e = H^grade2 e * P.coeff e := by
  have hterm (d : Exp) (hd : d ∈ P.support) :
      (fwd H A B G D E (monomial d (P.coeff d))).coeff e =
        if d = e then H^grade2 d * P.coeff d else 0 := by
    obtain ⟨Q,hQ,hq⟩ := monomial_lead H A B G D E d (P.coeff d)
    have hn : e ∉ Q.support := by
      intro h
      obtain ⟨ha,hb⟩ := hq _ h
      exact (ht _ hd ha).not_gt hb
    rw [hQ,MvPolynomial.coeff_add,notMem_support_iff.mp hn,add_zero,coeff_monomial]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  rw [Finset.sum_congr rfl hterm]
  simp [he]

end
end Atlas71.Crop.Diag
