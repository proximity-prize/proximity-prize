import ProximityPrize.SubmissionLower.CropWeight
set_option Elab.async false
set_option linter.all false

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
