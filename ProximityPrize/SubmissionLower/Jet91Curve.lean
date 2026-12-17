import ProximityPrize.SubmissionLower.Jet91Valid
import ProximityPrize.SubmissionLower.Jet91Diagonal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
noncomputable section
open K1_13 (Shape)
open K1_13_6 K1_13_6_2 PolyCycle91 MvPolynomial Finset
open K1_13_6_2_4_1 (Grade)
open scoped Pointwise

private theorem span_fun (S : Set GeoJets5) [Finite S] (h0:1∈S) (P : Ideal GeoJets5) :
    affineHilbertFunction (P.comap (diagonalMap S)) 1 =
    Module.finrank GeoField ((Submodule.span GeoField S).map (Ideal.Quotient.mkₐ GeoField P).toLinearMap) := by
  let I := P.comap (diagonalMap S)
  change Module.finrank GeoField
      ((restrictTotalDegree S GeoField 1).map (Ideal.Quotient.mkₐ GeoField I).toLinearMap) = _
  rw [K1_13_6_2_4_1_2.quotient_image_finrank (restrictTotalDegree S GeoField 1) I P
       (diagonalMap S) le_rfl (fun _ _ h=>h), PolyCycle91.affine_image S h0, pow_one]

theorem mixedDegree_scale4_curve (B : PolyCycle91.Family) [∀ i, Finite (B i)]
    (h0 : ∀ i, 1 ∈ B i) (m : ℕ) (hm : 1 ≤ m)
    (B' : PolyCycle91.Family) [∀ i, Finite (B' i)]
    (hB'_ne : ∀ i : Fin 5, i ≠ 4 → B' i = B i)
    (h0' : ∀ i, 1 ∈ B' i)
    (hB'_4 : Submodule.span GeoField (B' 4) = (Submodule.span GeoField (B 4)) ^ m)
    (P : Ideal K1_13_6_2.GeoJets5) (hdim : K1_13_6_2_4.DimLE P 1) :
    PolyCycle91.mixedDegree B' P {4} = (m : ℚ) * PolyCycle91.mixedDegree B P {4} := by
  classical
  let scale4 (t : K1_13_6_2_4_1.Grade) : K1_13_6_2_4_1.Grade :=
    Finsupp.equivFunOnFinite.symm (fun i => if i = 4 then m * t 4 else t i)
  have hscale4_apply (t : K1_13_6_2_4_1.Grade) (i : Fin 5) :
      scale4 t i = if i = 4 then m * t 4 else t i := by
    simp [scale4]

  have hdiag_eq (t : Grade) :
      Submodule.span GeoField (diagonalProducts B' t) =
        Submodule.span GeoField (diagonalProducts B (scale4 t)) := by
    rw [diagonal_eq B' h0',diagonal_eq B h0,Fin.prod_univ_five,Fin.prod_univ_five]
    simp only [← Submodule.span_mul_span, ← Submodule.span_pow,hB'_4,hB'_ne 0 (by decide),
      hB'_ne 1 (by decide),hB'_ne 2 (by decide),hB'_ne 3 (by decide),← pow_mul,hscale4_apply]
    norm_num
  have one_diag (S:Family) (hs:∀i,1∈S i) (t:Grade) : 1∈diagonalProducts S t :=
    ⟨fun _ _ => 1, fun i _=>hs i, by simp⟩
  let hcounts := K1_13_6_2_4_1_1.proof
  have hdiag (t : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    PolyCycle91.diagonal_hilbert B h0 P t n
  have hdiag' (t : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    PolyCycle91.diagonal_hilbert B' h0' P t n
  obtain ⟨p, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts hcounts
    (PolyCycle91.Generator B) (PolyCycle91.slot B)
    (PolyCycle91.gradedIdeal B P) (PolyCycle91.gradedIdeal B P)
    (PolyCycle91.gradedIdeal_homogeneous B P) (PolyCycle91.gradedIdeal_homogeneous B P) le_rfl
  obtain ⟨p', _, hp', _, _⟩ := K1_13_6_2_4_1.forms_of_counts hcounts
    (PolyCycle91.Generator B') (PolyCycle91.slot B')
    (PolyCycle91.gradedIdeal B' P) (PolyCycle91.gradedIdeal B' P)
    (PolyCycle91.gradedIdeal_homogeneous B' P) (PolyCycle91.gradedIdeal_homogeneous B' P) le_rfl
  have hdp : p.totalDegree ≤ 1 := PolyCycle91.gradedIdeal_degree_le B P hdim hp hdiag
  have hdp' : p'.totalDegree ≤ 1 := PolyCycle91.gradedIdeal_degree_le B' P hdim hp' hdiag'

  have hlin_diff (q : K1_13_6_2_4_1.Form) (hq : q.totalDegree ≤ 1) (x y : Fin 5 → ℚ) :
      MvPolynomial.eval x q - MvPolynomial.eval y q =
        ∑ i : Fin 5, q.coeff (Finsupp.single i 1) * (x i - y i) := by
    have hev (z : Fin 5 → ℚ) :
        MvPolynomial.eval z q = q.coeff 0 + ∑ i : Fin 5, q.coeff (Finsupp.single i 1) * z i := by
      conv_lhs => rw [q.as_sum, map_sum]
      let S0 : Finset (Fin 5 →₀ ℕ) := insert (0 : Fin 5 →₀ ℕ) (Finset.univ.image (fun i : Fin 5 => Finsupp.single i 1))
      have hsub : q.support ⊆ S0 := by
        intro u hu
        have hdeg : u.sum (fun _ e => e) ≤ 1 := (Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s.sum fun _ e => e) hu).trans hq
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
        by_cases hu0 : u = 0
        · subst hu0; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          have hex : ∃ i : Fin 5, 1 ≤ u i := by
            by_contra hall; push Not at hall
            exact hu0 (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (by have := hall i; omega))
          obtain ⟨i, hi⟩ := hex
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
          ext j
          by_cases hji : j = i
          · subst hji
            have hle_i : u j ≤ ∑ k : Fin 5, u k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            simp only [Finsupp.single_eq_same]; omega
          · have hpair : u i + u j ≤ ∑ k : Fin 5, u k := by
              have h1 : ∑ k ∈ ({i, j} : Finset (Fin 5)), u k ≤ ∑ k ∈ (Finset.univ : Finset (Fin 5)), u k :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              rw [Finset.sum_pair (Ne.symm hji)] at h1; exact h1
            rw [Finsupp.single_eq_of_ne hji]; omega
      rw [Finset.sum_subset hsub (fun u _ hu => by
        rw [MvPolynomial.notMem_support_iff.mp hu, map_zero, map_zero])]
      have h0not : (0 : Fin 5 →₀ ℕ) ∉ Finset.univ.image (fun i : Fin 5 => Finsupp.single i 1) := by
        intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have := congrArg (fun u : Fin 5 →₀ ℕ => u i) hi; simp at this
      rw [Finset.sum_insert h0not, MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
      congr 1
      rw [Finset.sum_image (fun i _ j _ hij => by
        by_contra hne
        have := congrArg (fun u : Fin 5 →₀ ℕ => u i) hij
        simp [Finsupp.single_apply, hne] at this)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [MvPolynomial.eval_monomial]
    rw [hev x, hev y]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

  have ⟨N₀, hN₀⟩ := hp
  have ⟨N₀', hN₀'⟩ := hp'
  let N : ℕ := max N₀ N₀' + 1
  let t₁ : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun _ => N)
  let t₂ : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun i => if i = 4 then N + 1 else N)
  have heq_eval (t : K1_13_6_2_4_1.Grade) (ht : ∀ i : Fin 5, N ≤ t i) :
      MvPolynomial.eval (fun i => (t i : ℚ)) p' = MvPolynomial.eval (fun i => ((scale4 t i : ℕ) : ℚ)) p := by
    have h1 : ∀ i, N₀' ≤ t i := fun i => (by omega : N₀' ≤ N).trans (ht i)
    have h2 : ∀ i, N₀ ≤ scale4 t i := fun i => by
      rw [hscale4_apply]
      by_cases hi : i = 4
      · rw [if_pos hi]; exact (by omega : N₀ ≤ N).trans ((ht 4).trans (Nat.le_mul_of_pos_left _ (by omega)))
      · rw [if_neg hi]; exact (by omega : N₀ ≤ N).trans (ht i)
    rw [hN₀' t h1, hN₀ (scale4 t) h2]
    dsimp only
    apply congrArg (fun n : ℕ => (n : ℚ))
    have hpos : ∀ j, 0 < t j := fun j => (by omega : 0 < N).trans_le (ht j)
    have hpos_s : ∀ j, 0 < scale4 t j := fun j => by
      rw [hscale4_apply]; split_ifs
      · exact Nat.mul_pos (by omega) (hpos 4)
      · exact hpos j
    have ha := hdiag' t hpos 1
    have hb := hdiag (scale4 t) hpos_s 1
    rw [one_smul] at ha hb
    rw [ha, hb]
    change MvPolynomial.affineHilbertFunction (P.comap (diagonalMap (diagonalProducts B' t))) 1 =
      MvPolynomial.affineHilbertFunction (P.comap (diagonalMap (diagonalProducts B (scale4 t)))) 1
    rw [span_fun _ (one_diag B' h0' _),span_fun _ (one_diag B h0 _),hdiag_eq]
  have ht₁ : ∀ i : Fin 5, N ≤ t₁ i := fun i => by simp [t₁]
  have ht₂ : ∀ i : Fin 5, N ≤ t₂ i := fun i => by simp [t₂]; split_ifs <;> omega
  have hdiff : MvPolynomial.eval (fun i => (t₂ i : ℚ)) p' - MvPolynomial.eval (fun i => (t₁ i : ℚ)) p' =
      MvPolynomial.eval (fun i => ((scale4 t₂ i : ℕ) : ℚ)) p - MvPolynomial.eval (fun i => ((scale4 t₁ i : ℕ) : ℚ)) p := by
    rw [heq_eval t₂ ht₂, heq_eval t₁ ht₁]
  rw [hlin_diff p' hdp', hlin_diff p hdp] at hdiff
  have hlhs : (∑ i : Fin 5, p'.coeff (Finsupp.single i 1) * ((t₂ i : ℚ) - (t₁ i : ℚ))) =
      p'.coeff (Finsupp.single (4 : Fin 5) 1) := by
    rw [Finset.sum_eq_single (4 : Fin 5)]
    · simp [t₁, t₂]
    · intro i _ hi; simp [t₁, t₂, hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrhs : (∑ i : Fin 5, p.coeff (Finsupp.single i 1) * (((scale4 t₂ i : ℕ) : ℚ) - ((scale4 t₁ i : ℕ) : ℚ))) =
      (m : ℚ) * p.coeff (Finsupp.single (4 : Fin 5) 1) := by
    rw [Finset.sum_eq_single (4 : Fin 5)]
    · have h41 : t₁ 4 = N := by simp [t₁]
      have h42 : t₂ 4 = N + 1 := by simp [t₂]
      rw [hscale4_apply, hscale4_apply, if_pos rfl, if_pos rfl, h41, h42]
      push_cast; ring
    · intro i _ hi; simp [hscale4_apply, hi, t₁, t₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs, hrhs] at hdiff
  have hsq : K1_13_6_2_4_1.squarefree ({4} : Finset (Fin 5)) = Finsupp.single (4 : Fin 5) 1 := by
    simp [K1_13_6_2_4_1.squarefree, K1_13_6_2_4_1.unitGrade]
  rw [PolyCycle91.mixedDegree_eq B' P {4} hp' hdiag',
    PolyCycle91.mixedDegree_eq B P {4} hp hdiag, hsq, hdiff]
  ring

theorem base_unit91 (A : Shape) : Base A (1:GeoJets5) := by
  intro m hm
  have he : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset
    (show m ∈ (MvPolynomial.C (1:GeoField) : GeoJets5).support by simpa using hm))
  subst m
  simp

theorem section_low {A : Shape} {a : GeoJets5} {W : Wide} {D : GeoJets5}
    (h : ∀m∈D.support,Contact83Low48BentLattice.Allowed (W.L,W.u) m) :
    D ∈ Submodule.span GeoField (band A a W) := by
  rw [← D.support_sum_monomial_coeff]
  apply Submodule.sum_mem
  intro m hm
  obtain ⟨hb,hj,ht,hu⟩ := h m hm
  have hv : m 4 ≤ W.u := hu
  have h0 : monomial m 1 ∈ band A a W := by
    refine ⟨m, ?_, ?_⟩
    · change Allowed A W m
      simp only [Allowed,Nat.sub_eq_zero_of_le hv,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      exact ⟨hb,hj,ht,hv.trans (Nat.le_add_right _ _)⟩
    · rw [twist,Nat.sub_eq_zero_of_le hv,Nat.mul_zero,pow_zero,mul_one]
  simpa only [smul_monomial, smul_eq_mul, mul_one] using
    (Submodule.smul_mem _ (D.coeff m) (Submodule.subset_span (R:=GeoField) h0))

open K1_13_6_2_4 (sectionIdeal Component OfDim pointIdeal)
def localSec (R : Family) (i:Fin 5) (C : Ideal GeoJets5) (D : GeoJets5) : Prop :=
  D ∈ Submodule.span GeoField (R i) ⊔ C.restrictScalars GeoField

theorem localSec.mono {R:Family} {i:Fin 5} {P Q:Ideal GeoJets5} {D:GeoJets5}
    (h:localSec R i P D) (pq:P≤Q) : localSec R i Q D :=
  sup_le_sup_left (show P.restrictScalars GeoField ≤ Q.restrictScalars GeoField from pq) _ h

theorem divisor_local (B : Family) [∀ i, Finite (B i)] {R : Family} (db:Doubled R B)
    (P : Ideal GeoJets5) (I : Finset (Fin 5)) (i:Fin 5)
    (hP : P.IsPrime) (hi : i ∉ I) (hd : OfDim P (I.card+1))
    (D:GeoJets5) (hD:localSec R i P D) (hprop : D ∉ P)
    {ι : Type} (S : Finset ι) (C : ι → Ideal GeoJets5) (w : ι → ℕ)
    (hinj : Set.InjOn C (S : Set ι)) (hcomp : ∀ a ∈ S, Component P D (C a) (w a)) :
    (∑ a ∈ S, (w a : ℚ) * mixedDegree B (C a) I) ≤ mixedDegree B P (insert i I) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hD
  change y∈P at hy
  have he : sectionIdeal P (x+y) = sectionIdeal P x := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        (Submodule.add_mem _ ((show Ideal.span {x} ≤ sectionIdeal P x from le_sup_right) (Ideal.mem_span_singleton_self x))
          ((show P ≤ sectionIdeal P x from le_sup_left) hy))
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      have hh := Submodule.sub_mem (sectionIdeal P (x+y))
        ((show Ideal.span {x+y} ≤ sectionIdeal P (x+y) from le_sup_right)
          (Ideal.mem_span_singleton_self _)) ((show P ≤ sectionIdeal P (x+y) from le_sup_left) hy)
      simpa only [add_sub_cancel_right] using hh
  have hx' : Section R i x := hx
  refine divisorBound B db.double_zero db.double_coordinates P I i hP hi hd x
    (db.section hx') (square_support db hx') (fun hh=>hprop (P.add_mem hh hy)) S C w hinj ?_
  intro b hb
  obtain ⟨hm,hl⟩ := hcomp b hb
  have H (J K : Ideal GeoJets5) (eq : J=K) (m:J.IsMinimalPrime (C b))
      (l:(w b : ℕ∞) ≤ K1_13_6_2_4.LengthAt J (C b) m.isPrime) :
      ∃ u:K.IsMinimalPrime (C b), (w b : ℕ∞) ≤ K1_13_6_2_4.LengthAt K (C b) u.isPrime := by
    subst K;exact ⟨m,l⟩
  obtain ⟨m,l⟩ := H _ _ he hm hl
  exact ⟨m,l⟩

theorem point_local {R B:Family} [∀ i, Finite (B i)] (db:Doubled R B)
    (C:Ideal GeoJets5) (hp:C.IsPrime) (hd:OfDim C 1)
    (U:Finset (Fin 5 → GeoField)) (hU:∀ z∈U,C≤pointIdeal z)
    (hs:U.card≤1 ∨ ∃ D,localSec R 4 C D ∧ D∉C ∧ ∀ z∈U,MvPolynomial.eval z D=0) :
    (U.card:ℚ) ≤ mixedDegree B C {4} := by
  apply point_bound db C hp hd U hU
  rcases hs with h|⟨D,s,p,e⟩
  · exact Or.inl h
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp s
  change y∈C at hy
  refine Or.inr ⟨x,hx,fun h => p (C.add_mem h hy),?_⟩
  intro z hz
  have h : MvPolynomial.eval z y = 0 := hU z hz hy
  simpa only [map_add,h,add_zero] using e z hz

def stretch (D:Fin 5→Wide) : Fin 5→Wide :=
  fun i=>if i=4 then Scale 120 (D 4) else D i

theorem last_lam (p q r:Shape) :
    caps p q r 4 = lam p (K1_13.taylorLength - 3) := rfl
theorem last_ok (p q r:Shape) (ht:2≤p.t) (hb:p.j≤p.b) (hj:3*p.t+3≤p.j) :
    Valid (delta p) (caps p q r 4) :=
  valid_lam hb hj ht (k := K1_13.taylorLength - 3) (by decide)
theorem last_max (p q r:Shape) :
    1 ≤ (caps p q r 4).u ∧ 1 ≤ (caps p q r 4).L.b ∧
    4 ≤ (caps p q r 4).L.j ∧ 2 ≤ (caps p q r 4).L.t := by
  rw [last_lam]
  simp only [lam,Contact83Low48BentSupport.lifted]
  omega

theorem caps_doubled {p:Shape} {a:GeoJets5} (ha:Base (delta p) a) (q r:Shape) :
    Doubled (raws (delta p) a (caps p q r)) (forms (delta p) a (caps p q r)) := by
  obtain ⟨hu,hb,hj,ht⟩ := last_max p q r
  exact doubled ha _ hu hb hj ht
theorem stretch_doubled {p:Shape} {a:GeoJets5} (ha:Base (delta p) a) (q r:Shape) :
    Doubled (raws (delta p) a (stretch (caps p q r))) (forms (delta p) a (stretch (caps p q r))) := by
  obtain ⟨hu,hb,hj,ht⟩ := last_max p q r
  apply doubled ha
  all_goals simp only [stretch,ite_true,Scale,Shape.scale];omega
theorem stretch_curve {p:Shape} {a:GeoJets5} (ha:Base (delta p) a)
    (ht:2≤p.t) (hb:p.j≤p.b) (hj:3*p.t+3≤p.j) (q r:Shape)
    (P : Ideal GeoJets5) (hdim : K1_13_6_2_4.DimLE P 1) :
    mixedDegree (forms (delta p) a (stretch (caps p q r))) P {4} =
    (120:ℚ)*mixedDegree (forms (delta p) a (caps p q r)) P {4} := by
  refine mixedDegree_scale4_curve _ (form_unit _ _ _) 120 (by decide)
    _ (fun i hi=>by simp [forms,stretch,hi]) (form_unit _ _ _) ?_ _ hdim
  simp only [forms,stretch,ite_true]
  exact (pow_eq ha (last_ok p q r ht hb hj) 120).symm






end
end Jet91

