import ProximityPrize.SubmissionLower.LegacyPart132
import ProximityPrize.SubmissionLower.LegacyPart096
import ProximityPrize.SubmissionLower.LegacyPart103
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewRees71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
theorem power_mul (hx : x ∈ V^m) (hy : y ∈ V^n) : x*y ∈ V^(m+n) := by
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy
theorem power_mono (h : 1 ∈ V) (hm : m ≤ n) : V^m ≤ V^n := by
  induction hm with
  | refl => exact le_rfl
  | @step l h' ih =>
    rw [pow_succ]
    exact fun x hx => by simpa using Submodule.mul_mem_mul (ih hx) h
def gradedSpan (E : Type) [Field E] [Algebra E F] (s : Set F) : Subalgebra E (Polynomial F) :=
  Algebra.adjoin E (monomial 1 '' s)
theorem graded_noetherian (E : Type) [Field E] [Algebra E F] (hs : s.Finite) :
    IsNoetherianRing (gradedSpan E s) :=
  isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,hs.image (monomial 1),rfl⟩)
theorem graded_coeff {p : Polynomial F} (hp : p ∈ gradedSpan E s) (i : ℕ) :
    p.coeff i ∈ (Submodule.span E s)^i := by
  induction hp using Algebra.adjoin_induction generalizing i with
  | mem p hp =>
    obtain ⟨y,hy,rfl⟩ := hp
    rw [coeff_monomial,Finsupp.single_apply]
    split_ifs with h
    · subst i
      rw [pow_one]
      exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
  | algebraMap a =>
    rw [Polynomial.algebraMap_apply,coeff_C]
    split_ifs with h
    · subst i
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨a,rfl⟩
    · exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    rw [coeff_add]
    exact Submodule.add_mem _ (hp i) (hq i)
  | mul p q _ _ hp hq =>
    rw [coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨a,b⟩ h
    rw [←mem_antidiagonal.mp h]
    exact power_mul (hp a) (hq b)
theorem graded_monomial (hx : x ∈ (Submodule.span E s)^n) :
    monomial n x ∈ gradedSpan E s := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    exact (gradedSpan E s).algebraMap_mem a
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C:=fun z => monomial (n+1) z ∈ gradedSpan E s) hx ?_ ?_
    · intro x hx y hy
      rw [←monomial_mul_monomial]
      refine Subalgebra.mul_mem _ (ih hx) ?_
      induction hy using Submodule.span_induction with
      | mem y hy => exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
      | zero => rw [map_zero];exact Subalgebra.zero_mem _
      | add _ _ _ _ hu hv => rw [map_add];exact Subalgebra.add_mem _ hu hv
      | smul r y _ hy =>
        rw [Algebra.smul_def,←C_mul_monomial]
        exact Subalgebra.mul_mem _ ((gradedSpan E s).algebraMap_mem r) hy
    · intro _ _ hx hy; rw [map_add];exact Subalgebra.add_mem _ hx hy
end Dew71
end
end

/- AtlasDewDrop71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
theorem power_drop_mul (h : ∀ z ∈ V, z*x ∈ V^m)
    (hy : y ∈ V^(n+1)) : y*x ∈ V^(n+m) := by
  rw [pow_succ] at hy
  refine Submodule.mul_induction_on (C:=fun z => z*x ∈ V^(n+m)) hy ?_ ?_
  · intro a ha b hb
    rw [mul_assoc]
    exact power_mul ha (h b hb)
  · intro _ _ ha hb;rw [add_mul];exact add_mem ha hb
def stuck (E : Type) [Field E] [Algebra E F] (s : Set F) : Set (gradedSpan E s) :=
  {p | ∃ m x, x ≠ 0 ∧ p.val = monomial m x ∧
    ∀ z ∈ Submodule.span E s,z*x ∈ (Submodule.span E s)^m}
theorem stuck_product {p q : gradedSpan E s} (hp : p ∈ stuck E s)
    (hn : p.val.natDegree ≤ n) :
    (q.val * p.val).coeff (n+1) ∈ (Submodule.span E s)^n := by
  obtain ⟨m,x,hx,he,hg⟩ := hp
  rw [he,natDegree_monomial_eq _ hx] at hn
  have ha := power_drop_mul hg (graded_coeff q.property (n-m+1))
  rw [Nat.sub_add_cancel hn] at ha
  change (q.val * p.val).coeff (n+1) ∈ _
  rw [he,show n+1=n-m+1+m by omega,coeff_mul_monomial]
  exact ha
theorem power_drop (E : Type) [Field E] [Algebra E F] (hs : s.Finite) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ x ∈ (Submodule.span E s)^(n+1),
      (∀ z ∈ Submodule.span E s, z*x ∈ (Submodule.span E s)^(n+1)) →
      x ∈ (Submodule.span E s)^n := by
  letI := graded_noetherian E hs
  let R := gradedSpan E s
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=R) (stuck E s)).mp
    (Ideal.fg_of_isNoetherianRing _)
  refine ⟨t.sup (fun p => p.val.natDegree),fun n hn x hx hz => ?_⟩
  by_cases h : x = 0
  · rw [h]; exact zero_mem _
  let p : R := ⟨_,graded_monomial hx⟩
  have hh : p ∈ Submodule.span R (t : Set R) := by
    rw [←he]
    exact Submodule.subset_span (show p ∈ stuck E s from ⟨n+1,x,h,rfl,hz⟩)
  have aux (g : R) (hg : g ∈ Submodule.span R (t : Set R)) :
      ∀ q : R, (q.val*g.val).coeff (n+1) ∈ (Submodule.span E s)^n := by
    induction hg using Submodule.span_induction with
    | mem g hg => exact fun q => stuck_product (ht hg) ((le_sup hg).trans hn)
    | zero =>
      intro q
      rw [Subalgebra.coe_zero,mul_zero,coeff_zero]
      exact zero_mem _
    | add g f _ _ hg hf =>
      intro q
      rw [Subalgebra.coe_add,mul_add,coeff_add]
      exact add_mem (hg q) (hf q)
    | smul r g _ hg =>
      intro q
      rw [smul_eq_mul,Subalgebra.coe_mul,←mul_assoc]
      exact hg (q*r)
  have hh' := aux p hh 1
  change (1 * monomial (n+1) x).coeff (n+1) ∈ _ at hh'
  rwa [one_mul,coeff_monomial,Finsupp.single_eq_same] at hh'
end Dew71
end
end

/- AtlasDewMcCoy71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {G H : Polynomial F} {l : ℕ}
theorem diagonal_mem (hg : ∀ i, G.coeff i ∈ V)
    (hp : ∀ i, (G * H).coeff i ∈ V^(n+1))
    (hh : ∀ b, j < b → H.coeff b ∈ V^n)
    (hi : ∀ a, i < a → ∀ b, G.coeff a * H.coeff b ∈ V^(n+1)) :
    G.coeff i * H.coeff j ∈ V^(n+1) := by
  have hb := hp (i+j)
  rw [coeff_mul,←sum_erase_add _ _ (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl)] at hb
  suffices ∑ p ∈ (antidiagonal (i+j)).erase (i,j), G.coeff p.1 * H.coeff p.2 ∈ V^(n+1) by
    simpa only [add_sub_cancel_left] using sub_mem hb this
  apply Submodule.sum_mem
  rintro ⟨a,b⟩ h
  obtain ⟨hne,hab⟩ := mem_erase.mp h
  have he : a+b=i+j := mem_antidiagonal.mp hab
  rcases lt_or_ge i a with ha|ha
  · exact hi a ha b
  have hj : j < b := by
    by_contra! h
    exact hne (Prod.ext (by change a=i;omega) (by change b=j;omega))
  rw [mul_comm]
  have := power_mul (hh _ hj) (show G.coeff a ∈ V^1 by rw [pow_one];exact hg a)
  exact this
theorem filtration_divide (hg : ∀ i, G.coeff i ∈ V)
    (hd : ∀ n ≥ l, ∀ z : F, (∀ i, G.coeff i*z ∈ V^(n+1)) → z ∈ V^n)
    (hn : l ≤ n) (hp : ∀ i, (G * H).coeff i ∈ V^(n+1)) (j : ℕ) :
    H.coeff j ∈ V^n := by
  suffices h : ∀ t m, l ≤ m → ∀ P : Polynomial F,
      (∀ i, (G*P).coeff i ∈ V^(m+1)) →
      (∀ i ≥ t, P.coeff i ∈ V^m) → ∀ i,P.coeff i ∈ V^m by
    exact h (H.natDegree+1) n hn H hp
      (fun i hi => by rw [coeff_eq_zero_of_natDegree_lt hi];exact zero_mem _) j
  intro t
  induction t with
  | zero => exact fun _ _ _ _ h i => h i (Nat.zero_le i)
  | succ t ih =>
    intro m hm P hp hh
    refine ih m hm P hp ?_
    intro j hj
    rcases eq_or_lt_of_le hj with rfl|hj'
    · by_contra hne
      have hex : ∃ i, G.coeff i*P.coeff t ∉ V^(m+1) := by
        by_contra! h
        exact hne (hd _ hm _ h)
      let s := G.support.filter (fun a => ∃ b, G.coeff a * P.coeff b ∉ V^(m+1))
      have hs : s.Nonempty := by
        obtain ⟨i,hi⟩ := hex
        exact ⟨i,mem_filter.mpr ⟨mem_support_iff.mpr fun h =>
          hi (by rw [h,zero_mul];exact zero_mem _),t,hi⟩⟩
      let i := s.max' hs
      have hi (a : ℕ) (ha : i < a) (b : ℕ) : G.coeff a * P.coeff b ∈ V^(m+1) := by
        by_contra hn
        exact ha.not_ge (le_max' s _ (mem_filter.mpr ⟨mem_support_iff.mpr fun h =>
          hn (by rw [h,zero_mul];exact zero_mem _),b,hn⟩))
      have ht := diagonal_mem (i:=i) (j:=t) hg hp hh hi
      have hm' {b : F} {r : ℕ} (hb : b ∈ V^r) : G.coeff i * b ∈ V^(r+1) := by
        rw [pow_succ']
        exact Submodule.mul_mem_mul (hg i) hb
      have hp' (a : ℕ) : (G*(C (G.coeff i)*P)).coeff a ∈ V^(m+1+1) := by
        rw [mul_left_comm,coeff_C_mul]
        exact hm' (hp a)
      have hh' (a : ℕ) (ha : t ≤ a) : (C (G.coeff i)*P).coeff a ∈ V^(m+1) := by
        rw [coeff_C_mul]
        rcases eq_or_lt_of_le ha with rfl|ha'
        · exact ht
        exact hm' (hh _ ha')
      obtain ⟨b,hb⟩ := (mem_filter.mp (max'_mem s hs)).2
      have h' := ih (m+1) (Nat.le.step hm) _ hp' hh' b
      rw [coeff_C_mul] at h'
      exact hb h'
    · exact hh _ hj'
end Dew71
end
end

/- AtlasDewFold71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {P : Polynomial (Polynomial F)} {J : ℕ}
def folded (J : ℕ) : Polynomial (Polynomial F) →+* Polynomial F :=
  evalRingHom (Polynomial.X^J)
theorem folded_sum (J : ℕ) (hn : P.natDegree < n) :
    folded J P = ∑ i ∈ range n, P.coeff i * Polynomial.X ^ (J*i) := by
  change eval _ _ = _
  rw [eval_eq_sum_range' hn]
  simp_rw [pow_mul]
theorem folded_keep (J : ℕ) (h : ∀ i j,(P.coeff i).coeff j ∈ V) (l : ℕ) :
    (folded J P).coeff l ∈ V := by
  rw [folded_sum J (Nat.lt_succ_self _),finsetSum_coeff]
  apply Submodule.sum_mem
  intro i _
  rw [coeff_mul_X_pow']
  split_ifs
  · exact h i _
  · exact zero_mem _
theorem folded_read (h : ∀ i, (P.coeff i).natDegree < J) (i j : ℕ) (hj : j < J) :
    (folded J P).coeff (j+J*i) = (P.coeff i).coeff j := by
  rw [folded_sum J (show P.natDegree < P.natDegree+i+1 by omega),finsetSum_coeff,
    sum_eq_single i,coeff_mul_X_pow]
  · intro l _ hne
    rw [coeff_mul_X_pow']
    split_ifs with hl
    · have hlt : l < i := by
        by_contra! hn
        have h' := Nat.mul_le_mul_left J (show i+1 ≤ l by omega)
        rw [Nat.mul_succ] at h'
        omega
      have h' := Nat.mul_le_mul_left J hlt
      rw [Nat.mul_succ] at h'
      exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (h l) (by omega))
    · rfl
  · exact fun h' => (h' (mem_range.mpr (by omega))).elim
theorem folded_bound (P : Polynomial (Polynomial F)) :
    ∃ J : ℕ, ∀ i, (P.coeff i).natDegree < J := by
  refine ⟨(P.support.sup fun i => (P.coeff i).natDegree)+1,fun i => ?_⟩
  by_cases hi : i ∈ P.support
  · exact Nat.lt_succ_of_le (le_sup (f:=fun i => (P.coeff i).natDegree) hi)
  rw [notMem_support_iff.mp hi,natDegree_zero]
  omega
end Dew71
end
end

/- AtlasDewFiberLine71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {A B : Polynomial F} {J : ℕ}
def entries (A B : Polynomial F) : Set F :=
  Set.range A.coeff ∪ Set.range B.coeff
def tableSpace (E : Type) [Field E] [Algebra E F] (A B : Polynomial F) :=
  Submodule.span E (entries A B)
theorem finite_entries (A B : Polynomial F) : (entries A B).Finite := by
  have h (P : Polynomial F) : (Set.range P.coeff).Finite := by
    apply (Set.finite_singleton (0:F) |>.union (P.support.finite_toSet.image P.coeff)).subset
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ P.support
    · exact Or.inr ⟨i,hi,rfl⟩
    exact Or.inl (notMem_support_iff.mp hi)
  exact (h A).union (h B)
def fiberLine (A B : Polynomial F) : Polynomial (Polynomial F) :=
  C A - C B * Polynomial.X
theorem fold_line (A B : Polynomial F) (J : ℕ) :
    folded J (fiberLine A B) = A - B * Polynomial.X^J := by
  change eval _ _ = _
  rw [fiberLine,eval_sub,eval_C,eval_mul,eval_C,eval_X]
theorem fold_line_cap (E : Type) [Field E] [Algebra E F] (A B : Polynomial F) (J i : ℕ) :
    (folded J (fiberLine A B)).coeff i ∈ tableSpace E A B := by
  rw [fold_line,coeff_sub,coeff_mul_X_pow']
  refine sub_mem (Submodule.subset_span (Or.inl ⟨i,rfl⟩ : A.coeff i ∈ entries A B)) ?_
  split_ifs
  · exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
  · exact zero_mem _
theorem fold_line_generate (h : A.natDegree < J) (x : F)
    (hx : ∀ i,(folded J (fiberLine A B)).coeff i*x ∈ V) :
    ∀ z ∈ tableSpace E A B,z*x ∈ V := by
  intro z hz
  rw [fold_line] at hx
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨i,rfl⟩|⟨i,rfl⟩
    · rcases lt_or_ge i J with hi|hi
      · have hg := hx i
        rwa [coeff_sub,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),sub_zero] at hg
      rw [coeff_eq_zero_of_natDegree_lt (h.trans_le hi),zero_mul]
      exact zero_mem _
    · have hg := hx (i+J)
      rw [coeff_sub,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt (h.trans_le (by omega)),
        zero_sub,neg_mul] at hg
      simpa using neg_mem hg
  | zero => rw [zero_mul];exact zero_mem _
  | add _ _ _ _ hu hv => rw [add_mul];exact add_mem hu hv
  | smul r u _ hu =>
    rw [smul_mul_assoc]
    exact V.smul_mem r hu
theorem fiber_divide (h1 : 1 ∈ tableSpace E A B) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ P : Polynomial (Polynomial F),
    (∀ i j, ((fiberLine A B * P).coeff i).coeff j ∈ (tableSpace E A B)^(n+1)) →
      ∀ i j, (P.coeff i).coeff j ∈ (tableSpace E A B)^n := by
  obtain ⟨l,hl⟩ := power_drop E (finite_entries A B)
  refine ⟨l,fun n hn P hp i j => ?_⟩
  obtain ⟨L,hL⟩ := folded_bound P
  let J := L + A.natDegree + j + 1
  have hJ : A.natDegree < J := by unfold J;omega
  rw [←folded_read (J:=J) (P:=P) (fun i => by unfold J;have := hL i;omega) i j
    (by unfold J;omega)]
  refine filtration_divide (fold_line_cap E A B J) ?_ hn ?_ _
  · intro n hn x hx
    have hh := fold_line_generate (V:=(tableSpace E A B)^(n+1)) hJ _ hx
    apply hl n hn _ _ hh
    simpa [tableSpace] using hh _ h1
  · rw [←map_mul]
    exact folded_keep _ hp
end Dew71
end
end

/- AtlasDewFiberRoot71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {A B : Polynomial F} {P : Polynomial (Polynomial F)}
theorem line_primitive (h : IsCoprime A B) : (fiberLine A B).IsPrimitive := by
  intro r hr
  have ha := (C_dvd_iff_dvd_coeff _ _).mp hr 0
  have hb := (C_dvd_iff_dvd_coeff _ _).mp hr 1
  apply h.isUnit_of_dvd'
  · simpa [fiberLine] using ha
  · simpa [fiberLine] using hb
theorem line_factor {H : Type} [Field H] [Algebra (Polynomial F) H]
    [IsFractionRing (Polynomial F) H] {u : H}
    (h : IsCoprime A B) (hb : B ≠ 0)
    (hu : algebraMap (Polynomial F) H B*u = algebraMap (Polynomial F) H A)
    (hp : P.eval₂ (algebraMap (Polynomial F) H) u = 0) :
    fiberLine A B ∣ P := by
  let κ := algebraMap (Polynomial F) H
  have hz : κ B ≠ 0 := (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hb
  have he : (fiberLine A B).map κ = C (-(κ B)) * (Polynomial.X-C u) := by
    rw [fiberLine,Polynomial.map_sub,map_C,Polynomial.map_mul,map_C,map_X,mul_sub,
      ←map_mul,neg_mul,hu,map_neg,map_neg]
    ring
  have hh : (Polynomial.X-C u) ∣ P.map κ :=
    dvd_iff_isRoot.mpr (show IsRoot (P.map κ) u by rw [eval₂_eq_eval_map] at hp;exact hp)
  apply (line_primitive h).dvd_of_fraction_map_dvd_fraction_map (K:=H)
  rw [he]
  obtain ⟨w,hw⟩ := (show C (-κ B) ∣ 1 from ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)).map (C (R:=H))).dvd)
  apply dvd_trans _ hh
  exact ⟨w,by rw [mul_right_comm,←hw,one_mul]⟩
theorem line_lead (hb : B ≠ 0) (hm : (fiberLine A B * P).natDegree ≤ m)
    (h : ∀ i j,(P.coeff i).coeff j ∈ V) :
    ∃ Q : Polynomial F, (∀ j,Q.coeff j ∈ V) ∧
      (fiberLine A B * P).coeff m = B * Q := by
  by_cases hp : P = 0
  · exact ⟨0,fun _ => by rw [coeff_zero];exact zero_mem _,by simp [hp]⟩
  have hB : (fiberLine A B).coeff 1 = -B := by simp [fiberLine]
  have he : 1 ≤ (fiberLine A B).natDegree :=
    le_natDegree_of_ne_zero (hB ▸ neg_ne_zero.mpr hb)
  have hg : fiberLine A B ≠ 0 := by
    intro hg
    exact (neg_ne_zero.mpr hb) (by rw [←hB,hg,coeff_zero])
  rw [natDegree_mul hg hp] at hm
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨-P.coeff m,fun j => by rw [coeff_neg];exact neg_mem (h _ _),?_⟩
    rw [fiberLine,sub_mul,mul_right_comm (C B),coeff_sub,coeff_C_mul,coeff_mul_X,
      coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m+1),
      mul_zero,zero_sub,mul_neg]
end Dew71
end
end

/- AtlasDewFresh71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
abbrev lifted (H : Type) [Field H] [Algebra (Polynomial F) H] : F →+* H :=
  (algebraMap (Polynomial F) H).comp C
def Fresh (E F L H : Type) [Field E] [Field F] [Field L] [Field H]
    [Algebra E F] [Algebra (Polynomial E) L] [Algebra (Polynomial F) H]
    [Algebra L H] : Prop :=
  ∀ p : Polynomial E,
    algebraMap L H (algebraMap (Polynomial E) L p) =
      algebraMap (Polynomial F) H (p.map (algebraMap E F))
def stretch (L H : Type) [Field L] [Field H] [Algebra (Polynomial F) H] [Algebra L H]
    (V : Submodule E F) : Submodule L H :=
  Submodule.span L (lifted H '' (V : Set F))
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
theorem clear_scalar [Finite I] (f : I → L) :
    ∃ d : Polynomial E, ν d ≠ 0 ∧ ∃ p : I → Polynomial E, ∀ i,ν (p i) = ν d * f i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial E)) f
  have h (i : I) : ∃ p : Polynomial E, ν p = ν d * f i := by
    obtain ⟨p,hp⟩ := hd i
    exact ⟨p,hp.trans (Algebra.smul_def ..)⟩
  choose p hp using h
  exact ⟨d,(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
    (nonZeroDivisors.ne_zero d.property),p,hp⟩
namespace Fresh
variable (h : Fresh E F L H)
include h in
theorem independent [Fintype I] {v : I → F} (hv : LinearIndependent E v) :
    LinearIndependent L (lifted H ∘ v) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc i
  obtain ⟨d,hd,p,hp⟩ := clear_scalar (E:=E) c
  have hh : ∑ j, (p j).map (algebraMap E F)*C (v j) = 0 := by
    apply (IsFractionRing.injective (Polynomial F) H)
    rw [map_sum,map_zero]
    have he := congrArg (fun a : H => λ₀ (ν d)*a) hc
    simp only [mul_sum,mul_zero,Algebra.smul_def,Function.comp_apply] at he
    refine Eq.trans (sum_congr rfl fun j _ => ?_) he
    rw [map_mul,←h,hp,map_mul,mul_assoc]
    rfl
  have hp0 : p i = 0 := by
    ext l
    rw [coeff_zero]
    apply hv (fun i => (p i).coeff l) _ i
    have hs := congrArg (fun P : Polynomial F => P.coeff l) hh
    simp only [finsetSum_coeff,coeff_mul_C,coeff_map,coeff_zero] at hs
    simpa only [Algebra.smul_def] using hs
  exact (mul_eq_zero.mp ((hp i).symm.trans (by rw [hp0,map_zero]))).resolve_left hd
end Fresh
end Dew71
end
end

/- AtlasDewDelta71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] (d : Derivation ℤ E E)
  {w : σ → ℕ} {n c : ℕ} {P : MvPolynomial σ E}
def cdiff (P : MvPolynomial σ E) : MvPolynomial σ E :=
  ∑ i ∈ P.support, monomial i (d (P.coeff i))
theorem cdiff_coeff (P : MvPolynomial σ E) (i : σ →₀ ℕ) :
    (cdiff d P).coeff i = d (P.coeff i) := by
  rw [cdiff,coeff_sum]
  by_cases h : i ∈ P.support
  · simp [coeff_monomial,h]
  have hh := not_not.mp (mt (mem_support_iff.mpr) h)
  simp [coeff_monomial,h,hh]
def coeffMap : MvPolynomial σ E →+ MvPolynomial σ E where
  toFun := cdiff d
  map_zero' := by ext;simp [cdiff_coeff]
  map_add' p q := by
    ext i
    change (cdiff d (p+q)).coeff i = (cdiff d p).coeff i+(cdiff d q).coeff i
    rw [cdiff_coeff,cdiff_coeff,cdiff_coeff]
    exact map_add d (p.coeff i) (q.coeff i)
def shift : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E) :=
  Derivation.mk' (coeffMap d).toIntLinearMap (by
    intro P Q
    change cdiff d (P*Q) = P*cdiff d Q + Q*cdiff d P
    ext i
    change (cdiff d (P*Q)).coeff i = (P*cdiff d Q).coeff i + (Q*cdiff d P).coeff i
    rw [cdiff_coeff,coeff_mul,coeff_mul,mul_comm Q,coeff_mul,map_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      rw [d.leibniz,smul_eq_mul,smul_eq_mul,cdiff_coeff,cdiff_coeff,mul_comm (d _)])
theorem shift_coeff (P : MvPolynomial σ E) (i : σ →₀ ℕ) :
    (shift d P).coeff i = d (P.coeff i) := cdiff_coeff d P i
theorem shift_C (c : E) : shift d (C c : MvPolynomial σ E) = C (d c) := by
  ext i
  rw [shift_coeff,coeff_C,coeff_C]
  split_ifs <;> simp
theorem shift_X (i : σ) : shift d («X» i) = 0 := by
  ext j
  rw [shift_coeff, coeff_X]
  split_ifs <;> simp
theorem shift_cap (h : WeightCap w n P) : WeightCap w n (shift d P) := by
  refine h.via fun i hi => ?_
  rw [mem_support_iff,shift_coeff] at hi
  exact mem_support_iff.mpr (fun hh => hi (by rw [hh,map_zero]))
variable [Fintype σ] (D : MvPolynomial σ E) (v : σ → MvPolynomial σ E)
def dr : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E) :=
  D • shift d + ∑ i, v i • (pderiv i).restrictScalars ℤ
theorem dr_apply (P : MvPolynomial σ E) :
    dr d D v P = D*shift d P + ∑ i, v i * pderiv i P := by
  simp [dr,smul_eq_mul]
theorem dr_C (c : E) : dr d D v (C c) = D*C (d c) := by
  simp [dr_apply,shift_C]
theorem dr_X (i : σ) : dr d D v («X» i) = v i := by
  simp [dr_apply,shift_X,pderiv_X,Pi.single_apply,mul_ite]
theorem dr_cap (hD : WeightCap w c D) (hv : ∀ i, WeightCap w (w i+c) (v i))
    (h : WeightCap w n P) : WeightCap w (n+c) (dr d D v P) := by
  rw [dr_apply,mul_comm D]
  refine ((shift_cap d h).mul hD).add (WeightCap.sum fun i _ => ?_)
  rw [mul_comm]
  exact h.pd_mul i (hv i)
theorem dr_eval (x : σ → E) (hx : ∀ i, eval x (v i) = eval x D*d (x i))
    (P : MvPolynomial σ E) :
    eval x (dr d D v P) = eval x D*d (eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [dr_C,eval_mul,eval_C,eval_C]
  | add p q hp hq => rw [map_add,eval_add,eval_add,map_add,hp,hq,mul_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dr_X,eval_add,eval_mul,eval_mul,eval_X,
      hp,eval_mul,eval_X,hx,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
end Dew71
end
end

/- AtlasDewFamily71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open Koala73.Slices.Orbit
open scoped Classical
structure Family where
  r : I → K
  g : Decoders
  labels : Finset K
  count : 250500000000000000 = labels.card
  mass : ∀ z ∈ labels, 178363 ≤ (marks r (g z)).card
  gap : ℕ
  low : 19002 ≤ gap
  high : gap ≤ 20962
  degree : ∀ {z}, z ∈ labels → (g z).natDegree ≤ 94581+2*gap
  inj : Set.InjOn g (labels : Set K)
  tight : ∀ {z}, z ∈ labels → (g z).natDegree ≤ 136504
namespace Family
variable (f : Family) {z y : K} {i : I}
theorem distinct (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    f.g z ≠ f.g y := fun h => hne (f.inj hz hy h)
def hits (z : K) := marks f.r (f.g z)
def misses (z : K) := (f.hits z)ᶜ
theorem mem_hits : i ∈ f.hits z ↔ eval (P1.node i) (f.g z) = f.r i := by
  simp only [hits, marks, mem_filter, mem_univ, true_and]
theorem mem_misses : i ∈ f.misses z ↔ eval (P1.node i) (f.g z) ≠ f.r i := by
  rw [misses, mem_compl, mem_hits]
theorem size_misses (hz : z ∈ f.labels) : (f.misses z).card ≤ 83781 := by
  have hh : 178363 ≤ (f.hits z).card := f.mass z hz
  rw [misses, card_compl, IRSProfile.card_index]
  omega
theorem choose_hits (hz : z ∈ f.labels) :
    ∃ s ⊆ f.hits z, s.card = 178363 :=
  exists_subset_card_eq (f.mass z hz)
theorem pair_hits (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    (f.hits z ∩ f.hits y).card ≤ 136504 := by
  have h : (f.hits z ∩ f.hits y).card ≤ (f.g z - f.g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
    intro i hi
    rw [eval_sub, f.mem_hits.mp (mem_inter.mp hi).1,
      f.mem_hits.mp (mem_inter.mp hi).2, sub_self]
  exact h.trans ((natDegree_sub_le ..).trans (max_le (f.tight hz) (f.tight hy)))
theorem pair : ∃ z ∈ f.labels, ∃ y ∈ f.labels, z ≠ y := by
  exact Finset.one_lt_card.mp (show 1 < f.labels.card by rw [← f.count]; decide)
end Family
section SiteProduct
variable {E J : Type} [Field E] (x : J → E) (s : Finset J)
def locator : Polynomial E := ∏ i ∈ s, (Polynomial.X - C (x i))
theorem locator_monic : (locator x s).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
theorem locator_ne : locator x s ≠ 0 := (locator_monic x s).ne_zero
theorem locator_degree : (locator x s).natDegree = s.card := by
  unfold locator
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp
theorem locator_eval (hx : Function.Injective x) (i : J) :
    eval (x i) (locator x s) = 0 ↔ i ∈ s := by
  simp [locator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, hx.eq_iff]
theorem locator_dvd (hx : Function.Injective x) {P : Polynomial E} :
    locator x s ∣ P ↔ ∀ i ∈ s, eval (x i) P = 0 := by
  constructor
  · rintro ⟨F,rfl⟩ i hi
    rw [eval_mul, (locator_eval x s hx i).mpr hi, zero_mul]
  intro h
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact pairwise_coprime_X_sub_C hx hij
  intro i hi
  exact dvd_iff_isRoot.mpr (h i hi)
end SiteProduct
namespace Family
variable (f : Family) {z : K}
def missLoc (z : K) : Polynomial K := locator P1.node (f.misses z)
theorem miss_ne (z : K) : f.missLoc z ≠ 0 := locator_ne _ _
theorem miss_eval (z : K) (i : I) :
    eval (P1.node i) (f.missLoc z) = 0 ↔ i ∈ f.misses z :=
  locator_eval P1.node _ P1.node.injective i
theorem miss_degree (hz : z ∈ f.labels) : (f.missLoc z).natDegree ≤ 83781 := by
  rw [missLoc, locator_degree]
  exact f.size_misses hz
theorem interpolate (z : K) (i : I) :
    eval (P1.node i) (f.g z * f.missLoc z) = f.r i * eval (P1.node i) (f.missLoc z) := by
  rw [eval_mul]
  by_cases h : i ∈ f.misses z
  · rw [(f.miss_eval z i).mpr h, mul_zero, mul_zero]
  · rw [not_not.mp (mt f.mem_misses.mpr h)]
end Family
end Dew71
end
end

/- AtlasDewBasis71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Polynomial
open scoped Classical
variable {E J : Type} [Field E] {D a b n : ℕ}
variable {P Q R S : Polynomial E}
structure Fit (D n : ℕ) (P Q : Polynomial E) : Prop where
  num : P.natDegree ≤ n
  den : Q = 0 ∨ Q.natDegree + D ≤ n
namespace Fit
theorem mono (h : Fit D a P Q) (hab : a ≤ b) : Fit D b P Q :=
  ⟨h.num.trans hab, h.den.imp_right (fun x => x.trans hab)⟩
theorem neg (h : Fit D a P Q) : Fit D a (-P) (-Q) := by
  exact ⟨by simpa using h.num, by simpa using h.den⟩
theorem lower (h : Fit D a P Q) (hne : Q ≠ 0) : D ≤ a :=
  le_trans (Nat.le_add_left _ _) (h.den.resolve_left hne)
theorem scale (h : Fit D a P Q) (c : E) : Fit D a (C c * P) (C c * Q) := by
  refine ⟨(natDegree_C_mul_le ..).trans h.num, ?_⟩
  rcases h.den with hq|hq
  · exact Or.inl (by rw [hq,mul_zero])
  exact Or.inr (le_trans (Nat.add_le_add_right (natDegree_C_mul_le ..) _) hq)
theorem sub (h : Fit D a P Q) (g : Fit D a R S) : Fit D a (P-R) (Q-S) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.num g.num), ?_⟩
  rcases h.den with hq|hq
  · rw [hq, zero_sub, natDegree_neg, neg_eq_zero]
    exact g.den
  rcases g.den with hs|hs
  · rw [hs, sub_zero]
    exact .inr hq
  right
  have h' := natDegree_sub_le Q S
  omega
theorem mul (h : Fit D a P Q) (A : Polynomial E) :
    Fit D (a+A.natDegree) (P*A) (Q*A) := by
  refine ⟨(natDegree_mul_le ..).trans (Nat.add_le_add_right h.num _), ?_⟩
  rcases h.den with hq | hq
  · exact Or.inl (by rw [hq,zero_mul])
  right
  have := show (Q*A).natDegree ≤ Q.natDegree + A.natDegree from natDegree_mul_le
  omega
theorem step (h : Fit D a P Q) (x : E) :
    Fit D (a+1) (P*(Polynomial.X-C x)) (Q*(Polynomial.X-C x)) := by
  have hg : (Polynomial.X-C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
  exact (h.mul _).mono (Nat.add_le_add_left hg.le _)
theorem det (h : Fit D a P Q) (g : Fit D b R S) (hne : P*S-Q*R ≠ 0) :
    (P*S-Q*R).natDegree + D ≤ a+b := by
  have hp := h.num
  have hr := g.num
  have ht := natDegree_sub_le (P*S) (Q*R)
  have h₁ := show (P*S).natDegree ≤ P.natDegree + S.natDegree from natDegree_mul_le
  have h₂ := show (Q*R).natDegree ≤ Q.natDegree + R.natDegree from natDegree_mul_le
  rcases h.den with hq | hq <;> rcases g.den with hs | hs
  · simp [hq,hs] at hne
  · rw [hq,zero_mul,sub_zero]
    omega
  · rw [hs,mul_zero,zero_sub,natDegree_neg]
    omega
  · omega
end Fit
def Matches (x w : J → E) (s : Finset J) (P Q : Polynomial E) : Prop :=
  ∀ i ∈ s, eval (x i) P = w i * eval (x i) Q
variable {x w : J → E} {s : Finset J}
structure Duo (x w : J → E) (s : Finset J) (D : ℕ) where
  P : Polynomial E
  Q : Polynomial E
  R : Polynomial E
  S : Polynomial E
  a : ℕ
  b : ℕ
  fitL : Fit D a P Q
  fitR : Fit D b R S
  sum : a+b = D+s.card
  det : P*S-Q*R = locator x s
  left : Matches x w s P Q
  right : Matches x w s R S
namespace Duo
variable (d : Duo x w s D)
def swap : Duo x w s D where
  P := d.R
  Q := d.S
  R := -d.P
  S := -d.Q
  a := d.b
  b := d.a
  fitL := d.fitR
  fitR := d.fitL.neg
  sum := (add_comm ..).trans d.sum
  det := by rw [← d.det]; ring
  left := d.right
  right := by
    intro i hi
    rw [eval_neg,eval_neg,d.left i hi,mul_neg]
def diff (x v : E) (P Q : Polynomial E) := eval x P - v * eval x Q
theorem diff_ne (hx : Function.Injective x) {i : J} (hi : i ∉ s) :
    diff (x i) (w i) d.P d.Q ≠ 0 ∨ diff (x i) (w i) d.R d.S ≠ 0 := by
  by_contra! h
  have h₁ := sub_eq_zero.mp h.1
  have h₂ := sub_eq_zero.mp h.2
  apply hi
  apply (locator_eval x s hx i).mp
  rw [← d.det, eval_sub, eval_mul, eval_mul, h₁, h₂]
  ring
def addLeft {i : J} (hi : i ∉ s) (c : E)
    (hc : diff (x i) (w i) d.R d.S = c * diff (x i) (w i) d.P d.Q)
    (hab : c = 0 ∨ d.a ≤ d.b) : Duo x w (insert i s) D where
  P := d.P * (Polynomial.X-C (x i))
  Q := d.Q * (Polynomial.X-C (x i))
  R := d.R-C c*d.P
  S := d.S-C c*d.Q
  a := d.a+1
  b := d.b
  fitL := d.fitL.step _
  fitR := by
    apply d.fitR.sub
    rcases hab with hc|hle
    · simp only [hc, map_zero, zero_mul]
      exact ⟨by simp, .inl rfl⟩
    · exact (d.fitL.scale _).mono hle
  sum := by
    rw [card_insert_of_notMem hi]
    have := d.sum
    omega
  det := by
    rw [locator,prod_insert hi,← locator,← d.det]
    ring
  left := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp
    · rw [eval_mul,eval_mul,d.left j hj,mul_assoc]
  right := by
    intro j hj
    rw [eval_sub,eval_sub,eval_mul,eval_mul,eval_C]
    rcases mem_insert.mp hj with rfl|hj
    · unfold diff at hc
      linear_combination hc
    · rw [d.right j hj,d.left j hj]
      ring
include d in
theorem extend {i : J} (hi : i ∉ s) :
    Nonempty (Duo x w (insert i s) D) := by
  let u := diff (x i) (w i) d.P d.Q
  let v := diff (x i) (w i) d.R d.S
  have neg : diff (x i) (w i) d.swap.R d.swap.S = -u := by
    simp only [swap, diff, u, eval_neg, mul_neg]
    ring
  by_cases hv : v = 0
  · exact ⟨d.addLeft hi 0 (by rw [zero_mul]; exact hv) (.inl rfl)⟩
  by_cases hu : u = 0
  · exact ⟨d.swap.addLeft hi 0 (by rw [neg, hu, neg_zero, zero_mul]) (.inl rfl)⟩
  rcases Nat.le_total d.a d.b with h|h
  · exact ⟨d.addLeft hi (v/u) (div_mul_cancel₀ v hu).symm (.inr h)⟩
  · exact ⟨d.swap.addLeft hi (-u/v) (neg.trans (div_mul_cancel₀ (-u) hv).symm) (.inr h)⟩
theorem exists_duo (x w : J → E) (s : Finset J) (D : ℕ) :
    Nonempty (Duo x w s D) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨1,0,0,1,0,D,⟨by simp, .inl rfl⟩, ⟨by simp, .inr (by simp)⟩,
      by simp, by simp [locator], ?_, ?_⟩⟩ <;> intro i hi <;> simp at hi
  | @insert i s hi ih =>
    obtain ⟨d⟩ := ih
    exact d.extend hi
theorem ordered (x w : J → E) (s : Finset J) (D : ℕ) :
    ∃ d : Duo x w s D, d.a ≤ d.b := by
  obtain ⟨d⟩ := exists_duo x w s D
  rcases Nat.le_total d.a d.b with h|h
  · exact ⟨d,h⟩
  · exact ⟨d.swap,h⟩
end Duo
end Dew71
end
end

/- AtlasDewCramer71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Polynomial
open scoped Classical
variable {E J : Type} [Field E] {D a b n : ℕ} {x w : J → E} {s : Finset J}
variable {P Q R S A B : Polynomial E}
def Small (a n : ℕ) (P : Polynomial E) : Prop :=
  P = 0 ∨ P.natDegree + a ≤ n
theorem Small.le (h : Small a n P) (hp : P ≠ 0) : a ≤ n :=
  le_trans (Nat.le_add_left _ _) (h.resolve_left hp)
theorem Small.mul (h : Small a n P) (Q : Polynomial E) :
    Small a (n+Q.natDegree) (P*Q) := by
  rcases h with rfl|h
  · exact Or.inl (zero_mul _)
  right
  have hh : (P*Q).natDegree ≤ P.natDegree+Q.natDegree := natDegree_mul_le
  omega
theorem Matches.det_dvd (h : Matches x w s P Q) (g : Matches x w s R S)
    (hx : Function.Injective x) : locator x s ∣ P*S-Q*R := by
  apply (locator_dvd x s hx).mpr
  intro i hi
  rw [eval_sub,eval_mul,eval_mul,h i hi,g i hi]
  ring
namespace Duo
variable (d : Duo x w s D)
theorem det_ne : d.P*d.S-d.Q*d.R ≠ 0 := d.det.symm ▸ locator_ne x s
include d in
theorem clean (hx : Function.Injective x) {i : J} (hi : i ∈ s) :
    eval (x i) d.Q ≠ 0 ∨ eval (x i) d.S ≠ 0 := by
  by_contra! hn
  have hq := dvd_iff_isRoot.mpr (show IsRoot d.Q (x i) from hn.1)
  have hs := dvd_iff_isRoot.mpr (show IsRoot d.S (x i) from hn.2)
  have hp := dvd_iff_isRoot.mpr (show IsRoot d.P (x i) by
    rw [IsRoot,d.left i hi,hn.1,mul_zero])
  have hr := dvd_iff_isRoot.mpr (show IsRoot d.R (x i) by
    rw [IsRoot,d.right i hi,hn.2,mul_zero])
  have hd : (Polynomial.X-C (x i)) * (Polynomial.X-C (x i)) ∣ locator x s :=
    d.det ▸ dvd_sub (mul_dvd_mul hp hs) (mul_dvd_mul hq hr)
  have dec : locator x s = (Polynomial.X-C (x i))*locator x (s.erase i) :=
    (Finset.mul_prod_erase _ (fun j => Polynomial.X-C (x j)) hi).symm
  rw [dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))
theorem solve (hx : Function.Injective x)
    (h : Matches x w s P Q) (hn : Fit D n P Q) :
    ∃ A B : Polynomial E, Small d.a n A ∧ Small d.b n B ∧
      P = A*d.P+B*d.R ∧ Q = A*d.Q+B*d.S := by
  obtain ⟨A,hA⟩ := h.det_dvd d.right hx
  obtain ⟨B,hB⟩ := d.left.det_dvd h hx
  have h0 := locator_ne x s
  have ht := d.sum
  refine ⟨A,B,?_,?_,?_,?_⟩
  · by_cases ha : A = 0
    · exact .inl ha
    right
    have hc := hn.det d.fitR (by rw [hA]; exact mul_ne_zero h0 ha)
    rw [hA,natDegree_mul h0 ha,locator_degree] at hc
    omega
  · by_cases hb : B = 0
    · exact .inl hb
    right
    have hc := d.fitL.det hn (by rw [hB]; exact mul_ne_zero h0 hb)
    rw [hB,natDegree_mul h0 hb,locator_degree] at hc
    omega
  · apply mul_left_cancel₀ h0
    rw [mul_add,← mul_assoc,← mul_assoc _ B,← hA,← hB,← d.det]
    ring
  · apply mul_left_cancel₀ h0
    rw [mul_add,← mul_assoc,← mul_assoc _ B,← hA,← hB,← d.det]
    ring
theorem independent (hp : A*d.P+B*d.R = 0) (hq : A*d.Q+B*d.S = 0) :
    A = 0 ∧ B = 0 := by
  constructor
  · apply mul_right_cancel₀ d.det_ne
    rw [zero_mul]
    linear_combination d.S * hp - d.R * hq
  · apply mul_right_cancel₀ d.det_ne
    rw [zero_mul]
    linear_combination d.P * hq - d.Q * hp
theorem bound (hx : Function.Injective x)
    (hm : Matches x w s P Q) (hn : Fit D n P Q)
    (gm : Matches x w s R S) (gn : Fit D n R S) (hne : P*S-Q*R ≠ 0) :
    d.a ≤ n ∧ d.b ≤ n := by
  obtain ⟨A,B,ha,hb,hp,hq⟩ := d.solve hx hm hn
  obtain ⟨A',B',ha',hb',hr,hs⟩ := d.solve hx gm gn
  rw [hp,hq,hr,hs] at hne
  constructor
  · by_contra! hn'
    have h0 : A = 0 := Classical.byContradiction (fun h => hn'.not_ge (ha.le h))
    have h1 : A' = 0 := Classical.byContradiction (fun h => hn'.not_ge (ha'.le h))
    apply hne
    rw [h0,h1]
    ring
  · by_contra! hn'
    have h0 : B = 0 := Classical.byContradiction (fun h => hn'.not_ge (hb.le h))
    have h1 : B' = 0 := Classical.byContradiction (fun h => hn'.not_ge (hb'.le h))
    apply hne
    rw [h0,h1]
    ring
theorem restrict_bound (hx : Function.Injective x)
    {t : Finset J} (d' : Duo x w t D) (ht : t ⊆ s) :
    d'.a ≤ max d.a d.b ∧ d'.b ≤ max d.a d.b := by
  exact d'.bound hx (fun i hi => d.left i (ht hi)) (d.fitL.mono (le_max_left ..))
    (fun i hi => d.right i (ht hi)) (d.fitR.mono (le_max_right ..)) d.det_ne
end Duo
end Dew71
end
end
