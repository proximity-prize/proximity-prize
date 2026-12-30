import ProximityPrize.SubmissionLower.LegacyPart132
import ProximityPrize.SubmissionLower.LegacyPart096
import ProximityPrize.SubmissionLower.LegacyPart103

set_option linter.all false
set_option Elab.async false

section UnitFrost084
set_option autoImplicit false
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
  count : 250220000000000000 = labels.card
  mass : ∀ z ∈ labels, 178324 ≤ (marks r (g z)).card
  gap : ℕ
  low : 19048 ≤ gap
  high : gap ≤ 21042
  degree : ∀ {z}, z ∈ labels → (g z).natDegree ≤ 94503+2*gap
  inj : Set.InjOn g (labels : Set K)
  tight : ∀ {z}, z ∈ labels → (g z).natDegree ≤ 136587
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
theorem size_misses (hz : z ∈ f.labels) : (f.misses z).card ≤ 83820 := by
  have hh : 178324 ≤ (f.hits z).card := f.mass z hz
  rw [misses, card_compl, IRSProfile.card_index]
  omega
theorem choose_hits (hz : z ∈ f.labels) :
    ∃ s ⊆ f.hits z, s.card = 178324 :=
  exists_subset_card_eq (f.mass z hz)
theorem pair_hits (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    (f.hits z ∩ f.hits y).card ≤ 136587 := by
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
theorem miss_degree (hz : z ∈ f.labels) : (f.missLoc z).natDegree ≤ 83820 := by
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
end UnitFrost084

section UnitFrost085
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewShift71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
theorem locator_simple {E J : Type} [Field E] (x : J → E) (s : Finset J)
    (hx : Function.Injective x) {i : J} (hi : i ∈ s) :
    ¬ (Polynomial.X-C (x i))*(Polynomial.X-C (x i)) ∣ locator x s := by
  intro hd
  have dec : locator x s = (Polynomial.X-C (x i))*locator x (s.erase i) :=
    (Finset.mul_prod_erase _ (fun j => Polynomial.X-C (x j)) hi).symm
  rw [dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))
namespace Family
variable (f : Family) {z y : K}
theorem fits (hz : z ∈ f.labels) :
    Fit (94504+2*f.gap) (178324+2*f.gap) (f.g z*f.missLoc z) (f.missLoc z) := by
  have h := f.miss_degree hz
  refine ⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
  have := f.degree hz
  omega
theorem fits_matches (z : K) :
    Matches P1.node f.r univ (f.g z*f.missLoc z) (f.missLoc z) :=
  fun i _ => f.interpolate z i
theorem independent (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    f.g z*f.missLoc z * f.missLoc y - f.missLoc z * (f.g y*f.missLoc y) ≠ 0 := by
  rw [show f.g z*f.missLoc z * f.missLoc y - f.missLoc z * (f.g y*f.missLoc y) =
    (f.g z - f.g y)*f.missLoc z*f.missLoc y by ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.miss_ne z))
    (f.miss_ne y)
structure Basis extends Duo P1.node f.r univ (94504+2*f.gap) where
  d : ℕ
  leftSize : a + d = (178324+f.gap)
  rightSize : b = (178324+f.gap) + d
  range : d ≤ f.gap
theorem basis : Nonempty f.Basis := by
  obtain ⟨b,hle⟩ := Duo.ordered P1.node f.r univ (94504+2*f.gap)
  obtain ⟨z,hz,y,hy,hne⟩ := f.pair
  have bound := b.bound P1.node.injective (f.fits_matches z) (f.fits hz)
    (f.fits_matches y) (f.fits hy) (f.independent hz hy hne)
  have ht := b.sum
  rw [card_univ, IRSProfile.card_index] at ht
  exact ⟨⟨b,b.b-(178324+f.gap),by omega,by omega, by omega⟩⟩
theorem one_simple_root {i : I} (hi : i ∈ f.misses z) :
    ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣ f.missLoc z := by
  exact locator_simple P1.node _ P1.node.injective hi
theorem simple_defect {i : I} (hi : i ∈ f.misses z) :
    ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
      f.g z * f.missLoc z - C (f.r i) * f.missLoc z := by
  intro hd
  rw [← sub_mul] at hd
  have hpr := prime_X_sub_C (P1.node i)
  have hn : ¬ Polynomial.X-C (P1.node i) ∣ f.g z-C (f.r i) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_eq_zero]
    exact f.mem_misses.mp hi
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr ((f.miss_eval z i).mpr hi)
  rw [hT, mul_left_comm, mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  have hc := (hpr.dvd_or_dvd hd).resolve_left hn
  apply f.one_simple_root hi
  rw [hT]
  exact mul_dvd_mul_left _ hc
end Family
namespace Family.Basis
variable {f : Family} (b : f.Basis) {z : K}
structure Locator (z : K) where
  L : Polynomial K
  M : Polynomial K
  smallL : Small b.a (178324+2*f.gap) L
  smallM : Small b.b (178324+2*f.gap) M
  numerator : f.g z * f.missLoc z = L*b.P + M*b.R
  denominator : f.missLoc z = L*b.Q + M*b.S
theorem exists_locator (hz : z ∈ f.labels) : Nonempty (b.Locator z) := by
  obtain ⟨L,M,hL,hM,hp,hq⟩ :=
    b.solve P1.node.injective (f.fits_matches z) (f.fits hz)
  exact ⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace Locator
variable {b} (h : b.Locator z)
theorem ne : h.L ≠ 0 ∨ h.M ≠ 0 := by
  by_contra! hn
  exact f.miss_ne z (by rw [h.denominator, hn.1,hn.2,zero_mul,zero_add,zero_mul])
theorem at_miss {i : I} (hi : i ∈ f.misses z) :
    eval (P1.node i) h.L ≠ 0 ∨ eval (P1.node i) h.M ≠ 0 := by
  by_contra! hn
  have hl := dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
  have hm := dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
  have hb (P Q : Polynomial K) (hv : Matches P1.node f.r univ P Q) :
      (Polynomial.X-C (P1.node i)) ∣ P-C (f.r i)*Q := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_C, hv i (mem_univ _), sub_self]
  apply f.simple_defect hi
  rw [h.numerator,h.denominator, show h.L*b.P + h.M*b.R -
      C (f.r i)*(h.L*b.Q + h.M*b.S) =
      h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
  exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end Locator
end Family.Basis
end Dew71
end
end

/- AtlasDewSplit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E : Type} [Field E] {f : Family} {z : K} {b : f.Basis}
def translate (ρ : K →+* E) (u : E) (P : Polynomial K) :=
  taylor u (P.map ρ)
variable (ρ : K →+* E) (u : E) (P Q : Polynomial K)
theorem translate_degree : (translate ρ u P).natDegree = P.natDegree := by
  rw [translate,natDegree_taylor,natDegree_map]
theorem translate_mul : translate ρ u (P*Q) = translate ρ u P * translate ρ u Q := by
  rw [translate,Polynomial.map_mul,taylor_mul]
  rfl
theorem translate_sub : translate ρ u (P-Q) = translate ρ u P - translate ρ u Q := by
  rw [translate,Polynomial.map_sub,map_sub]
  rfl
theorem translate_neg : translate ρ u (-P) = -translate ρ u P := by
  rw [translate,Polynomial.map_neg,map_neg]
  rfl
theorem translate_eval (v : K) :
    eval (ρ v-u) (translate ρ u P) = ρ (eval v P) := by
  rw [translate,taylor_apply, eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,
    eval_map_apply]
namespace Family
def hitLoc (f : Family) (z : K) := locator P1.node (f.hits z)
theorem cover (f : Family) (z : K) :
    f.missLoc z * f.hitLoc z = locator P1.node univ := by
  unfold missLoc hitLoc locator misses
  rw [mul_comm]
  exact prod_mul_prod_compl _ _
namespace Basis.Locator
variable (l : b.Locator z)
theorem splitL : b.P - f.g z * b.Q = f.hitLoc z * l.M := by
  apply mul_left_cancel₀ (f.miss_ne z)
  rw [← mul_assoc,f.cover,← b.det]
  linear_combination b.P * l.denominator - b.Q * l.numerator
theorem splitR : b.R - f.g z * b.S = f.hitLoc z * (-l.L) := by
  apply mul_left_cancel₀ (f.miss_ne z)
  rw [← mul_assoc,f.cover,← b.det]
  linear_combination b.R * l.denominator - b.S * l.numerator
theorem heightM : l.M.natDegree + b.d ≤ f.gap := by
  have := b.rightSize
  rcases l.smallM with h|h
  · rw [h,natDegree_zero,zero_add]
    exact b.range
  omega
theorem heightL : l.L.natDegree ≤ f.gap + b.d := by
  have := b.leftSize
  rcases l.smallL with h|h
  · rw [h,natDegree_zero]
    omega
  omega
theorem miss_proportional {i : I} (hi : i ∈ f.misses z) :
    ∃ c : K, c ≠ 0 ∧ eval (P1.node i) l.M = c * eval (P1.node i) b.Q ∧
      -eval (P1.node i) l.L = c * eval (P1.node i) b.S := by
  let a := P1.node i
  have hid : eval a l.L * eval a b.Q + eval a l.M * eval a b.S = 0 := by
    have h := (f.miss_eval z i).mpr hi
    rw [l.denominator,eval_add,eval_mul,eval_mul] at h
    exact h
  have hne := l.at_miss hi
  rcases b.clean P1.node.injective (mem_univ i) with h|h
  · have hm : eval a l.M ≠ 0 := by
      intro h0
      rw [h0,zero_mul,add_zero] at hid
      exact hne.elim (fun h' => h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h' => h' h0)
    refine ⟨eval a l.M / eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff h]
    rw [neg_mul]
    exact (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
  · have hl : eval a l.L ≠ 0 := by
      intro h0
      rw [h0,zero_mul,zero_add] at hid
      exact hne.elim (fun h' => h' h0) (fun h' => h' ((mul_eq_zero.mp hid).resolve_right h))
    refine ⟨-eval a l.L / eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
      (div_mul_cancel₀ _ h).symm⟩
    rw [div_mul_eq_mul_div,eq_div_iff h,neg_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end Basis.Locator
end Family
end Dew71
end
end

/- AtlasDewTaylor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Koala73.Protocol
open scoped Classical
variable {E : Type} [Field E] {d : Derivation ℤ E E} {ι : K →+* E} {u : E}
theorem translate_add (ι : K →+* E) (u : E) (p q : Polynomial K) :
    translate ι u (p+q) = translate ι u p + translate ι u q := by
  rw [translate,Polynomial.map_add,map_add];rfl
theorem translate_const (ι : K →+* E) (u : E) (a : K) :
    translate ι u (C a) = C (ι a) := by rw [translate,Polynomial.map_C,taylor_C]
theorem translate_variable (ι : K →+* E) (u : E) :
    translate ι u Polynomial.X = Polynomial.X+C u := by
  rw [translate,Polynomial.map_X,taylor_X]
theorem mono_next {A : Type} [Field A] (a : A) (n : ℕ) :
    monomial (n+1) a = monomial n a * Polynomial.X := by
  rw [←C_mul_X_pow_eq_monomial,pow_succ,←mul_assoc,C_mul_X_pow_eq_monomial]
theorem translated_derivative (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (p : Polynomial K) (i : ℕ) :
    d ((translate ι u p).coeff i) =
      (i+1:E)*(translate ι u p).coeff (i+1) := by
  induction p using Polynomial.induction_on' generalizing i with
  | add p q hp hq =>
    rw [translate_add,coeff_add,coeff_add,map_add,hp,hq,mul_add]
  | monomial n a =>
    induction n generalizing i with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,translate_const]
      cases i <;> simp [hd]
    | succ n ih =>
      rw [mono_next,
        translate_mul,translate_variable,mul_add,coeff_add,coeff_add,coeff_mul_C,
        coeff_mul_C,coeff_mul_X]
      cases i with
      | zero =>
        rw [coeff_mul_X_zero,zero_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,hu]
        simp;ring
      | succ i =>
        rw [coeff_mul_X,map_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,ih,hu]
        push_cast
        ring
theorem advance (d : Derivation ℤ E E) (a z y : E) (i : ℕ)
    (hi : (i+1:E) ≠ 0) (hd : d z = (i+1:E)*y) :
    (i+1:E)⁻¹ * (a*d (a^i*z) - (i:E)*(d a)*(a^i*z)) = a^(i+1)*y := by
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,hd]
  apply mul_left_cancel₀ hi
  rw [←mul_assoc,mul_inv_cancel₀ hi,one_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ]
    ring
end Dew71
end
end

/- AtlasDewFrame71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F J : Type} [Field E] [Field F] {x w : J → E} {s : Finset J}
  {D a b n : ℕ} {P Q R S : Polynomial E}
def nodeAt (ρ : K →+* E) (u : E) (i : I) := ρ (P1.node i)-u
theorem nodeAt_inj (ρ : K →+* E) (u : E) : Function.Injective (nodeAt ρ u) :=
  fun _ _ h => P1.node.injective (ρ.injective (sub_left_inj.mp h))
def move (ρ : K →+* E) (u : E) : Polynomial K →+* Polynomial E :=
  (taylorAlgHom u).toRingHom.comp (Polynomial.mapRingHom ρ)
theorem move_line (ρ : K →+* E) (u : E) (a : K) :
    move ρ u (Polynomial.X-C a) = Polynomial.X-C (ρ a-u) := by
  have hm : ∀ P, move ρ u P = translate ρ u P := fun _ => rfl
  rw [hm,translate,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
    taylor_X,taylor_C,map_sub]
  ring
namespace Duo
def rebase (d : Duo x w s D) (T : Polynomial E →+* Polynomial F)
    (ρ : E →+* F) (y : J → F)
    (hdeg : ∀ U, (T U).natDegree = U.natDegree)
    (hline : ∀ i, T (Polynomial.X-C (x i)) = Polynomial.X-C (y i))
    (heval : ∀ i U, eval (y i) (T U) = ρ (eval (x i) U)) :
    Duo y (ρ ∘ w) s D where
  P := T d.P
  Q := T d.Q
  R := T d.R
  S := T d.S
  a := d.a
  b := d.b
  fitL := by
    refine ⟨by rw [hdeg];exact d.fitL.num,?_⟩
    rw [hdeg]
    exact d.fitL.den.imp_left fun h => by rw [h,map_zero]
  fitR := by
    refine ⟨by rw [hdeg];exact d.fitR.num,?_⟩
    rw [hdeg]
    exact d.fitR.den.imp_left fun h => by rw [h,map_zero]
  sum := d.sum
  det := by
    rw [←map_mul,←map_mul,←map_sub,d.det,locator,locator,map_prod]
    exact prod_congr rfl fun i _ => hline i
  left := fun i hi => by rw [heval,heval,d.left i hi,map_mul,Function.comp_apply]
  right := fun i hi => by rw [heval,heval,d.right i hi,map_mul,Function.comp_apply]
def lift (d : Duo x w s D) (ρ : E →+* F) : Duo (ρ ∘ x) (ρ ∘ w) s D :=
  d.rebase (Polynomial.mapRingHom ρ) ρ (ρ ∘ x) (fun _ => natDegree_map ρ)
    (fun i => by
      change (Polynomial.X-C (x i)).map ρ = _
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply])
    (fun i _ => eval_map_apply ρ (x i))
def shift {w : I → K} {s : Finset I} (d : Duo P1.node w s D)
    (ρ : K →+* E) (u : E) : Duo (nodeAt ρ u) (ρ ∘ w) s D :=
  d.rebase (move ρ u) ρ (nodeAt ρ u) (translate_degree ρ u)
    (fun i => move_line ρ u (P1.node i)) (fun i U => translate_eval ρ u U (P1.node i))
end Duo
theorem Fit.combine (h : Fit D a P Q) (g : Fit D b R S) (A B : Polynomial E)
    (ha : a+A.natDegree ≤ n) (hb : b+B.natDegree ≤ n) :
    Fit D n (P*A+R*B) (Q*A+S*B) := by
  simpa only [sub_neg_eq_add] using ((h.mul A).mono ha).sub ((g.mul B).mono hb).neg
theorem Matches.combine (h : Matches x w s P Q) (g : Matches x w s R S)
    (A B : Polynomial E) :
    Matches x w s (P*A+R*B) (Q*A+S*B) := by
  intro i hi
  simp only [eval_add,eval_mul,h i hi,g i hi]
  ring
variable [Fintype J] [DecidableEq J]
theorem drop_sites (hx : Function.Injective x) (h : Matches x w univ P Q)
    (hg : Fit D n P Q) (hq : Q ≠ 0) (hs : ∀ i, i ∈ s ↔ eval (x i) Q ≠ 0) :
    ∃ U V, P = locator x sᶜ * U ∧ Q = locator x sᶜ * V ∧
      Matches x w s U V ∧ Fit D (n-sᶜ.card) U V ∧ sᶜ.card ≤ n := by
  obtain ⟨V,hV⟩ := (locator_dvd x sᶜ hx (P:=Q)).mpr (fun i hi =>
    not_not.mp (mt (hs i).mpr (mem_compl.mp hi)))
  obtain ⟨U,hU⟩ := (locator_dvd x sᶜ hx (P:=P)).mpr (fun i hi => by
    rw [h i (mem_univ i),hV,eval_mul,(locator_eval x sᶜ hx i).mpr hi,zero_mul,mul_zero])
  have hne : V ≠ 0 := fun hh => hq (by rw [hV,hh,mul_zero])
  have hb := hg.den.resolve_left hq
  rw [hV,natDegree_mul (locator_ne _ _) hne,locator_degree] at hb
  refine ⟨U,V,hU,hV,?_,⟨?_,.inr (by omega)⟩,by omega⟩
  · intro i hi
    have hn : eval (x i) (locator x sᶜ) ≠ 0 := fun e =>
      (mem_compl.mp ((locator_eval x sᶜ hx i).mp e)) hi
    apply mul_left_cancel₀ hn
    rw [←eval_mul,←hU,h i (mem_univ i),hV,eval_mul,mul_left_comm]
  · by_cases hu : U = 0
    · rw [hu,natDegree_zero];omega
    have h' := hg.num
    rw [hU,natDegree_mul (locator_ne _ _) hu,locator_degree] at h'
    omega
end Dew71
end
end

/- AtlasDewResidual71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical
variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J] {x w : J → E}
  {s : Finset J} {D n t k : ℕ}
namespace Duo
variable (d : Duo x w univ D) (g : Duo x w s D) (ρ : E →+* F) (A B : Polynomial F)
def mixP : Polynomial F := d.P.map ρ*A+d.R.map ρ*B
def mixQ : Polynomial F := d.Q.map ρ*A+d.S.map ρ*B
def retained : Finset J := univ.filter fun i => eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0
theorem mem_retained (i : J) : i ∈ d.retained ρ A B ↔
    eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0 := by simp only [retained,mem_filter,mem_univ,true_and]
structure Residual (d : Duo x w univ D) (g : Duo x w s D) (ρ : E →+* F)
    (A B : Polynomial F) (t : ℕ) where
  L : Polynomial F
  M : Polynomial F
  capL : L.natDegree ≤ t
  capM : M.natDegree ≤ t
  num : d.mixP ρ A B = locator (ρ ∘ x) sᶜ * (L*g.P.map ρ + M*g.R.map ρ)
  den : d.mixQ ρ A B = locator (ρ ∘ x) sᶜ * (L*g.Q.map ρ + M*g.S.map ρ)
  sites : ∀ i ∈ s, eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0
theorem residual (hx : Function.Injective x) (hg : g.a ≤ g.b)
    (ha : d.a+A.natDegree ≤ n) (hb : d.b+B.natDegree ≤ n)
    (hq : d.mixQ ρ A B ≠ 0) (hs : s = d.retained ρ A B) :
    ∃ t, t+g.a+sᶜ.card = n ∧ Nonempty (d.Residual g ρ A B t) := by
  have hin := ρ.injective.comp hx
  have htm : Matches (ρ ∘ x) (ρ ∘ w) univ (d.mixP ρ A B) (d.mixQ ρ A B) :=
    (d.lift ρ).left.combine (d.lift ρ).right A B
  have htf : Fit D n (d.mixP ρ A B) (d.mixQ ρ A B) :=
    (d.lift ρ).fitL.combine (d.lift ρ).fitR A B ha hb
  have hmem : ∀ i, i ∈ s ↔ eval ((ρ ∘ x) i) (d.mixQ ρ A B) ≠ 0 :=
    fun i => hs.symm ▸ d.mem_retained ρ A B i
  obtain ⟨U,V,hU,hV,hm,hf,hc⟩ := drop_sites hin htm htf hq hmem
  obtain ⟨L,M,hL,hM,hu,hv⟩ := (g.lift ρ).solve hin hm hf
  change Small g.a (n-sᶜ.card) L at hL
  change Small g.b (n-sᶜ.card) M at hM
  have hne : L ≠ 0 ∨ M ≠ 0 := by
    by_contra! hh
    apply hq
    rw [hV,hv,hh.1,hh.2,zero_mul,zero_mul,zero_add,mul_zero]
  have hc' : g.a ≤ n-sᶜ.card := hne.elim (fun h => hL.le h) (fun h => hg.trans (hM.le h))
  refine ⟨n-sᶜ.card-g.a,by omega,⟨⟨L,M,?_,?_,?_,?_,fun i hi => (hmem i).mp hi⟩⟩⟩
  · rcases hL with h|h
    · rw [h,natDegree_zero];omega
    omega
  · rcases hM with h|h
    · rw [h,natDegree_zero];omega
    omega
  · rw [hU,hu]
    rfl
  · rw [hV,hv]
    rfl
end Duo
end Dew71
end
end

/- AtlasDewConsecutive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E : Type} [Field E] {a b d k m n y : ℕ}
variable {V W L M R S A B : Polynomial E}
def Approx (V W : Polynomial E) (d y : ℕ) (L M : Polynomial E) : Prop :=
  (L ≠ 0 ∨ M ≠ 0) ∧ L.natDegree < y+d ∧ M.natDegree+d < y ∧
    Polynomial.X^(2*y) ∣ V*L+W*M
theorem small_power {f : Polynomial E} (hd : f.natDegree < n)
    (h : Polynomial.X^n ∣ f) : f = 0 := by
  by_contra hn
  have he := Polynomial.natDegree_le_of_dvd h hn
  rw [natDegree_X_pow] at he
  exact hd.not_ge he
theorem order_cancel_degree {f g : Polynomial E} (hg : g ≠ 0)
    (hd : g.natDegree + m ≤ n) (h : Polynomial.X^n ∣ g*f) :
    Polynomial.X^m ∣ f := by
  by_cases hf : f = 0
  · rw [hf]; exact dvd_zero _
  have h₁ : n ≤ (g*f).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff (mul_ne_zero hg hf)).mpr (by simpa using h)
  rw [rootMultiplicity_mul (mul_ne_zero hg hf)] at h₁
  have h₂ : g.rootMultiplicity 0 ≤ g.natDegree := by
    have hx : (Polynomial.X : Polynomial E)^(g.rootMultiplicity 0) ∣ g := by
      simpa using ((le_rootMultiplicity_iff hg (a := 0)).mp le_rfl)
    simpa only [natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hx hg
  have h₃ : m ≤ f.rootMultiplicity 0 := by omega
  simpa using (le_rootMultiplicity_iff hf).mp h₃
theorem same_ray (hv : ¬ Polynomial.X ∣ V)
    (hL : Polynomial.X^n ∣ V*L+W*M) (hR : Polynomial.X^n ∣ V*R+W*S)
    (hs : L.natDegree+S.natDegree < n) (hr : M.natDegree+R.natDegree < n) :
    L*S = M*R := by
  apply sub_eq_zero.mp
  apply small_power (lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt (natDegree_mul_le.trans_lt hs) (natDegree_mul_le.trans_lt hr)))
  apply prime_X.pow_dvd_of_dvd_mul_left n hv
  rw [show V * (L*S-M*R) = (V*L+W*M)*S-(V*R+W*S)*M by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left hR _)
namespace Approx
theorem nonzero (h : Approx V W d y L M)
    (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W) :
    L ≠ 0 ∧ M ≠ 0 := by
  obtain ⟨hne,hl,hm,hf⟩ := h
  constructor
  · intro h
    have hM := hne.resolve_left (not_not.mpr h)
    rw [h,mul_zero,zero_add] at hf
    exact hM (small_power (by omega : M.natDegree < 2*y)
      (prime_X.pow_dvd_of_dvd_mul_left _ hw hf))
  · intro h
    have hL := hne.resolve_right (not_not.mpr h)
    rw [h,mul_zero,add_zero] at hf
    exact hL (small_power (by omega : L.natDegree < 2*y)
      (prime_X.pow_dvd_of_dvd_mul_left _ hv hf))
theorem next_ray (h : Approx V W d y L M) (h' : Approx V W d (y+1) R S)
    (hv : ¬Polynomial.X ∣ V) : L*S=M*R := by
  obtain ⟨_,hl,hm,h₀⟩ := h
  obtain ⟨_,hr,hs,h₁⟩ := h'
  exact same_ray hv h₀ ((pow_dvd_pow _ (by omega : 2*y ≤ 2*(y+1))).trans h₁)
    (by omega) (by omega)
theorem walk (h : Approx V W d a L M) (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hab : a ≤ b) (all : ∀ y, a ≤ y → y ≤ b → ∃ U T, Approx V W d y U T) :
    ∃ U T, Approx V W d b U T ∧ L*T=M*U := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨L,M,h,mul_comm ..⟩
  | succ k ha ih =>
    obtain ⟨U,T,hk,he⟩ := ih (fun y hy hy' => all y hy (Nat.le_succ_of_le hy'))
    obtain ⟨U',T',h'⟩ := all (k+1) (Nat.le_succ_of_le ha) le_rfl
    have hf := hk.next_ray h' hv
    refine ⟨U',T',h',?_⟩
    apply mul_left_cancel₀ (hk.nonzero hv hw).1
    linear_combination L * hf + U' * he
end Approx
theorem coprime_pair {L M : Polynomial E} (hl : L ≠ 0) (hm : M ≠ 0) :
    ∃ C A B : Polynomial E, C ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      IsCoprime A B ∧ L=C*A ∧ M=C*B := by
  let C := GCDMonoid.gcd L M
  have hc : C ≠ 0 := gcd_ne_zero_of_right hm
  refine ⟨C,L/C,M/C,hc,left_div_gcd_ne_zero hl,right_div_gcd_ne_zero hm,
    isCoprime_div_gcd_div_gcd hm,?_,?_⟩
  · exact (EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_left L M)).symm
  · exact (EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_right L M)).symm
theorem coprime_ray (hc : IsCoprime A B) (ha : A ≠ 0) (h : A*M=B*L) :
    ∃ C : Polynomial E, L=C*A ∧ M=C*B := by
  have hd : A ∣ L := hc.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_right _ _)
  obtain ⟨C,hC⟩ := hd
  refine ⟨C,hC.trans (mul_comm _ _),?_⟩
  apply mul_left_cancel₀ ha
  rw [h,hC]
  ring
structure Primitive (V W : Polynomial E) (d x n : ℕ) where
  A : Polynomial E
  B : Polynomial E
  nonzeroA : A ≠ 0
  nonzeroB : B ≠ 0
  gcd : IsCoprime A B
  capA : A.natDegree ≤ x+d
  capB : B.natDegree+d ≤ x
  full : A.natDegree = x+d ∨ B.natDegree+d = x
  contact : Polynomial.X^n ∣ V*A+W*B
theorem consecutive (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hab : a ≤ b) (all : ∀ y, a ≤ y → y ≤ b → ∃ U T, Approx V W d y U T) :
    ∃ x, d ≤ x ∧ x < a ∧ Nonempty (Primitive V W d x (b+x)) := by
  obtain ⟨L,M,h⟩ := all a le_rfl hab
  obtain ⟨R,S,hb,he⟩ := h.walk hv hw hab all
  obtain ⟨hl,hm⟩ := h.nonzero hv hw
  obtain ⟨hr,hs⟩ := hb.nonzero hv hw
  obtain ⟨C,A,B,hc,ha,hb',cop,hL,hM⟩ := coprime_pair hl hm
  have h' : A*S=B*R := by
    apply mul_left_cancel₀ hc
    rw [← mul_assoc, ← mul_assoc, ← hL, ← hM]
    exact he
  obtain ⟨C',hR,hS⟩ := coprime_ray cop ha h'
  have hc' : C' ≠ 0 := by
    intro h0
    apply hr
    rw [hR,h0,zero_mul]
  obtain ⟨_,h₁,h₂,_⟩ := h
  obtain ⟨_,h₃,h₄,h₅⟩ := hb
  rw [hL,natDegree_mul hc ha] at h₁
  rw [hM,natDegree_mul hc hb'] at h₂
  rw [hR,natDegree_mul hc' ha] at h₃
  rw [hS,natDegree_mul hc' hb'] at h₄
  let x := max (A.natDegree-d) (B.natDegree+d)
  have hx : x = max (A.natDegree-d) (B.natDegree+d) := rfl
  refine ⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by omega,?_⟩⟩⟩
  apply order_cancel_degree hc' (by omega : C'.natDegree+(b+x) ≤ 2*b)
  rw [show C'*(V*A+W*B) = V*R+W*S by rw [hR,hS]; ring]
  exact h₅
namespace Primitive
variable {x : ℕ} (p : Primitive V W d x n)
theorem kernel (hv : ¬Polynomial.X ∣ V) (hprec : 2*x+k ≤ n) (hk : 0 < k) :
    (L.natDegree < x+d+k ∧ M.natDegree+d < x+k ∧
      Polynomial.X^(2*x+k) ∣ V*L+W*M) ↔
    ∃ C : Polynomial E, C.natDegree < k ∧ L=C*p.A ∧ M=C*p.B := by
  have hd := p.capB
  have ha := p.capA
  have hc := (pow_dvd_pow Polynomial.X hprec).trans p.contact
  constructor
  · rintro ⟨hl,hm,hf⟩
    have ray : p.A*M = p.B*L := same_ray hv hc hf (by omega) (by omega)
    obtain ⟨C,hL,hM⟩ := coprime_ray p.gcd p.nonzeroA ray
    refine ⟨C,?_,hL,hM⟩
    by_cases hC : C = 0
    · simpa [hC] using hk
    rw [hL,natDegree_mul hC p.nonzeroA] at hl
    rw [hM,natDegree_mul hC p.nonzeroB] at hm
    have := p.full
    omega
  · rintro ⟨C,hC,rfl,rfl⟩
    refine ⟨natDegree_mul_le.trans_lt (by omega),?_,?_⟩
    · have h' : (C*p.B).natDegree ≤ C.natDegree+p.B.natDegree := natDegree_mul_le
      omega
    · rw [show V*(C*p.A)+W*(C*p.B) = C*(V*p.A+W*p.B) by ring]
      exact dvd_mul_of_dvd_right hc _
end Primitive
end Dew71
end
end

/- AtlasDewTable71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset
open scoped Classical
abbrev Col (a b : ℕ) := Fin a ⊕ Fin b
def index {a b : ℕ} : Col a b → ℕ := Sum.elim Fin.val Fin.val
variable {R : Type} [CommRing R] {a b m k d n x : ℕ}
def shiftRow (V W : Polynomial R) (i : ℕ) : Col a b → R :=
  Sum.elim (fun j => (V * Polynomial.X^(j:ℕ)).coeff i)
    (fun j => (W * Polynomial.X^(j:ℕ)).coeff i)
def tableau (V W : Polynomial R) (a b m : ℕ) : Matrix (Fin m) (Col a b) R :=
  Matrix.of fun i => shiftRow V W i
def square (V W : Polynomial R) (a b : ℕ) : Matrix (Col a b) (Col a b) R :=
  Matrix.of fun i => shiftRow V W (finSumFinEquiv i)
def leftPoly (v : Col a b → R) := Polynomial.ofFn a (v ∘ Sum.inl)
def rightPoly (v : Col a b → R) := Polynomial.ofFn b (v ∘ Sum.inr)
theorem row_sum (V : Polynomial R) (i : ℕ) (v : Fin a → R) :
    ∑ j : Fin a, (V * Polynomial.X^(j:ℕ)).coeff i * v j =
      (V * Polynomial.ofFn a v).coeff i := by
  rw [ofFn_eq_sum_monomial, mul_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_comm (C _), ← mul_assoc, coeff_mul_C]
theorem dot_row (V W : Polynomial R) (i : ℕ) (v : Col a b → R) :
    shiftRow V W i ⬝ᵥ v = (V*leftPoly v + W*rightPoly v).coeff i := by
  rw [dotProduct, Fintype.sum_sum_type, coeff_add]
  exact congrArg₂ (· + ·) (row_sum V i (v ∘ Sum.inl)) (row_sum W i (v ∘ Sum.inr))
theorem zero_pair {v : Col a b → R} (hl : leftPoly v = 0) (hr : rightPoly v = 0) :
    v = 0 := by
  have h₁ : v ∘ Sum.inl = 0 := injective_ofFn a (hl.trans (ofFn_zero a).symm)
  have h₂ : v ∘ Sum.inr = 0 := injective_ofFn b (hr.trans (ofFn_zero b).symm)
  funext j
  cases j with
  | inl j => exact congrFun h₁ j
  | inr j => exact congrFun h₂ j
theorem tableau_kernel (V W : Polynomial R) (v : Col a b → R) :
    tableau V W a b m *ᵥ v = 0 ↔
      Polynomial.X^m ∣ V*leftPoly v + W*rightPoly v := by
  rw [ X_pow_dvd_iff]
  constructor
  · intro h j hj
    rw [← dot_row]
    exact congrFun h (⟨j,hj⟩ : Fin m)
  intro h
  funext i
  exact (dot_row _ _ i _).trans (h i i.isLt)
theorem square_kernel (V W : Polynomial R) (v : Col a b → R) :
    square V W a b *ᵥ v = 0 ↔
      Polynomial.X^(a+b) ∣ V*leftPoly v + W*rightPoly v := by
  rw [ X_pow_dvd_iff]
  constructor
  · intro h j hj
    obtain ⟨i,hi⟩ := (finSumFinEquiv (m := a) (n := b)).surjective ⟨j,hj⟩
    have hh : shiftRow V W (finSumFinEquiv i) ⬝ᵥ v = 0 := congrFun h i
    rw [dot_row,hi] at hh
    exact hh
  intro h
  funext i
  exact (dot_row _ _ (finSumFinEquiv i) _).trans (h _ (finSumFinEquiv i).isLt)
theorem shifted_product (V : Polynomial R) (v : Fin k → R) :
    (Matrix.of (fun i : Fin a => fun j : Fin k =>
      (V * Polynomial.X^(j:ℕ)).coeff i)) *ᵥ v = toFn a (V*Polynomial.ofFn k v) := by
  funext i
  exact row_sum V i v
def shifts (A B : Polynomial R) (a b k : ℕ) : Matrix (Col a b) (Fin k) R :=
  Matrix.of (Sum.elim
    (fun i j => (A*Polynomial.X^(j:ℕ)).coeff i)
    (fun i j => (B*Polynomial.X^(j:ℕ)).coeff i))
theorem read_left (A B : Polynomial R) (v : Fin k → R) (h : A.natDegree+k ≤ a) :
    leftPoly (shifts A B a b k *ᵥ v) = A*Polynomial.ofFn k v := by
  by_cases hk : k = 0
  · subst k
    have hh : v = 0 := Subsingleton.elim _ _
    simp [hh,leftPoly]
  unfold leftPoly
  have hE : (shifts A B a b k *ᵥ v) ∘ Sum.inl = toFn a (A*Polynomial.ofFn k v) := by
    funext i
    exact row_sum A i v
  rw [hE]
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
    (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
theorem read_right (A B : Polynomial R) (v : Fin k → R) (h : B.natDegree+k ≤ b) :
    rightPoly (shifts A B a b k *ᵥ v) = B*Polynomial.ofFn k v := by
  by_cases hk : k = 0
  · subst k
    have hh : v = 0 := Subsingleton.elim _ _
    simp [hh,rightPoly]
  unfold rightPoly
  have hE : (shifts A B a b k *ᵥ v) ∘ Sum.inr = toFn b (B*Polynomial.ofFn k v) := by
    funext i
    exact row_sum B i v
  rw [hE]
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
    (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
section
variable {E : Type} [Field E] {V W : Polynomial E} {y : ℕ}
theorem approx_of_singular (hy : d < y) (hs : (square V W (y+d) (y-d)).det = 0) :
    ∃ L M, Approx V W d y L M := by
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  rw [square_kernel, show y+d+(y-d)=2*y by omega] at h
  refine ⟨leftPoly v,rightPoly v,?_,ofFn_natDegree_lt (by omega) _,?_,h⟩
  · by_contra! hn
    exact hv (zero_pair hn.1 hn.2)
  · have he : (rightPoly v).natDegree < y-d := ofFn_natDegree_lt (by omega) _
    omega
theorem jet_of_square_run {l u : ℕ} (hd : d < l) (h : l ≤ u)
    (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hs : ∀ y, l ≤ y → y ≤ u → (square V W (y+d) (y-d)).det = 0) :
    ∃ x, d ≤ x ∧ x < l ∧ Nonempty (Primitive V W d x (u+x)) :=
  consecutive hv hw h (fun y hl hu =>
    approx_of_singular (hd.trans_le hl) (hs y hl hu))
end
end Dew71
end
end

/- AtlasDewStack71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Dew71
open Matrix Module
open scoped Classical
variable {I J U E R : Type} [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [CommRing R] [Field E]
def stackDet (e : (I ⊕ J) ≃ U) (M : Matrix I U R) (N : Matrix J U R) : R :=
  ((fromRows M N).submatrix id e).det
theorem stack_factor (e : (I ⊕ J) ≃ U)
    (M : Matrix I U E) (A : Matrix U J E)
    (H : ∀ v, M *ᵥ v = 0 ↔ ∃ w, A *ᵥ w = v)
    (Hin : ∀ v, A *ᵥ v = 0 → v = 0) :
    ∃ c : E, c ≠ 0 ∧ ∀ N : Matrix J U E, stackDet e M N = c * (N*A).det := by
  have ker : LinearMap.ker M.mulVecLin = LinearMap.range A.mulVecLin := by
    ext v
    exact H v
  have surj : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have hd := M.mulVecLin.finrank_range_add_finrank_ker
    have hp := A.mulVecLin.finrank_range_le
    have ht := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    rw [ker,Module.finrank_pi] at hd
    rw [Module.finrank_pi] at hp ht ⊢
    have he := Fintype.card_congr e
    rw [Fintype.card_sum] at he
    omega
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
  have hA : M * A = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec,←mulVec_mulVec]
    exact (H _).mpr ⟨_,rfl⟩
  let T := (fromCols B A).submatrix e id
  have hT : T.det ≠ 0 := by
    intro hd
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hx : fromCols B A *ᵥ v = 0 := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun h j
    rw [fromCols_mulVec] at hx
    have h1 := congrArg (fun z => M *ᵥ z) hx
    change M *ᵥ (_ + _) = M *ᵥ 0 at h1
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hA, hB, one_mulVec,
      zero_mulVec, add_zero, mulVec_zero] at h1
    rw [h1,mulVec_zero,zero_add] at hx
    have h2 := Hin _ hx
    apply hv
    funext i
    cases i with
    | inl i => exact congrFun h1 i
    | inr j => exact congrFun h2 j
  refine ⟨T.det⁻¹,inv_ne_zero hT,fun N => ?_⟩
  apply mul_left_cancel₀ hT
  rw [← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  rw [mul_comm,stackDet,← Matrix.det_mul]
  unfold T
  rw [submatrix_mul_equiv,submatrix_id_id,fromRows_mul_fromCols,hB,hA,
    det_fromBlocks_zero₁₂,det_one,one_mul]
end Dew71
end
end

/- AtlasDewRect71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix
open scoped Classical
variable {E : Type} [Field E] {V W : Polynomial E} {x d a b m k n : ℕ}
theorem same_pair {v w : Col a b → E} (l : leftPoly v = leftPoly w)
    (r : rightPoly v = rightPoly w) : v = w := by
  have hl : v ∘ Sum.inl = w ∘ Sum.inl := injective_ofFn a l
  have hr : v ∘ Sum.inr = w ∘ Sum.inr := injective_ofFn b r
  funext j
  cases j with
  | inl j => exact congrFun hl j
  | inr j => exact congrFun hr j
namespace Primitive
variable (p : Primitive V W d x n)
theorem shift_injective (ha : a=x+d+k) (v : Fin k → E)
    (h : shifts p.A p.B a b k *ᵥ v = 0) : v = 0 := by
  have h' : p.A * ofFn k v = 0 := by
    rw [← read_left (b := b) p.A p.B v
      (show p.A.natDegree+k ≤ a from by have := p.capA; omega),h]
    exact ofFn_zero _
  exact injective_ofFn _ ((mul_eq_zero.mp h').resolve_left p.nonzeroA |>.trans
    (ofFn_zero _).symm)
theorem rectangular (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hk : 0 < k) (v : Col a b → E) :
    tableau V W a b m *ᵥ v = 0 ↔ ∃ w, shifts p.A p.B a b k *ᵥ w = v := by
  have hd := p.capB
  have hl : p.A.natDegree+k ≤ a := by have := p.capA; omega
  have hr : p.B.natDegree+k ≤ b := by omega
  rw [tableau_kernel,hm]
  have H := p.kernel (L := leftPoly v) (M := rightPoly v) hv (by omega) hk
  constructor
  · intro h
    have h₁ : (leftPoly v).natDegree < a := ofFn_natDegree_lt (by omega) _
    have h₂ : (rightPoly v).natDegree < b := ofFn_natDegree_lt (by omega) _
    obtain ⟨C,hc,hA,hB⟩ := H.mp ⟨by omega,by omega,h⟩
    refine ⟨toFn k C, same_pair ?_ ?_⟩
    · rw [read_left _ _ _ hl, ofFn_comp_toFn_eq_id_of_natDegree_lt hc, hA,mul_comm]
    · rw [read_right _ _ _ hr, ofFn_comp_toFn_eq_id_of_natDegree_lt hc, hB,mul_comm]
  rintro ⟨w,hw⟩
  refine (H.mpr ⟨ofFn k w,ofFn_natDegree_lt hk _,?_,?_⟩).2.2
  · rw [← hw, read_left _ _ _ hl,mul_comm]
  · rw [← hw, read_right _ _ _ hr,mul_comm]
theorem multiplier (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hk : 0 < k) (e : (Fin m ⊕ Fin k) ≃ Col a b) :
    ∃ c : E, c ≠ 0 ∧ ∀ N : Matrix (Fin k) (Col a b) E,
      stackDet e (tableau V W a b m) N = c * (N*shifts p.A p.B a b k).det :=
  stack_factor e _ _ (p.rectangular hv ha hb hm hp hk) (p.shift_injective ha)
end Primitive
end Dew71
end
end

/- AtlasDewDen71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical
variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J]
  {x w : J → E} {D n t d k : ℕ} {ρ : E →+* F}
  {V W A B : Polynomial F}
namespace Duo
variable (g : Duo x w univ D)
theorem unit_at_zero (hx : ∀ i, x i ≠ 0) :
    eval 0 g.P*eval 0 g.S-eval 0 g.Q*eval 0 g.R ≠ 0 := by
  rw [←eval_mul,←eval_mul,←eval_sub,g.det,locator,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _ => by
    rw [eval_sub,eval_X,eval_C,zero_sub]
    exact neg_ne_zero.mpr (hx _)
theorem mix_independent (hx : ∀ i, x i ≠ 0)
    (hp : eval 0 (g.mixP ρ A B) = 0) (hq : eval 0 (g.mixQ ρ A B) = 0) :
    eval 0 A = 0 ∧ eval 0 B = 0 := by
  let D := g.lift ρ
  have hh := D.unit_at_zero (fun i => (map_ne_zero_iff ρ ρ.injective).mpr (hx i))
  change eval 0 (D.P*A+D.R*B) = 0 at hp
  change eval 0 (D.Q*A+D.S*B) = 0 at hq
  rw [eval_add,eval_mul,eval_mul] at hp hq
  constructor
  · apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval 0 D.S * hp - eval 0 D.R * hq
  · apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval 0 D.P * hq - eval 0 D.Q * hp
theorem mix_degree (ρ : E →+* F) (A B : Polynomial F)
    (ha : g.a+A.natDegree ≤ n) (hb : g.b+B.natDegree ≤ n)
    (hq : g.mixQ ρ A B ≠ 0) :
    (g.mixQ ρ A B).natDegree + D ≤ n := by
  have H : Fit D n (g.mixP ρ A B) (g.mixQ ρ A B) :=
    (g.lift ρ).fitL.combine (g.lift ρ).fitR A B ha hb
  exact H.den.resolve_left hq
theorem active (hx : Function.Injective x)
    (ha : g.a+A.natDegree ≤ n) (hb : g.b+B.natDegree ≤ n)
    (hq : g.mixQ ρ A B ≠ 0) (hn : n < Fintype.card J + D) :
    (g.retained ρ A B).Nonempty := by
  by_contra hempty
  have hall (i : J) (_ : i ∈ (univ : Finset J)) : eval ((ρ ∘ x) i) (g.mixQ ρ A B) = 0 :=
    not_not.mp fun h => hempty ⟨i,(g.mem_retained _ _ _ _).mpr h⟩
  have hh := Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq
    (ρ.injective.comp hx).injOn hall
  rw [card_univ] at hh
  have := g.mix_degree _ _ _ ha hb hq
  omega
end Duo
theorem Primitive.mix_nonzero (p : Primitive V W d t n) (g : Duo x w univ D)
    (ρ : E →+* F) (u : F) (hx : ∀ i, x i ≠ 0) (hn : 0 < n)
    (hv : eval 0 V = eval 0 (g.P.map ρ) - u*eval 0 (g.Q.map ρ))
    (hw : eval 0 W = eval 0 (g.R.map ρ) - u*eval 0 (g.S.map ρ)) :
    g.mixQ ρ p.A p.B ≠ 0 := by
  have hc : eval 0 (V*p.A+W*p.B) = 0 := by
    obtain ⟨G,hG⟩ := p.contact
    rw [hG,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul]
  rw [eval_add,eval_mul,eval_mul,hv,hw] at hc
  intro h
  have hq : eval 0 (g.mixQ ρ p.A p.B) = 0 := by rw [h,eval_zero]
  have hp : eval 0 (g.mixP ρ p.A p.B) = 0 := by
    unfold Duo.mixQ at hq
    unfold Duo.mixP
    rw [eval_add,eval_mul,eval_mul] at hq ⊢
    linear_combination hc + u*hq
  obtain ⟨hA,hB⟩ := g.mix_independent hx hp hq
  obtain ⟨L,M,hLM⟩ := p.gcd
  have he := congrArg (eval (0:F)) hLM
  rw [eval_add,eval_mul,eval_mul,hA,hB,mul_zero,mul_zero,zero_add,eval_one] at he
  exact zero_ne_one he
end Dew71
end
end

/- AtlasDewPrice71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical
variable {x d m a b k e : ℕ}
def ladder (m : ℕ) := ∑ i : Fin m, i.val
def baseWeight (a b : ℕ) := ∑ j : Col a b, index j
def tailWeight (e k : ℕ) := k*e+ladder k
def tariff (d x k e : ℕ) := x*x-d*d+k*e
theorem ladder_eq (m : ℕ) : 2*ladder m + m = m*m := by
  rw [ladder,Fin.sum_univ_eq_sum_range (fun i => i),mul_comm,sum_range_id_mul_two]
  cases m <;> simp only [Nat.succ_sub_one,Nat.zero_sub] <;> ring
theorem base_eq (a b : ℕ) : baseWeight a b = ladder a+ladder b := by
  rw [baseWeight,Fintype.sum_sum_type]
  rfl
theorem sum_lower (s : Finset ℕ) :
    s.card*s.card ≤ 2*(∑ i ∈ s, i)+s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s h ih =>
    have hn : i ∉ s := fun hi => (h _ hi).false
    have hs : s ⊆ range i := fun j hj => mem_range.mpr (h j hj)
    have hc : s.card ≤ i := by simpa using card_le_card hs
    rw [card_insert_of_notMem hn,sum_insert hn]
    nlinarith only [hc,ih]
theorem tail_le (f : Fin k → Fin (e+k)) (hf : Function.Injective f) :
    (∑ i, (f i).val) ≤ tailWeight e k := by
  let g := fun i => e+k-1-(f i).val
  have hg : Function.Injective g := by
    intro i j h
    apply hf
    apply Fin.ext
    unfold g at h
    have := (f i).isLt
    have := (f j).isLt
    omega
  have hlo := sum_lower (univ.image g)
  rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hlo
  have ht : (∑ i, (f i).val)+(∑ i, g i)+k = k*(e+k) := by
    have ht : (∑ i, ((f i).val+g i+1)) = ∑ _ : Fin k, (e+k) := by
      exact sum_congr rfl fun i _ => by unfold g; have := (f i).isLt; omega
    simpa [sum_add_distrib] using ht
  unfold tailWeight
  nlinarith only [hlo,ht,ladder_eq k]
theorem price_identity (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hd : d ≤ x) (e : ℕ) :
    ladder m + tailWeight e k = baseWeight a b + tariff d x k e := by
  rw [base_eq,tailWeight,tariff]
  have hx : x*x-d*d+d*d=x*x := Nat.sub_add_cancel (Nat.mul_le_mul hd hd)
  have ha₂ := congrArg (fun i : ℕ => i*i) ha
  have hm₂ := congrArg (fun i : ℕ => i*i) hm
  have hb' : b*b + 2*d*(x+k) = (x+k)*(x+k)+d*d := by
    rw [←hb]
    ring
  nlinarith only [hx,ha,hb,hm,ha₂,hm₂,hb',ladder_eq a,ladder_eq b,
    ladder_eq m,ladder_eq k]
theorem square_identity (hd : d ≤ x) :
    ladder (x+d+(x-d)) = baseWeight (x+d) (x-d) + (x*x-d*d) := by
  have h := price_identity (a:=x+d) (b:=x-d) (k:=0) (m:=x+d+(x-d))
    (by omega) (by omega) (by omega) hd 0
  simpa [tailWeight,tariff,show ladder 0 = 0 by simp [ladder]] using h
end Dew71
end
end

/- AtlasDewWeight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ I : Type} [Field E] [Fintype I] [DecidableEq I] {w : σ → ℕ}
  {c s n d x a b r q i j : ℕ}
def Priced (w : σ → ℕ) (c s i j : ℕ) (p : MvPolynomial σ E) : Prop :=
  p ≠ 0 → j ≤ i ∧ WeightCap w ((i-j)*c+s) p
theorem price_det {M : Matrix I I (MvPolynomial σ E)} (u v h : I → ℕ)
    (hh : ∀ i j, Priced w c (h i) (u i) (v j) (M i j))
    (hu : (∑ i,u i) ≤ r + ∑ i,v i) (ht : (∑ i,h i) ≤ q) :
    WeightCap w (r*c+q) M.det := by
  rw [det_apply']
  refine WeightCap.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=σ) (R:=E))]
  refine WeightCap.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he]
    exact WeightCap.zero
  have hc (i : I) := hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  apply (WeightCap.prod (fun i _ => (hc i).2)).mono
  rw [sum_add_distrib,←sum_mul,Equiv.sum_comp π h]
  refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
  have hu' : (∑ i,(u (π i)-v i))+(∑ i,v i) ≤ r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  omega
structure Budget (w : σ → ℕ) (c s n : ℕ) (V W : Polynomial (MvPolynomial σ E)) : Prop where
  left : ∀ i < n, WeightCap w (i*c+s) (V.coeff i)
  right : ∀ i < n, WeightCap w (i*c+s) (W.coeff i)
variable {V W : Polynomial (MvPolynomial σ E)}
theorem price_shift (h : ∀ i < n, WeightCap w (i*c+s) (V.coeff i)) (hi : i < n) :
    Priced w c s i j ((V*Polynomial.X^j).coeff i) := by
  rw [coeff_mul_X_pow']
  split_ifs with hj
  · exact fun _ => ⟨hj,h _ (by omega)⟩
  exact fun hn => (hn rfl).elim
theorem Budget.row (h : Budget w c s n V W) (hi : i < n) (j : Col a b) :
    Priced w c s i (index j) (shiftRow V W i j) := by
  cases j with
  | inl j => exact price_shift h.left hi
  | inr j => exact price_shift h.right hi
theorem Budget.square (h : Budget w c s n V W) (hd : d ≤ x) (hn : 2*x ≤ n) :
    WeightCap w ((x*x-d*d)*c+2*x*s) (Dew71.square V W (x+d) (x-d)).det := by
  refine price_det (fun i => (finSumFinEquiv i).val) index (fun _ => s)
    (fun i j => h.row ((finSumFinEquiv i).isLt.trans_le (by omega)) j) ?_ ?_
  · rw [Equiv.sum_comp finSumFinEquiv Fin.val]
    exact le_of_eq ((square_identity hd).trans (add_comm _ _))
  · rw [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      smul_eq_mul,show x+d+(x-d)=2*x by omega]
end Dew71
end
end

/- AtlasDewPanel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset
open scoped Classical
variable {R E : Type} [CommRing R] [Field E] {m n a b k : ℕ}
  {φ : R →+* E} {D : R} {V W : Polynomial R} {P Q : Polynomial E}
structure Presents (φ : R →+* E) (D : R) (V W : Polynomial R)
    (P Q : Polynomial E) (m : ℕ) : Prop where
  unit : φ D ≠ 0
  left : ∀ i < m, φ (V.coeff i) = (φ D)^i * P.coeff i
  right : ∀ i < m, φ (W.coeff i) = (φ D)^i * Q.coeff i
def panel (D : R) (V W : Polynomial R) (a b m : ℕ) :
    Matrix (Fin m) (Col a b) R :=
  Matrix.of fun i j => D^index j * shiftRow V W i j
def weighed (D : R) (V W : Polynomial R) (a b : ℕ) :
    Matrix (Col a b) (Col a b) R :=
  Matrix.of fun i j => D^index j * square V W a b i j
theorem det_weighed :
    (weighed D V W a b).det =
      (∏ j : Col a b, D^index j) * (square V W a b).det :=
  Matrix.det_mul_row _ _
theorem short_shift (h : ∀ i < m, φ (V.coeff i) = (φ D)^i * P.coeff i)
    {i : ℕ} (hi : i < m) (j : ℕ) :
    φ (D^j * (V * Polynomial.X^j).coeff i) =
      (φ D)^i * (P * Polynomial.X^j).coeff i := by
  rw [coeff_mul_X_pow', coeff_mul_X_pow',map_mul,map_pow]
  by_cases hh : j ≤ i
  · rw [ite_eq_left hh,ite_eq_left hh,h _ (by omega),← mul_assoc,← pow_add,Nat.add_sub_of_le hh]
  rw [ite_eq_right hh,ite_eq_right hh,map_zero,mul_zero,mul_zero]
namespace Presents
variable (h : Presents φ D V W P Q n)
include h in
theorem row {i : ℕ} (hi : i < n) (j : Col a b) :
    φ (D^index j * shiftRow V W i j) = (φ D)^i * shiftRow P Q i j := by
  cases j with
  | inl j => exact short_shift h.left hi j
  | inr j => exact short_shift h.right hi j
include h in
theorem square_det (hn : a+b ≤ n) :
    φ (∏ j : Col a b, D^index j) * φ (square V W a b).det =
      (∏ i : Col a b, (φ D)^(finSumFinEquiv i).val) * (square P Q a b).det := by
  rw [← map_mul, ← det_weighed, RingHom.map_det,← det_mul_column]
  congr 1
  ext i j
  exact h.row ((finSumFinEquiv i).isLt.trans_le hn) j
include h in
theorem square_zero (hn : a+b ≤ n) :
    φ (square V W a b).det = 0 ↔ (square P Q a b).det = 0 := by
  have hd₁ : φ (∏ j : Col a b, D^index j) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ h.unit
  have hd₂ : (∏ i : Col a b, (φ D)^(finSumFinEquiv i).val) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ h.unit
  have hc := congrArg (· = 0) (h.square_det hn)
  simpa only [mul_eq_zero,hd₁,hd₂,false_or] using Iff.of_eq hc
include h in
theorem stack_det (hn : m ≤ n) (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (N : Matrix (Fin k) (Col a b) R) :
    φ (stackDet e (panel D V W a b m) N) =
      (∏ i : Fin m, (φ D)^i.val) * stackDet e (tableau P Q a b m) (N.map φ) := by
  let v : Fin m ⊕ Fin k → E := Sum.elim (fun i => (φ D)^i.val) (fun _ => 1)
  have hp : (∏ i : Fin m, (φ D)^i.val) = ∏ i, v i := by
    simp [Fintype.prod_sum_type,v]
  rw [hp,stackDet,stackDet, RingHom.map_det, ← det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i => exact h.row (i.isLt.trans_le hn) (e j)
  | inr i =>
    change φ (N i (e j)) = 1 * φ (N i (e j))
    simp
end Presents
end Dew71
end
end

/- AtlasDewLaplace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Finset
open scoped Classical
variable {R I J U V : Type} [CommRing R] [Fintype I] [Fintype J] [Fintype V]
  [DecidableEq I] [DecidableEq J]
theorem stack_transpose (e : (I ⊕ J) ≃ U) (M : Matrix I U R) (N : Matrix J U R) :
    stackDet e M N = ((fromRows M N).submatrix id e).transpose.det :=
  (det_transpose _).symm
theorem stack_sum (e : (I ⊕ J) ≃ U) (M : Matrix I U R)
    (B : Matrix J V R) (A : Matrix V U R) :
    stackDet e M (B*A) =
      ∑ f : J → V, (∏ i, B i (f i)) * stackDet e M (A.submatrix f id) := by
  simp only [stack_transpose,det_apply',transpose_apply,submatrix_apply,id_eq,
    Fintype.prod_sum_type,fromRows_apply_inl,fromRows_apply_inr,Matrix.mul_apply]
  simp_rw [prod_univ_sum (fun _ : J => (univ : Finset V)) (fun j v => B j v * A v _),
    Fintype.piFinset_univ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib]
  ring
omit [Fintype V] in
theorem stack_repeat (e : (I ⊕ J) ≃ U) (M : Matrix I U R)
    (A : Matrix V U R) {f : J → V} (h : ¬Function.Injective f) :
    stackDet e M (A.submatrix f id) = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hij⟩ := h
  have hne : (Sum.inr i : I ⊕ J) ≠ Sum.inr j := fun hh => hij (Sum.inr.inj hh)
  unfold stackDet
  apply Matrix.det_zero_of_row_eq hne
  funext l
  simp only [submatrix_apply,id_eq,fromRows_apply_inr,he]
end Dew71
end
end

/- AtlasDewTail71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset
open scoped Classical
variable {E : Type} [Field E] {m n a b k : ℕ}
def pairColumns (U V : Polynomial E) {a b : ℕ} : Col a b → Polynomial E :=
  Sum.elim (fun j => U * Polynomial.X^(j:ℕ)) (fun j => V * Polynomial.X^(j:ℕ))
def completion (U V : Polynomial E) (L : Fin k → Polynomial E →ₗ[E] E) (a b : ℕ) :
    Matrix (Fin k) (Col a b) E :=
  Matrix.of fun i j => L i (pairColumns U V j)
def jetRow (c : E) (i : ℕ) : Polynomial E →ₗ[E] E :=
  lcoeff E i ∘ₗ taylor c
def jetBlock (P : Polynomial E) (c : E) (k : ℕ) : Matrix (Fin k) (Fin k) E :=
  Matrix.of fun i j => (taylor c (P * Polynomial.X^(j:ℕ))).coeff i
theorem block_det (P : Polynomial E) (c : E) (k : ℕ) :
    (jetBlock P c k).det = (eval c P)^k := by
  let L := Matrix.of fun i j : Fin k => (taylor c P * Polynomial.X^(j:ℕ)).coeff i
  let U := Matrix.of fun i j : Fin k => (taylor c (Polynomial.X^(j:ℕ) : Polynomial E)).coeff i
  have hL : L.IsLowerTriangular := by
    intro i j h
    change i.val < j.val at h
    rw [show L i j = _ from Matrix.of_apply _ _ _,coeff_mul_X_pow',ite_eq_right (by omega)]
  have hU : U.IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor,natDegree_X_pow]; exact h)
  have mU (i : Fin k) : U i i = 1 := by
    have h := coeff_taylor_natDegree c (Polynomial.X^(i:ℕ) : Polynomial E)
    rw [natDegree_X_pow,leadingCoeff_X_pow] at h
    exact h
  have mL (i : Fin k) : L i i = eval c P := by
    dsimp only [L,Matrix.of_apply]
    rw [coeff_mul_X_pow',ite_eq_left le_rfl, Nat.sub_self,taylor_coeff_zero]
  have h : jetBlock P c k = L*U := by
    ext i j
    rw [Matrix.mul_apply,jetBlock,Matrix.of_apply,taylor_mul]
    change _ = ∑ r : Fin k, (taylor c P * Polynomial.X^(r:ℕ)).coeff i *
      toFn k (taylor c (Polynomial.X^(j:ℕ) : Polynomial E)) r
    rw [row_sum,ofFn_comp_toFn_eq_id_of_natDegree_lt
      (by rw [natDegree_taylor,natDegree_X_pow]; exact j.isLt)]
  rw [h,det_mul,det_of_isLowerTriangular L hL,det_of_isUpperTriangular hU]
  simp [mL,mU]
theorem functional_sum (L : Polynomial E →ₗ[E] E) (P : Polynomial E) (v : Fin a → E) :
    ∑ j : Fin a, L (P * Polynomial.X^(j:ℕ)) * v j =
      L (P * Polynomial.ofFn a v) := by
  rw [ofFn_eq_sum_monomial,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul,mul_comm]
theorem functional_pair (L : Polynomial E →ₗ[E] E) (U V : Polynomial E)
    (v : Col a b → E) :
    (fun j => L (pairColumns U V j)) ⬝ᵥ v = L (U * leftPoly v + V * rightPoly v) := by
  rw [dotProduct,Fintype.sum_sum_type,map_add]
  exact congrArg₂ (· + ·) (functional_sum L U (v ∘ Sum.inl)) (functional_sum L V (v ∘ Sum.inr))
theorem completion_mul (A B U V : Polynomial E) (L : Fin k → Polynomial E →ₗ[E] E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b) (i j : Fin k) :
    (completion U V L a b * shifts A B a b k) i j =
      L i ((U*A+V*B)*Polynomial.X^(j:ℕ)) := by
  let v := (shifts A B a b k).col j
  have hA : leftPoly v = A*Polynomial.X^(j:ℕ) := by
    change ofFn a (toFn a (A*Polynomial.X^(j:ℕ))) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
  have hB : rightPoly v = B*Polynomial.X^(j:ℕ) := by
    change ofFn b (toFn b (B*Polynomial.X^(j:ℕ))) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
  change (fun j => L i (pairColumns U V j)) ⬝ᵥ v = _
  rw [functional_pair,hA,hB,add_mul,mul_assoc,mul_assoc V]
theorem jet_completion (A B U V : Polynomial E) (c : E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b) :
    (completion U V (fun i : Fin k => jetRow c i) a b * shifts A B a b k).det =
      (eval c (U*A+V*B))^k := by
  rw [←block_det]
  congr 1
  ext i j
  exact completion_mul A B U V _ ha hb i j
end Dew71
end
end

/- AtlasDewDefect71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical
variable {E σ I J U V : Type} [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
  {d m : ℕ} {a : σ → E}
local notation "R" => MvPolynomial σ E
theorem rank_defect {M : Matrix I I R} (P : U → I → E) (Q : U → I → E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = ∑ l, P l i * Q l j)
    (he : Fintype.card U + m ≤ Fintype.card I) :
    M.det ∈ thick a m := by
  let v := (Fintype.equivFin I).symm
  let u := (Fintype.equivFin U).symm
  rw [←det_submatrix_equiv_self v M]
  refine Koala73.Window.defect (fun l i => P (u l) (v i))
    (fun l j => Q (u l) (v j)) (fun i j => ?_) he
  rw [submatrix_apply,h]
  exact (Equiv.sum_comp u (fun l => P l (v i) * Q l (v j))).symm
theorem coefficient_identity (L : Polynomial E →ₗ[E] E) {P : Polynomial E}
    (h : P.natDegree < d) :
    L P = ∑ i : Fin d, L (Polynomial.X^(i:ℕ)) * P.coeff i := by
  conv => lhs; rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt h,ofFn_eq_sum_monomial]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul,mul_comm]
  rfl
theorem row_defect {M : Matrix I I R} (L : I → Polynomial E →ₗ[E] E) (P : I → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I) :
    M.det ∈ thick a m := by
  refine rank_defect (fun (l : Fin d) i => L i (Polynomial.X^(l:ℕ)))
    (fun l j => (P j).coeff l) (fun i j => ?_) (by rwa [Fintype.card_fin])
  rw [h]
  exact coefficient_identity _ (hp _)
theorem stack_defect (e : (I ⊕ J) ≃ V) {M : Matrix I V R} (N : Matrix J V R)
    (L : I → Polynomial E →ₗ[E] E) (P : V → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I) :
    stackDet e M N ∈ thick a m := by
  let A : Fin d ⊕ J → I ⊕ J → E := Sum.elim
    (fun l => Sum.elim (fun i => L i (Polynomial.X^(l:ℕ))) (fun _ => 0))
    (fun l => Sum.elim (fun _ => 0) (fun j => if l=j then 1 else 0))
  let B : Fin d ⊕ J → I ⊕ J → E := Sum.elim (fun l j => (P (e j)).coeff l)
    (fun i j => MvPolynomial.eval a (N i (e j)))
  refine rank_defect A B (fun i j => ?_) (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  cases i with
  | inl i =>
    change MvPolynomial.eval a (M i (e j)) = _
    rw [h,Fintype.sum_sum_type]
    simp only [A,B,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
    exact coefficient_identity _ (hp _)
  | inr i =>
    change MvPolynomial.eval a (N i (e j)) = _
    simp [A,B,Fintype.sum_sum_type,ite_mul]
theorem stack_full_defect (e : (I ⊕ J) ≃ V) {M : Matrix I V R} {N : Matrix J V R}
    (L : I → Polynomial E →ₗ[E] E) (W : J → Polynomial E →ₗ[E] E) (P : V → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hw : ∀ i j, MvPolynomial.eval a (N i j) = W i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I+Fintype.card J) :
    stackDet e M N ∈ thick a m := by
  refine row_defect (Sum.elim L W) (P ∘ e) (fun i j => ?_) (fun j => hp _)
    (by rwa [Fintype.card_sum])
  cases i with
  | inl i => exact h i _
  | inr i => exact hw i _
end Dew71
end
end
end UnitFrost085

section UnitFrost086
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewOrder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] {m n a b k d r : ℕ} {s : σ → E}
variable {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)} {P Q H : Polynomial E}
def factorRow (c : E) (H : Polynomial E) (i : ℕ) : Polynomial E →ₗ[E] E :=
  c^i • (lcoeff E i ∘ₗ LinearMap.mulLeft E H)
structure Short (P Q : Polynomial E) (a b d : ℕ) : Prop where
  left : P.natDegree + a ≤ d
  right : Q.natDegree + b ≤ d
theorem Short.bound (h : Short P Q a b d) (j : Col a b) :
    (pairColumns P Q j).natDegree < d := by
  cases j with
  | inl j =>
    change (P*Polynomial.X^(j:ℕ)).natDegree < _
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];have := h.left;omega)
  | inr j =>
    change (Q*Polynomial.X^(j:ℕ)).natDegree < _
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];have := h.right;omega)
namespace Trace
theorem factors (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    {i : ℕ} (hi : i < n) (j : Col a b) :
    MvPolynomial.eval s (D^index j * shiftRow V W i j) =
      factorRow (MvPolynomial.eval s D) H i (pairColumns P Q j) := by
  rw [h.row hi]
  cases j with
  | inl j =>
    change _ * ((H*P)*Polynomial.X^(j:ℕ)).coeff i =
      _ * (H*(P*Polynomial.X^(j:ℕ))).coeff i
    rw [mul_assoc]
  | inr j =>
    change _ * ((H*Q)*Polynomial.X^(j:ℕ)).coeff i =
      _ * (H*(Q*Polynomial.X^(j:ℕ))).coeff i
    rw [mul_assoc]
theorem square_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : a+b ≤ n) (hd : Short P Q a b d) (he : d+r ≤ a+b) :
    (square V W a b).det ∈ thick s r := by
  have hne : MvPolynomial.eval s (∏ j : Col a b, D^index j) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ h.unit
  apply Koala73.Window.cancel hne
  rw [←det_weighed]
  refine row_defect (fun i => factorRow (MvPolynomial.eval s D) H (finSumFinEquiv i))
    (pairColumns P Q) (fun i j => factors h ((finSumFinEquiv i).isLt.trans_le hn) _)
    hd.bound (by simpa using he)
theorem stack_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : m ≤ n) (hd : Short P Q a b d) (he : d+r ≤ m)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (N : Matrix (Fin k) (Col a b) (MvPolynomial σ E)) :
    stackDet e (panel D V W a b m) N ∈ thick s r := by
  refine stack_defect e N (fun i => factorRow (MvPolynomial.eval s D) H i)
    (pairColumns P Q) (fun i j => factors h (i.isLt.trans_le hn) _) hd.bound ?_
  simpa using he
theorem miss_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : m ≤ n) (hd : Short P Q a b d) (he : d+r ≤ m+k)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (c : E) :
    stackDet e (panel D V W a b m)
      ((completion P Q (fun i : Fin k => jetRow c i) a b).map MvPolynomial.C) ∈
        thick s r := by
  refine stack_full_defect e (fun i => factorRow (MvPolynomial.eval s D) H i)
    (fun i => jetRow c i) (pairColumns P Q) (fun i j => factors h (i.isLt.trans_le hn) _)
    (fun i j => ?_) hd.bound (by simpa using he)
  rw [Matrix.map_apply,MvPolynomial.eval_C]
  rfl
end Trace
end Dew71
end
end

/- AtlasDewCommon71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r : ℕ} {s : σ → E}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
def Near (φ : MvPolynomial σ E →+* F) (s : σ → E) (n : ℕ)
    (P : MvPolynomial σ E) : Prop :=
  P ∈ RingHom.ker φ ⊔ thick s n
theorem Near.cancel {p q : MvPolynomial σ E} (h : Near φ s n (q*p))
    (hu : MvPolynomial.eval s q ≠ 0) : Near φ s n p := by
  induction n with
  | zero =>
    apply Ideal.mem_sup_right
    exact in_thick.mpr fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have h₀ := ih ((sup_le_sup_left (thick_anti s (Nat.le_succ n)) _) h)
    have hv : MvPolynomial.C (MvPolynomial.eval s q)-q ∈ thick s 1 := by
      rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
    obtain ⟨u,hu',v,hv',he⟩ := Submodule.mem_sup.mp h₀
    have h₁ : Near φ s (n+1) (p*(MvPolynomial.C (MvPolynomial.eval s q)-q)) := by
      rw [←he,add_mul]
      exact Submodule.mem_sup.mpr
        ⟨_,Ideal.mul_mem_right _ _ hu',_,thick_mul hv' hv,rfl⟩
    have h₂ := Ideal.mul_mem_left (RingHom.ker φ ⊔ thick s (n+1))
      (MvPolynomial.C ((MvPolynomial.eval s q)⁻¹)) (Ideal.add_mem _ h₁ h)
    rwa [mul_comm p,sub_mul,sub_add_cancel,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,
      map_one,one_mul] at h₂
theorem near_of_equal {p q : MvPolynomial σ E}
    (he : φ p = φ q) (h : q ∈ thick s n) : Near φ s n p := by
  have hh : p-q ∈ RingHom.ker φ := by rw [RingHom.mem_ker,map_sub,he,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,hh,_,h,sub_add_cancel _ _⟩
structure Common (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (D : MvPolynomial σ E)
    (P Q : Polynomial (MvPolynomial σ E)) (A B : Polynomial F) where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  unit : φ D ≠ 0
  capA : A.natDegree+k ≤ a
  capB : B.natDegree+k ≤ b
  c : F
  ne : c ≠ 0
  mul : ∀ N : Matrix (Fin k) (Col a b) E,
    φ (stackDet e (panel D P Q a b m) (N.map MvPolynomial.C)) =
      c * (N.map ρ * shifts A B a b k).det
theorem Primitive.common (p : Primitive V W d x n)
    (hφ : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (h : Presents φ D P Q V W r)
    (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hr : m ≤ r) (hk : 0 < k)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) :
    Nonempty (Common φ ρ e D P Q p.A p.B) := by
  obtain ⟨c,hc,H⟩ := p.multiplier hv ha hb hm hp hk e
  let g := ∏ i : Fin m, (φ D)^i.val
  have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ h.unit
  refine ⟨⟨hφ,h.unit,by have := p.capA;omega,by have := p.capB;omega,
    g*c,mul_ne_zero hg hc,fun N => ?_⟩⟩
  have hmap : (N.map (MvPolynomial.C (σ:=σ))).map φ = N.map ρ :=
    Matrix.ext fun i j => hφ _
  rw [h.stack_det hr,hmap,H,←mul_assoc]
end Dew71
end
end

/- AtlasDewLive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {z : K} {ι : K →+* E} {u : E}
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s (94504+2*f.gap)}
  {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
  {j : σ → E} {A B : Polynomial F} {n t y a k m : ℕ}
theorem basic_order {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
    {H L M : Polynomial E} {j : σ → E} {n y d δ : ℕ}
    (h : Presents (MvPolynomial.eval j) D V W (H*L) (H*M) n)
    (hn : 2*y ≤ n) (hd : d ≤ δ) (hy : δ ≤ y)
    (hs : Short L M (y+d) (y-d) (y+δ)) :
    (Dew71.square V W (y+d) (y-d)).det ∈ thick j (y-δ) := by
  exact Trace.square_order h (by omega) hs (by omega)
namespace Family.Basis
def Sample (b : f.Basis) (ι : K →+* E) (u : E) (D : MvPolynomial σ E)
    (V W : Polynomial (MvPolynomial σ E)) (n : ℕ) (z : K) (j : σ → E) : Prop :=
  Presents (MvPolynomial.eval j) D V W
    (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem Sample.present (h : b.Sample ι u D V W n z j) (l : b.Locator z) :
    Presents (MvPolynomial.eval j) D V W
      (translate ι u (f.hitLoc z)*translate ι u l.M)
      (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n := by
  rw [←translate_mul,←translate_mul,←l.splitL,←l.splitR]
  exact h
theorem Locator.short (l : b.Locator z) (ι : K →+* E) (u : E) (hy : b.d ≤ y) :
    Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+f.gap) := by
  constructor
  · rw [translate_degree]
    have := l.heightM
    omega
  rw [translate_degree,natDegree_neg]
  have := l.heightL
  omega
theorem Sample.square (h : b.Sample ι u D V W n z j) (hz : z ∈ f.labels)
    {δ : ℕ} (hδ : f.gap=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    (Dew71.square V W (y+b.d) (y-b.d)).det ∈ thick j (y-δ) := by
  let l : b.Locator z := Classical.choice (b.exists_locator hz)
  have hb : b.d ≤ δ := b.range.trans_eq hδ
  have hd := hb.trans hy
  have hs := l.short ι u hd
  rw [hδ] at hs
  exact basic_order (Sample.present h l) hn hb hy hs
end Family.Basis
end Dew71
end
end

/- AtlasDewGeneric71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}
theorem moving_first {P Q : Polynomial E} (h : ∀ c, v ≠ ρ c)
    (hp : eval 0 Q = 0 → eval 0 P ≠ 0)
    (hv : eval 0 V = eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)) :
    ¬ Polynomial.X ∣ V := by
  intro hd
  obtain ⟨G,hG⟩ := hd
  rw [hG,eval_mul,eval_X,zero_mul] at hv
  have h₀ (U : Polynomial E) : eval 0 (U.map ρ) = ρ (eval 0 U) := by
    simpa only [map_zero] using eval_map_apply (p:=U) ρ 0
  rw [h₀,h₀] at hv
  by_cases hq : eval 0 Q = 0
  · rw [hq,map_zero,mul_zero,sub_zero] at hv
    exact (map_ne_zero_iff ρ ρ.injective).mpr (hp hq) hv.symm
  apply h (eval 0 P/eval 0 Q)
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq)]
  exact (sub_eq_zero.mp hv.symm).symm
structure Generic (b : f.Basis) (ι : K →+* E) (u : E)
    (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (V W : Polynomial F) (v : F) (n : ℕ) : Prop where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  fresh : ∀ i, nodeAt ι u i ≠ 0
  moving : ∀ c, v ≠ ρ c
  presents : Presents φ D P Q V W n
  left : eval 0 V = eval 0 ((b.shift ι u).P.map ρ) - v*eval 0 ((b.shift ι u).Q.map ρ)
  right : eval 0 W = eval 0 ((b.shift ι u).R.map ρ) - v*eval 0 ((b.shift ι u).S.map ρ)
namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)
include h in
theorem liveL : ¬ Polynomial.X ∣ V := by
  refine moving_first h.moving ?_ h.left
  intro hq hp
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem liveR : ¬ Polynomial.X ∣ W := by
  refine moving_first h.moving ?_ h.right
  intro hs hr
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hs,hr,mul_zero,mul_zero,sub_zero]
end Generic
end Dew71
end
end

/- AtlasDewFeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c : ℕ} {w : σ → ℕ}
def defect (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) (P Q : Polynomial E) :=
  ofFn n fun i => D^i.val * MvPolynomial.C (P.coeff i) -
    ∑ j ∈ antidiagonal i.val, (D^j.1 * MvPolynomial.C (Q.coeff j.1)) * G j.2
theorem defect_cap (hD : WeightCap w c D)
    (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) (P Q : Polynomial E)
    (i : ℕ) (hi : i < n) :
    WeightCap w (i*c+c) ((defect D G n P Q).coeff i) := by
  rw [defect,ofFn_coeff_eq_val_of_lt _ hi]
  refine (WeightCap.mono ((hD.pow i).mul (WeightCap.const _)) (by omega)).sub ?_
  refine WeightCap.sum fun j hj => ?_
  have he : j.1+j.2=i := mem_antidiagonal.mp hj
  have h := ((hD.pow j.1).mul (WeightCap.const (Q.coeff j.1))).mul (hG j.2 (by omega))
  exact h.mono (by rw [add_zero,←add_assoc,←add_mul,he])
theorem defect_eval (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    {A : Polynomial F} (hG : ∀ i < n, φ (G i) = (φ D)^i * A.coeff i)
    (P Q : Polynomial E) (i : ℕ) (hi : i < n) :
    φ ((defect D G n P Q).coeff i) =
      (φ D)^i * (P.map ρ - Q.map ρ*A).coeff i := by
  rw [defect,ofFn_coeff_eq_val_of_lt _ hi,map_sub,map_mul,map_pow,hφ,coeff_sub,
    coeff_map,map_sum,coeff_mul,mul_sub,mul_sum]
  apply congrArg ((φ D)^i*ρ (P.coeff i) - ·)
  refine sum_congr rfl fun j hj => ?_
  have he : j.1+j.2=i := mem_antidiagonal.mp hj
  rw [map_mul,map_mul,map_pow,hφ,hG j.2 (by omega),coeff_map,← he,pow_add]
  ring
namespace Family.Basis
def sourceL (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.P) (translate ι u b.Q)
def sourceR (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.R) (translate ι u b.S)
theorem source_budget (b : f.Basis) (ι : K →+* E) (u : E)
    (hD : WeightCap w c D) (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) :
    Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n) :=
  ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩
theorem source_sample (b : f.Basis) (ι : K →+* E) (u : E) (z : K) {j : σ → E}
    (hD : MvPolynomial.eval j D ≠ 0)
    (hG : ∀ i < n, MvPolynomial.eval j (G i) =
      (MvPolynomial.eval j D)^i * (translate ι u (f.g z)).coeff i) :
    b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j := by
  have H (P Q : Polynomial K) (i : ℕ) (hi : i < n) :
      MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
      (MvPolynomial.eval j D)^i * (translate ι u (P-f.g z*Q)).coeff i := by
    have hh := defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c => MvPolynomial.eval_C c) hG
      (translate ι u P) (translate ι u Q) i hi
    rw [Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
      ←translate_mul,←translate_sub] at hh
    exact hh
  exact ⟨hD,H _ _,H _ _⟩
end Family.Basis
end Dew71
end
end

/- AtlasDewUnwind71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}
def unwind (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E)
    (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  ofFn n fun i => φ (G i)/(φ D)^i.val
theorem unwind_coeff (hD : φ D ≠ 0) (G : ℕ → MvPolynomial σ E)
    (i : ℕ) (hi : i < n) :
    φ (G i) = (φ D)^i * (unwind φ D G n).coeff i := by
  rw [unwind,ofFn_coeff_eq_val_of_lt _ hi,mul_div_cancel₀ _ (pow_ne_zero _ hD)]
theorem unwind_value (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E)
    (G : ℕ → MvPolynomial σ E) (hn : 0 < n) :
    eval 0 (unwind φ D G n) = φ (G 0) := by
  rw [←coeff_zero_eq_eval_zero,unwind,ofFn_coeff_eq_val_of_lt _ hn]
  simp
namespace Family.Basis
theorem source_generic (b : f.Basis) (ι : K →+* E) (u : E)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c) (hn : 0 < n) :
    Generic b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
      ((translate ι u b.P).map ρ - (translate ι u b.Q).map ρ * unwind φ D G n)
      ((translate ι u b.R).map ρ - (translate ι u b.S).map ρ * unwind φ D G n)
      (φ (G 0)) n := by
  refine ⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
    defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
  · rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
    rfl
  rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
  rfl
end Family.Basis
end Dew71
end
end

/- AtlasDewLift71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ τ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}
structure Embedding (E σ τ : Type) [Field E] where
  tile : MvPolynomial τ E →ₐ[E] MvPolynomial σ E
  slot : σ → τ
  unit : ∀ i, tile (MvPolynomial.X (slot i)) = MvPolynomial.X i
namespace Embedding
variable (B : Embedding E σ τ)
def image (x : σ → E) (i : τ) := eval x (B.tile (MvPolynomial.X i))
def pull (P : Ideal (MvPolynomial σ E)) := Ideal.comap B.tile P
theorem value (x : σ → E) (i : σ) : B.image x (B.slot i) = x i := by
  rw [image,B.unit,eval_X]
theorem image_inj : Function.Injective B.image := by
  intro x y h
  funext i
  exact (B.value x i).symm.trans ((congrFun h (B.slot i)).trans (B.value y i))
theorem eval_image (x : σ → E) (R : MvPolynomial τ E) :
    eval (B.image x) R = eval x (B.tile R) := by
  have he : (aeval (B.image x) : MvPolynomial τ E →ₐ[E] E) =
      (aeval x).comp B.tile := by
    ext i
    rw [aeval_X,AlgHom.comp_apply,aeval_eq_eval]
    rfl
  simpa only [aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he R
theorem retract (R : MvPolynomial σ E) :
    B.tile (aeval (fun i => MvPolynomial.X (B.slot i)) R) = R := by
  have h : B.tile.comp (aeval fun i => MvPolynomial.X (B.slot i)) =
      AlgHom.id E (MvPolynomial σ E) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,B.unit,AlgHom.id_apply]
  exact DFunLike.congr_fun h R
theorem surjective : Function.Surjective B.tile := fun R => ⟨_,B.retract R⟩
def lifts (R : MvPolynomial σ E) (r : ℕ) : Prop :=
  ∃ L : MvPolynomial τ E, L.totalDegree ≤ r ∧ B.tile L = R
end Embedding
end Dew71
end
end

/- AtlasDewBox71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] [Fintype σ] {n a b c l : ℕ}
def inside (S T : σ → ℕ) (a b n : ℕ) (x : σ →₀ ℕ) :=
  Finsupp.weight S x ≤ a*n ∧ Finsupp.weight T x ≤ b*n
structure Box (σ : Type) where
  S : σ → ℕ
  T : σ → ℕ
  a : ℕ
  b : ℕ
  positive : ∀ i, 1 ≤ S i
  first : ∀ i, S i ≤ a
  second : ∀ i, T i ≤ b
  split : ∀ {n x}, inside S T a b (n+1) x →
    ∃ u v, x=u+v ∧ inside S T a b n u ∧ inside S T a b 1 v
namespace Box
variable (p : Box σ)
def mem (n : ℕ) := inside p.S p.T p.a p.b n
abbrev Exps (n : ℕ) := {x : σ →₀ ℕ // p.mem n x}
theorem degree {x : σ →₀ ℕ} (hx : p.mem n x) : x.degree ≤ p.a*n := by
  rw [Finsupp.degree_eq_weight_one]
  refine le_trans ?_ hx.1
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (p.positive i)
instance (p : Box σ) (n : ℕ) : Fintype (p.Exps n) := by
  let f : p.Exps n → ↥(Finsupp.degreeLEFinset σ (p.a*n)) :=
    fun x => ⟨x.val,Finsupp.mem_degreeLEFinset.mpr (p.degree x.property)⟩
  exact Fintype.ofInjective f (fun _ _ h => Subtype.ext (congrArg (fun y => (y.1 : σ →₀ ℕ)) h))
def single (i : σ) : p.Exps 1 :=
  ⟨Finsupp.single i 1,by
    rw [mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul,mul_one,mul_one]
    exact ⟨p.first _,p.second _⟩⟩
def chart (E : Type) [Field E] : Embedding E σ (p.Exps 1) where
  tile := aeval (fun a => monomial a.val 1)
  slot := p.single
  unit := by
    intro i
    rw [aeval_X]
    rfl
theorem tile_var (i : p.Exps 1) : (p.chart E).tile (MvPolynomial.X i) = monomial i.val 1 :=
  by simp [chart]
theorem tile_monomial {x : σ →₀ ℕ} (hx : p.mem n x) (c : E) :
    (p.chart E).lifts (monomial x c) n := by
  induction n generalizing x with
  | zero =>
    have he : x=0 := (Finsupp.degree_eq_zero_iff _).mp
      (Nat.eq_zero_of_le_zero (by simpa using p.degree hx))
    subst x
    exact ⟨C c,by simp,by rw [monomial_zero'];exact (p.chart E).tile.commutes _⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := p.split hx
    obtain ⟨Q,hQ,e⟩ := ih hu
    refine ⟨Q*MvPolynomial.X ⟨v,hv⟩,(totalDegree_mul _ _).trans
      (Nat.add_le_add hQ (totalDegree_X _).le),?_⟩
    rw [map_mul,p.tile_var,e,monomial_mul_monomial,mul_one]
theorem lift {R : MvPolynomial σ E} (hS : WeightCap p.S (p.a*n) R)
    (hT : WeightCap p.T (p.b*n) R) :
    (p.chart E).lifts R n := by
  choose Q hQ e using fun x : ↥R.support => p.tile_monomial (n:=n) (x:=x.val)
    ⟨hS x.val x.property,hT x.val x.property⟩ (R.coeff x.val)
  refine ⟨∑ x, Q x,totalDegree_finsetSum_le fun i _ => hQ i,?_⟩
  rw [map_sum]
  simp_rw [e]
  exact (sum_attach R.support (fun x => monomial x (R.coeff x))).trans (as_sum R).symm
theorem power {R : MvPolynomial σ E} (hS : WeightCap p.S (n*a) R)
    (hT : WeightCap p.T (n*b) R) (ha : l*a ≤ p.a) (hb : l*b ≤ p.b) :
    (p.chart E).lifts (R^l) n := by
  exact p.lift ((hS.pow l).mono (by rw [mul_left_comm, mul_comm n];exact Nat.mul_le_mul_right _ ha))
    ((hT.pow l).mono (by rw [mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ hb))
end Box
end Dew71
end
end

/- AtlasDewMotion71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E σ : Type} [Field E] [Fintype σ] {d : Derivation ℤ E E}
  {w : σ → ℕ} {n c : ℕ} {P : MvPolynomial σ E}
structure Motion (E σ : Type) [Field E] where
  D : MvPolynomial σ E
  R : MvPolynomial σ E
  v : σ → MvPolynomial σ E
  value : σ
namespace Motion
variable (m : Motion E σ)
def step (d : Derivation ℤ E E) (i : ℕ) (P : MvPolynomial σ E) :=
  C (i+1:E)⁻¹ * (dr d m.D m.v P - C (i:E)*(m.R*P))
def flow (d : Derivation ℤ E E) : ℕ → MvPolynomial σ E
  | 0 => MvPolynomial.X m.value
  | i+1 => m.step d i (flow d i)
structure Small (m : Motion E σ) (w : σ → ℕ) (c : ℕ) : Prop where
  denom : WeightCap w c m.D
  rate : WeightCap w c m.R
  velocity : ∀ i, WeightCap w (w i+c) (m.v i)
  start : w m.value ≤ c
theorem Small.flow {m : Motion E σ} (h : m.Small w c) (d : Derivation ℤ E E) (i : ℕ) :
    WeightCap w (i*c+c) (m.flow d i) := by
  induction i with
  | zero =>
    rw [Motion.flow,zero_mul,zero_add]
    exact (WeightCap.var _).mono h.start
  | succ i ih =>
    rw [Motion.flow,step,Nat.succ_mul]
    apply WeightCap.scal
    refine (dr_cap d _ _ h.denom h.velocity ih).sub ?_
    rw [mul_comm m.R]
    exact (ih.mul h.rate).scal _
structure Regular (m : Motion E σ) (d : Derivation ℤ E E) (x : σ → E) : Prop where
  unit : eval x m.D ≠ 0
  rate : eval x m.R = d (eval x m.D)
  velocity : ∀ i, eval x (m.v i) = eval x m.D*d (x i)
theorem Regular.run {m : Motion E σ} {x : σ → E} (h : m.Regular d x)
    (q : ℕ → E) (h0 : x m.value = q 0)
    (hq : ∀ i, d (q i) = (i+1:E)*q (i+1))
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (i : ℕ) (hi : i < n) :
    eval x (m.flow d i) = (eval x m.D)^i * q i := by
  induction i with
  | zero => rw [flow,eval_X,h0,pow_zero,one_mul]
  | succ i ih =>
    rw [flow,step,eval_mul,eval_C,eval_sub,dr_eval _ _ _ _ h.velocity,eval_mul,eval_C,
      eval_mul,h.rate,ih (by omega),←mul_assoc (i:E)]
    exact advance d _ _ _ i (hc i hi) (hq i)
variable {f : Family} {ι : K →+* E} {u : E} {j : K → σ → E}
  {T : Finset K} {B : Box σ} {a l : ℕ}
theorem sample_stream (h : ∀ z ∈ T, m.Regular d (j z))
    (h₀ : ∀ z ∈ T, j z m.value = (translate ι u (f.g z)).coeff 0)
    (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (z : K) (hz : z ∈ T) (i : ℕ) (hi : i < n) :
    eval (j z) (m.flow d i) =
      (eval (j z) m.D)^i * (translate ι u (f.g z)).coeff i :=
  (h z hz).run (fun i => (translate ι u (f.g z)).coeff i)
    (h₀ z hz) (translated_derivative hd hu (f.g z)) hc i hi
end Motion
end Dew71
end
end

/- AtlasDewImplicit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] [Fintype σ] {w : σ → ℕ} {n t c : ℕ}
  {Q : MvPolynomial σ E} {x : σ → E} {i : σ}
namespace Implicit
variable (d : Derivation ℤ E E) (nextJet : σ → MvPolynomial σ E)
  (Q : MvPolynomial σ E) (i : σ)
def W (j : σ) :=
  pderiv i Q * nextJet j - if j = i then dr d 1 nextJet Q else 0
def delta := dr d (pderiv i Q) (W d nextJet Q i)
def motion (head : σ) : Motion E σ where
  D := pderiv i Q * pderiv i Q
  R := delta d nextJet Q i (pderiv i Q) + delta d nextJet Q i (pderiv i Q)
  v := fun j => pderiv i Q * W d nextJet Q i j
  value := head
theorem delta_formula (P : MvPolynomial σ E) :
    delta d nextJet Q i P = pderiv i Q * dr d 1 nextJet P - dr d 1 nextJet Q * pderiv i P := by
  rw [delta,dr_apply,dr_apply d 1 nextJet P,one_mul,mul_add,mul_sum]
  simp only [W,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,mul_assoc]
  ring
theorem delta_Q : delta d nextJet Q i Q = 0 := by
  rw [delta_formula,mul_comm,sub_self]
theorem weight_W (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) (j : σ) :
    WeightCap w (w j+(n-w i+t)) (W d nextJet Q i j) := by
  apply WeightCap.sub ((hQ.pd i |>.mul (hY j)).mono (by omega))
  split
  · subst j
    exact (dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) hY hQ).mono (by omega)
  exact WeightCap.zero
theorem weight_delta (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) {P : MvPolynomial σ E} (hP : WeightCap w c P) :
    WeightCap w (c+(n-w i+t)) (delta d nextJet Q i P) :=
  dr_cap d _ _ ((hQ.pd i).mono (by omega)) (weight_W d nextJet Q i hY hQ) hP
theorem small (head : σ) (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) (hh : w head ≤ c) (hc : 2*(n-w i)+t ≤ c) :
    (motion d nextJet Q i head).Small w c := by
  have h := hQ.pd i
  have hk := (weight_delta d nextJet Q i hY hQ h).mono (show _ ≤ c by omega)
  exact ⟨(h.mul h).mono (by omega),hk.add hk,fun j =>
    (h.mul (weight_W d nextJet Q i hY hQ j)).mono (by omega),hh⟩
theorem correction (x : σ → E) (hY : ∀ j, j ≠ i → eval x (nextJet j) = d (x j))
    (hQ : eval x Q = 0) :
    eval x (dr d 1 nextJet Q) = (eval x (nextJet i)-d (x i))*eval x (pderiv i Q) := by
  let V : σ → MvPolynomial σ E :=
    fun j => nextJet j - if j=i then C (eval x (nextJet i)-d (x i)) else 0
  have hh (j : σ) : eval x (V j) = eval x (1: MvPolynomial σ E)*d (x j) := by
    by_cases e : j=i
    · simp [V,e]
    simp [V,e,hY j e]
  have h := dr_eval d _ _ x hh Q
  rw [hQ,map_zero,mul_zero,dr_apply] at h
  simp only [V,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at h
  rw [dr_apply]
  rw [←add_sub_assoc,map_sub,eval_mul,eval_C] at h
  exact sub_eq_zero.mp h
theorem regular (head : σ) (x : σ → E)
    (hY : ∀ j, j ≠ i → eval x (nextJet j) = d (x j))
    (hQ : eval x Q = 0) (hu : eval x (pderiv i Q) ≠ 0) :
    (motion d nextJet Q i head).Regular d x := by
  have hW (j : σ) : eval x (W d nextJet Q i j) = eval x (pderiv i Q)*d (x j) := by
    by_cases e : j=i
    · subst j
      rw [W,if_pos rfl,eval_sub,eval_mul,correction d nextJet Q i x hY hQ]
      ring
    rw [W,if_neg e,sub_zero,eval_mul,hY j e]
  refine ⟨?_,?_,?_⟩
  · simpa only [motion,eval_mul] using mul_ne_zero hu hu
  · simp only [motion,delta,eval_add,dr_eval d _ _ x hW,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro j
  simp only [motion,eval_mul,hW,mul_assoc]
end Implicit
end Dew71
end
end

/- AtlasDewTrim71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n t c : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i j : Coord}
def active (Q : MvPolynomial Coord E) (i : Coord) : Prop :=
  ∀ j ∈ Q.vars, j ≤ i
def mask (i j : Coord) := if j ≤ i then 0 else 1
def freeze (i : Coord) (x : Coord → E) (j : Coord) := if j ≤ i then x j else 0
def after (i j : Coord) : MvPolynomial Coord E :=
  if h : j < i then MvPolynomial.X ⟨j.val+1,by omega⟩ else 0
theorem kept_iff : WeightCap (mask i) 0 Q ↔ active Q i := by
  constructor
  · intro h j hj
    obtain ⟨a,ha,hj⟩ := coord_term hj
    obtain ⟨u,rfl⟩ := lower_term hj
    have hh := h _ ha
    rw [map_add,Finsupp.weight_single,one_smul,mask] at hh
    split at hh <;> omega
  intro h a ha
  rw [Finsupp.weight_eq_sum]
  have he (j : Coord) : a j • mask i j = 0 := by
    by_cases hj : a j = 0
    · simp [hj]
    have h' := h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
    simp [mask,h']
  exact (sum_eq_zero fun j _ => he j).le
theorem kept_value (h : WeightCap (mask i) 0 Q) (x : Coord → E) :
    eval (freeze i x) Q = eval x Q := by
  apply hom_congr_vars _ _ rfl
  · ext a;simp
  intro j hj _
  rw [eval_X,eval_X,freeze,ite_eq_left (kept_iff.mp h j hj)]
theorem active_pd (h : active Q i) : active (pderiv j Q) i :=
  kept_iff.mp ((kept_iff.mpr h).pd j |>.mono (by omega))
theorem mask_after (i j : Coord) : WeightCap (mask i) (mask i j+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (WeightCap.var _).mono (by
      simp only [mask,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from h),Nat.zero_le])
  exact WeightCap.zero
theorem small_mask (h : active Q i) :
    (Implicit.motion d (after i) Q i 0).Small (mask i) 0 :=
  Implicit.small _ _ _ _ _ (mask_after i) (kept_iff.mpr h) (by simp [mask]) (by simp)
theorem flow_value (h : active Q i) (d : Derivation ℤ E E) (x : Coord → E) (n : ℕ) :
    eval (freeze i x) ((Implicit.motion d (after i) Q i 0).flow d n) =
    eval x ((Implicit.motion d (after i) Q i 0).flow d n) :=
  kept_value (by simpa using (small_mask (d:=d) h).flow d n) x
def Aligned (d : Derivation ℤ E E) (x : Coord → E) (i : Coord) : Prop :=
  ∀ j : Coord, ∀ h : j < i, d (x j) = x ⟨j.val+1,by omega⟩
theorem Aligned.sub (h : Aligned d x i) (hj : j ≤ i) : Aligned d x j :=
  fun _ h' => h _ (h'.trans_le hj)
theorem Aligned.trimmed (h : Aligned d x i) (j : Coord) (hj : j ≠ i) :
    eval (freeze i x) (after i j) = d (freeze i x j) := by
  unfold after
  split
  · rename_i hj'
    rw [eval_X,freeze,freeze,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from hj'),
      ite_eq_left hj'.le,h _ hj']
  rw [map_zero,freeze,ite_eq_right (by omega),map_zero]
theorem Aligned.regular (ha : Aligned d x i) (h : active Q i)
    (hQ : eval x Q = 0) (hA : eval x (pderiv i Q) ≠ 0) :
    (Implicit.motion d (after i) Q i 0).Regular d (freeze i x) :=
  Implicit.regular d _ _ _ _ _ ha.trimmed
    ((kept_value (kept_iff.mpr h) _).trans hQ)
    (by rwa [kept_value (kept_iff.mpr (active_pd h))])
end Dew71
end
end

/- AtlasDewLocal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ J : Type} [Field E] [Finite σ] {x : σ → E} {n t L : ℕ}
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
theorem local_near (h : g ∈ P ⊔ thick x t) (n : ℕ) :
    localSize P x (n+t) ≤ localSize (P ⊔ Ideal.span {g}) x (n+t) + localSize P x n := by
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  have hv' : v ∈ P ⊔ Ideal.span {g} := by
    have hh := (P ⊔ Ideal.span {g}).sub_mem (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hu)
    rwa [←he,add_sub_cancel_left,he] at hh
  have heq : P ⊔ Ideal.span {v} = P ⊔ Ideal.span {g} := by
    apply le_antisymm
    · exact sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
    refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    rw [←he]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self v))
  rw [←heq]
  exact local_step P P v x n t Ideal.le_colon hv
theorem local_small (h : g ∈ P ⊔ thick x t) (hn : n < t) :
    localSize P x n = localSize (P ⊔ Ideal.span {g}) x n := by
  have hh : g ∈ P ⊔ thick x (n+1) := (sup_le_sup_left (thick_anti x hn) _) h
  have he : P ⊔ Ideal.span {g} ⊔ thick x (n+1) = P ⊔ thick x (n+1) := by
    rw [sup_right_comm]
    exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))
  rw [localSize,localSize,he]
theorem local_product (h : g ∈ P ⊔ thick x t) (n : ℕ) :
    localSize P x n * t ≤ (n+t)*localSize (P ⊔ Ideal.span {g}) x n := by
  by_cases ht : t = 0
  · rw [ht,mul_zero]
    exact Nat.zero_le _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < t
    · rw [local_small h hn,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have hu := ih (n-t) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu
    have hw := hu.trans (Nat.mul_le_mul_left n
      (local_mono (P ⊔ Ideal.span {g}) x (Nat.sub_le _ _)))
    have hh := local_near h (n-t)
    rw [Nat.sub_add_cancel (by omega)] at hh
    apply (Nat.mul_le_mul_right t hh).trans
    rw [add_mul,add_mul,mul_comm _ t,add_comm]
    exact Nat.add_le_add_right hw _
theorem site_sum {T : Finset J} {u : J → σ → E} {ord : J → ℕ}
    (hu : Set.InjOn u (T : Set J)) (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z))
    (hl : ∀ z ∈ T, ord z ≤ L) (n : ℕ) :
    (∑ z ∈ T, localSize P (u z) n * ord z) ≤
      (n+L) * volume (P ⊔ Ideal.span {g}) (T.image u) n := by
  rw [volume,sum_image hu,mul_sum]
  refine sum_le_sum fun z hz => ?_
  exact (local_product (hv z hz) n).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl z hz) n))
theorem site_degree {T : Finset J} {u : J → σ → E} {ord : J → ℕ}
    (hu : Set.InjOn u (T : Set J)) (hp : P.IsPrime) (hd : dim P = 1)
    (hg : g ∉ P) (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z))
    (hl : ∀ z ∈ T, ord z ≤ L) (n : ℕ) :
    (∑ z ∈ T, (localSize P (u z) n : ℚ)*ord z) ≤
      ((n:ℚ)+L)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff := by
  have h₁ : (∑ z ∈ T, (localSize P (u z) n : ℚ)*ord z) ≤
      ((n:ℚ)+L)*volume (P ⊔ Ideal.span {g}) (T.image u) n := by
    exact_mod_cast site_sum hu hv hl n
  obtain ⟨h₂,h₃⟩ := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg
    le_rfl
  rw [show (affineHilbertPolynomial P).natDegree = 1 from hd] at h₂ h₃
  have h₄ := volume_dim_zero _ (show dim (P ⊔ Ideal.span {g}) = 0 by exact Nat.eq_zero_of_le_zero h₂)
    (T.image u) n
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left (h₄.trans ?_) (by positivity))
  simpa [Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = 1 from hd] using h₃
end Dew71
end
end

/- AtlasDewSum71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Filter Koala73.Geometry
open scoped Classical
variable {d t : ℕ} {V F : ℕ → ℕ} {q c : ℚ}
theorem top_difference (m : ℕ) (t c : ℚ) :
    (backwardDifference t (monomial (m+1) c)).coeff m = t*(m+1:ℕ)*c := by
  by_cases h : c = 0
  · simp [h,backwardDifference]
  have H := coeff_backwardDifference_natDegree_sub_one t (monomial (m+1) c)
  simpa only [natDegree_monomial_eq _ h,Nat.succ_sub_one,leadingCoeff_monomial] using H
theorem summation (t : ℚ) (ht : t ≠ 0) (d : ℕ)
    (P : ℚ[X]) (hp : P.natDegree ≤ d) :
    ∃ Q : ℚ[X], Q.natDegree ≤ d+1 ∧ backwardDifference t Q = P ∧
      Q.coeff (d+1) = P.coeff d / (t*(d+1:ℕ)) := by
  induction d using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    let c := P.coeff d / (t*(d+1:ℕ))
    let M := monomial (d+1) c
    let R := P-backwardDifference t M
    have hm : M.natDegree ≤ d+1 := by unfold M; rw [natDegree_monomial];split <;> omega
    have hr : R.natDegree ≤ d :=
      (natDegree_sub_le ..).trans (max_le hp ((natDegree_backwardDifference_le ..).trans (by omega)))
    have hc : R.coeff d = 0 := by
      unfold R M c
      rw [coeff_sub,top_difference,mul_div_cancel₀ _ (mul_ne_zero ht (by positivity)),sub_self]
    by_cases hz : R = 0
    · refine ⟨M,hm,(sub_eq_zero.mp hz).symm,by simp [M,c]⟩
    have hh : R.natDegree < d := lt_of_le_of_ne hr fun e =>
      leadingCoeff_ne_zero.mpr hz (by rw [leadingCoeff,e,hc])
    obtain ⟨L,hL,he,_⟩ := ih (d-1) (by omega) R (by omega)
    refine ⟨M+L,natDegree_add_le_of_degree_le hm (by omega),?_,?_⟩
    · rw [backwardDifference,map_add,add_sub_add_comm,←backwardDifference,←backwardDifference,he]
      exact add_sub_cancel _ _
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < d+1),add_zero]
    simp [M,c]
theorem accumulate (hv : ∀ n, V (n+t) ≤ F (n+t) + V n)
    (hf : Cap F (d-1) c) (ht : 0 < t) (hd : 0 < d)
    (he : c ≤ t * (d:ℚ) * q) : Cap V d q := by
  obtain ⟨Q,hq,hc,hf⟩ := hf
  obtain ⟨P,hp,hP,hP'⟩ := summation t (by positivity) (d-1) Q hq
  rw [Nat.sub_add_cancel hd] at hp hP'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let diff := fun n : ℕ => (V n : ℚ) - P.eval (n:ℚ)
  obtain ⟨M,hM⟩ := ((Set.finite_Iic (N+t)).image diff).bddAbove
  have hbd (n : ℕ) : diff n ≤ M := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt n (N+t) with hn|hn
      · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
      have hvt : (V n:ℚ) ≤ F n + (V (n-t):ℚ) := by
        have a := hv (n-t)
        rw [Nat.sub_add_cancel (by omega : t ≤ n)] at a
        exact_mod_cast a
      have h₁ := hN n (by omega)
      have hh := ih (n-t) (by omega)
      rw [←hP,eval_backwardDifference,←Nat.cast_sub (by omega : t ≤ n)] at h₁
      unfold diff at hh ⊢
      linarith only [hvt,h₁,hh]
  refine ⟨P+C M,natDegree_add_le_of_degree_le hp (by simp),?_,?_⟩
  · rw [coeff_add,coeff_C_of_ne_zero hd.ne',add_zero,hP',div_le_iff₀ (by positivity),mul_comm q]
    exact hc.trans he
  filter_upwards with n
  rw [eval_add,eval_C,add_comm]
  exact sub_le_iff_le_add.mp (hbd n)
end Dew71
end
end

/- AtlasDewWeighted71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ J : Type} [Field E] [Finite σ]
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {F G : ℕ → ℕ}
theorem cap_mono (h : Cap F d c) (hg : ∀ n, G n ≤ F n) (hb : c ≤ b) : Cap G d b := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Q,hq,hc.trans hb,?_⟩
  filter_upwards [he] with n hn
  exact (show (G n:ℚ) ≤ F n by exact_mod_cast hg n).trans hn
theorem cap_scale (h : Cap F d c) (l : ℕ) :
    Cap (fun n => l*F n) d (l*c) := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.C (l:ℚ) * Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [Polynomial.coeff_C_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  filter_upwards [he] with n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hn (by positivity)
theorem cap_cancel (h : Cap (fun n => l*F n) d c) (hl : 0 < l) (hb : c ≤ l*b) :
    Cap F d b := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.C (l:ℚ)⁻¹ * Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [Polynomial.coeff_C_mul,inv_mul_le_iff₀ (by positivity)]
    exact hc.trans hb
  filter_upwards [he] with n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,le_inv_mul_iff₀ (by positivity)]
  rwa [Nat.cast_mul] at hn
def load (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (w : J → ℕ) (n : ℕ) := ∑ z ∈ T, w z * localSize P (u z) n
def band (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (w v : J → ℕ) (n : ℕ) :=
  ∑ z ∈ T, w z * ∑ i ∈ range (v z), localSize P (u z) (n+i)
omit [Finite σ] in
theorem load_one (h : Set.InjOn u (T : Set J)) :
    load P T u (fun _ => 1) = volume P (T.image u) := by
  funext n
  rw [load,volume,sum_image h]
  simp
omit [Finite σ] in
theorem load_scale (l : ℕ) :
    load P T u (fun z => l*w z) = fun n => l*load P T u w n := by
  funext n
  rw [load,load,mul_sum]
  simp only [mul_assoc]
omit [Finite σ] in
theorem load_mono (hw : ∀ z ∈ T, w z ≤ v z) (n : ℕ) : load P T u w n ≤ load P T u v n :=
  sum_le_sum fun z hz => Nat.mul_le_mul_right _ (hw z hz)
theorem load_subadd (g : MvPolynomial σ E) (n : ℕ) :
    load P T u w n ≤ load (P ⊔ Ideal.span {g}) T u w n + load (P.colon {g}) T u w n := by
  rw [load,load,load,←sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [←mul_add]
  exact Nat.mul_le_mul_left _ (by
    simpa [volume] using volume_subadd P g {u z} n)
theorem band_ge (n : ℕ) : load P T u (fun z => w z * v z) n ≤ band P T u w v n := by
  apply sum_le_sum
  intro z _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have he := sum_le_sum (s := range (v z)) (f := fun _ => localSize P (u z) n)
    (g := fun i => localSize P (u z) (n+i)) (fun i _ => local_mono P (u z) (by omega))
  simpa only [sum_const,card_range,smul_eq_mul] using he
theorem band_step (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) (hl : ∀ z ∈ T, v z ≤ l)
    (n : ℕ) : band P T u w v (n+1) ≤
      load (P ⊔ Ideal.span {g}) T u w (n+1+l) + band P T u w v n := by
  rw [band,load,band,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  have he := sum_range_succ' (fun i => localSize P (u z) (n+i)) (v z)
  rw [sum_range_succ] at he
  have heq : (fun i => localSize P (u z) (n+(i+1))) = (fun i => localSize P (u z) (n+1+i)) := by
    funext i
    rw [show n + (i+1) = n+1+i by omega]
  rw [heq] at he
  simp only [Nat.add_zero] at he
  have hi := local_near (hv z hz) n
  have ht := local_mono (P ⊔ Ideal.span {g}) (u z)
    (show n+v z ≤ n+1+l by have := hl z hz; omega)
  refine Nat.add_le_add_iff_right.mp (show _ + localSize P (u z) n ≤ _ from ?_)
  rw [← he]
  omega
theorem load_cut (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z))
    (hd : 0 < d) (h : Cap (load (P ⊔ Ideal.span {g}) T u w) (d-1) c)
    (hb : c ≤ d * b) : Cap (load P T u (fun z => w z * v z)) d b := by
  let l := T.sup v
  have hh : ∀ z ∈ T, v z ≤ l := fun z hz => le_sup hz
  have ha : Cap (band P T u w v) d b :=
    accumulate (t := 1) (F := fun n => load (P ⊔ Ideal.span {g}) T u w (n+l))
      (band_step hv hh) (h.shift l) (by decide) hd (by simpa using hb)
  exact cap_mono ha band_ge le_rfl
end Dew71
end
end

/- AtlasDewImage71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71.Embedding
open MvPolynomial Finset Koala73.Geometry Module
open scoped Classical
variable {E σ τ : Type} [Field E] (B : Embedding E σ τ)
def factor (P : Ideal (MvPolynomial σ E)) :
    MvPolynomial τ E ⧸ B.pull P →ₐ[E] MvPolynomial σ E ⧸ P :=
  Ideal.quotientMapₐ P B.tile le_rfl
theorem factor_mk (P : Ideal (MvPolynomial σ E)) (p : MvPolynomial τ E) :
    B.factor P (Ideal.Quotient.mk (B.pull P) p) = Ideal.Quotient.mk P (B.tile p) := rfl
theorem factor_bij (P : Ideal (MvPolynomial σ E)) : Function.Bijective (B.factor P) := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [B.factor_mk,B.factor_mk,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,pull,Ideal.mem_comap,map_sub]
    exact h
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := B.surjective x
  exact ⟨_,B.factor_mk P y⟩
theorem dimension [Finite σ] [Finite τ] (P : Ideal (MvPolynomial σ E)) :
    dim (B.pull P) = dim P :=
  (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective (B.factor P)
    (RingHom.Finite.of_surjective _ (B.factor_bij P).2) (B.factor_bij P).1).symm
theorem thick_map (x : σ → E) (n : ℕ) :
    thick (B.image x) n ≤ B.pull (thick x n) := by
  have h : (thick (B.image x) 1).map B.tile ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change B.tile p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←B.eval_image,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [pull,←Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono h _
theorem pull_local (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    B.pull P ⊔ thick (B.image x) n = B.pull (P ⊔ thick x n) := by
  refine le_antisymm (sup_le (Ideal.comap_mono le_sup_left)
    ((B.thick_map x n).trans (Ideal.comap_mono le_sup_right))) ?_
  intro p hp
  change B.tile p ∈ P ⊔ thick x n at hp
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hp
  let q : MvPolynomial τ E := aeval (fun i => MvPolynomial.X (B.slot i)) b
  have hq : q ∈ thick (B.image x) n :=
    mapped_thick (fun i => by rw [eval_X,B.value]) hb
  have hq' : p-q ∈ B.pull P := by
    change B.tile (p-q) ∈ P
    rw [map_sub,←he,show B.tile q = b from B.retract b,add_sub_cancel_right]
    exact ha
  exact Submodule.mem_sup.mpr ⟨_,hq',_,hq,sub_add_cancel _ _⟩
theorem local_eq (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize (B.pull P) (B.image x) n = localSize P x n := by
  rw [localSize,localSize,B.pull_local]
  exact (LinearEquiv.ofBijective (B.factor (P ⊔ thick x (n+1))).toLinearMap
    (B.factor_bij _)).finrank_eq
theorem volume_eq (P : Ideal (MvPolynomial σ E)) (T : Finset (σ → E)) :
    volume (B.pull P) (T.image B.image) = volume P T := by
  funext n
  rw [volume,volume,sum_image B.image_inj.injOn]
  exact sum_congr rfl fun _ _ => B.local_eq _ _ _
end Dew71.Embedding
end
end

/- AtlasDewHilbert71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
theorem around_degree (u : σ → E) (f : MvPolynomial σ E) :
    (around u f).totalDegree ≤ f.totalDegree := by
  letI := Fintype.ofFinite σ
  exact mapped_price (F := fun i => MvPolynomial.C (u i) + MvPolynomial.X i)
    (fun i => (totalDegree_add ..).trans (by simp)) (WeightCap.of_total le_rfl)
theorem local_hilbert (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize P x n ≤ affineHilbertFunction P n := by
  let hP : P ≤ P ⊔ thick x (n+1) := le_sup_left
  let F := (Ideal.Quotient.factorₐ E hP).toLinearMap.domRestrict (quotientDegreeLE P n)
  suffices Function.Surjective F from LinearMap.finrank_le_finrank_of_surjective this
  intro a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g,hg,he⟩ := low_part (around x f) n
  refine ⟨⟨Ideal.Quotient.mk P (around (-x) g),
    mk_mem_quotientDegreeLE ((around_degree _ _).trans hg)⟩,?_⟩
  symm
  change Ideal.Quotient.mk _ f = Ideal.Quotient.mk _ (around (-x) g)
  rw [Ideal.Quotient.eq]
  apply Ideal.mem_sup_right
  change around x (f - around (-x) g) ∈ idealOfVars σ E ^ (n+1)
  rwa [map_sub,around_around]
theorem load_hilbert (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    Cap (load P T u w) (dim P)
      ((∑ z ∈ T, w z:ℕ)*(affineHilbertPolynomial P).leadingCoeff) := by
  have h : Cap (affineHilbertFunction P) (dim P)
      (affineHilbertPolynomial P).leadingCoeff :=
    ⟨_,le_rfl,le_rfl,(eventually_eval_affineHilbertPolynomial P).mono fun _ h => h.ge⟩
  refine cap_mono (cap_scale h (∑ z ∈ T, w z)) (fun n => ?_) le_rfl
  rw [load,sum_mul]
  exact sum_le_sum fun z _ => Nat.mul_le_mul_left _ (local_hilbert P (u z) n)
theorem load_lower_dim (hd : dim P < d) :
    Cap (load P T u w) d 0 := cap_raise (load_hilbert ..) hd le_rfl
def coeff (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E)) (d : ℕ) : ℚ :=
  (affineHilbertPolynomial (B.pull P)).coeff d
theorem coeff_nonneg (hd : dim P ≤ d) : 0 ≤ coeff B P d :=
  hp_nonneg _ _ ((B.dimension P).trans_le hd)
theorem coeff_pos (hp : P ≠ ⊤) (hd : dim P = d) : 0 < coeff B P d := by
  have h : B.pull P ≠ ⊤ := by
    intro h
    have ht : (1 : MvPolynomial τ E) ∈ B.pull P := (Ideal.eq_top_iff_one _).mp h
    change B.tile 1 ∈ P at ht
    rw [map_one] at ht
    exact hp ((Ideal.eq_top_iff_one _).mpr ht)
  rw [coeff,← hd,←B.dimension P]
  exact leadingCoeff_affineHilbertPolynomial_pos h
theorem coeff_lower (hd : dim P < d) : coeff B P d = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((B.dimension P).trans_lt hd)
theorem Embedding.pull_span (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E))
    (g : MvPolynomial τ E) :
    B.pull (P ⊔ Ideal.span {B.tile g}) = B.pull P ⊔ Ideal.span {g} := by
  refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  · intro p hp
    change B.tile p ∈ P ⊔ Ideal.span {B.tile g} at hp
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
    obtain ⟨a,rfl⟩ := B.surjective q
    have h : p-g*a ∈ B.pull P := by
      change B.tile (p-g*a) ∈ P
      rwa [map_sub,map_mul,←he,add_sub_cancel_right]
    exact Submodule.mem_sup.mpr
      ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
theorem Embedding.pull_colon (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E))
    (g : MvPolynomial τ E) :
    B.pull (P.colon {B.tile g}) = (B.pull P).colon {g} := by
  ext p
  rw [Submodule.mem_colon_singleton,smul_eq_mul,pull,pull,Ideal.mem_comap,Ideal.mem_comap,
    Submodule.mem_colon_singleton,smul_eq_mul,map_mul]
theorem coeff_step (hd : dim P ≤ d) (g : MvPolynomial σ E) :
    coeff B (P ⊔ Ideal.span {g}) d + coeff B (P.colon {g}) d ≤ coeff B P d := by
  obtain ⟨a,rfl⟩ := B.surjective g
  rw [coeff,coeff,B.pull_span,B.pull_colon]
  exact hp_step _ _ _ ((B.dimension P).trans_le hd)
end Dew71
end
end

/- AtlasDewPrime71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
def RateCap (B : Embedding E σ τ) (I : Ideal (MvPolynomial σ E))
    (T : Finset J) (u : J → σ → E) (w : J → ℕ) (d : ℕ) (b : ℚ) :=
  ∀ P : Ideal (MvPolynomial σ E), I ≤ P → P.IsPrime → dim P = d →
    Cap (load P T u w) d (b*coeff B P d)
theorem RateCap.restrict (h : RateCap B I T u w d b) (hi : I ≤ P) :
    RateCap B P T u w d b :=
  fun Q hq => h Q (hi.trans hq)
omit [Finite σ] in
theorem split_not_prime (hp : ¬ P.IsPrime) (ht : P ≠ ⊤) :
    ∃ g, P < P ⊔ Ideal.span {g} ∧ P < P.colon {g} := by
  have he : ∃ f g, f*g ∈ P ∧ f ∉ P ∧ g ∉ P := by
    by_contra! h
    exact hp ⟨ht,fun {f g} hm => or_iff_not_imp_left.mpr (h f g hm)⟩
  obtain ⟨f,g,hfg,hf,hg⟩ := he
  refine ⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
  · exact fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  exact fun h => hf (h (Submodule.mem_colon_singleton.mpr hfg))
theorem RateCap.all (h : RateCap B I T u w d b) (hb : 0 ≤ b) (hd : 0 < d) (hI : dim I ≤ d) :
    Cap (load I T u w) d (b*coeff B I d) := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal (MvPolynomial σ E))) with
  | h I ih =>
    rcases hI.eq_or_lt with hI|hI
    · by_cases hp : I.IsPrime
      · exact h _ le_rfl hp hI
      have ht : I ≠ ⊤ := by
        rintro rfl
        simp [dim] at hI
        omega
      obtain ⟨g,ha,hc⟩ := split_not_prime hp ht
      have h₁ := ih _ ha (h.restrict ha.le) ((natDegree_affineHilbertPolynomial_le_of_le ha.le).trans_eq hI)
      have h₂ := ih _ hc (h.restrict hc.le) ((natDegree_affineHilbertPolynomial_le_of_le hc.le).trans_eq hI)
      refine Cap.plus (load_subadd g) h₁ h₂ ?_
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (coeff_step hI.le g) hb
    rw [coeff_lower hI,mul_zero]
    exact load_lower_dim hI
theorem RateCap.bound (h : RateCap B I T u w d b) (hb : 0 ≤ b) (hd : 0 < d)
    (hP : I ≤ P) (hp : dim P ≤ d) (hc : b*coeff B P d ≤ c) :
    Cap (load P T u w) d c :=
  cap_mono ((h.restrict hP).all hb hd hp) (fun _ => le_rfl) hc
theorem cut_drop (hp : P.IsPrime) (hg : g ∉ P) :
    dim (P ⊔ Ideal.span {g}) ≤ dim P - 1 :=
  (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg le_rfl).1
theorem coeff_principal (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : B.lifts g l) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ l*(d:ℚ)*coeff B P d := by
  obtain ⟨a,ha,rfl⟩ := h
  have hp' : (B.pull P).IsPrime := Ideal.comap_isPrime _ _
  have hg' : a ∉ B.pull P := hg
  have hd' : dim (B.pull P) = d := (B.dimension P).trans hd
  have hc := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hp' hg' le_rfl).2
  change (affineHilbertPolynomial (B.pull P)).natDegree = d at hd'
  rw [hd',Polynomial.leadingCoeff,hd'] at hc
  rw [coeff,B.pull_span]
  refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (coeff_nonneg hd.le))
  exact_mod_cast ha
end Dew71
end
end
end UnitFrost086

section UnitFrost087
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
omit [Finite σ] in
theorem colon_span_power (hp : P.IsPrime) (hg : g ∉ P) (n : ℕ) :
    (P ⊔ Ideal.span {g^(n+1)}).colon {g} = P ⊔ Ideal.span {g^n} := by
  ext f
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
    have h : (f-g^n*a)*g ∈ P := by
      rw [sub_mul,←he,pow_succ,mul_right_comm (g^n) g a,add_sub_cancel_right]
      exact hu
    exact Submodule.mem_sup.mpr ⟨_,(hp.mem_or_mem h).resolve_right hg,
      _,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [add_mul]
  exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hu)
    (Ideal.mem_span_singleton.mpr ⟨a,by rw [pow_succ,mul_right_comm]⟩)
omit [Finite σ] in
theorem span_sup_power (P : Ideal (MvPolynomial σ E)) (g : MvPolynomial σ E) (n : ℕ) :
    P ⊔ Ideal.span {g^(n+1)} ⊔ Ideal.span {g} = P ⊔ Ideal.span {g} := by
  rw [sup_assoc,sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_span_singleton.mpr (dvd_pow_self g (by omega)))))]
theorem coeff_power (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P) (n : ℕ) :
    n*coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ coeff B (P ⊔ Ideal.span {g^n}) (d-1) := by
  have he (m : ℕ) : dim (P ⊔ Ideal.span {g^m}) ≤ d-1 :=
    (cut_drop hp (fun h => hg (hp.mem_of_pow_mem _ h))).trans_eq (by rw [hd])
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact coeff_nonneg (he _)
  | succ n ih =>
    have h := coeff_step (B:=B) (he (n+1)) g
    rw [colon_span_power hp hg,span_sup_power] at h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add_right ih _).trans h
def Allowed (B : Embedding E σ τ) (g : MvPolynomial σ E) (c : ℚ) :=
  ∃ n l : ℕ, 0 < n ∧ B.lifts (g^n) l ∧ (l:ℚ) ≤ n*c
theorem coeff_allowed (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : Allowed B g c) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ c*d*coeff B P d := by
  obtain ⟨n,l,hn,hl,h⟩ := h
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℚ) by positivity)
  have hk := coeff_principal hp hd (g:=g^n) (fun h => hg (hp.mem_of_pow_mem _ h)) hl
  rw [←mul_assoc,←mul_assoc]
  exact (coeff_power hp hd hg n).trans (hk.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (coeff_nonneg hd.le)))
theorem RateCap.cut (h : RateCap B I T u w (d-1) b) (hb : 0 ≤ b) (hd : 1 < d)
    (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) (hl : Allowed B g c)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) :
    Cap (load P T u (fun z => w z * v z)) d (b*c*coeff B P d) := by
  refine load_cut hv (by omega) (h.bound hb (by omega)
    (hP.trans le_sup_left) ((cut_drop hp hg).trans_eq (by rw [he])) le_rfl) ?_
  exact (mul_le_mul_of_nonneg_left (coeff_allowed hp he hg hl) hb).trans_eq (by ring)
end Dew71
end
end

/- AtlasDewIncident71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
def incident (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E) :=
  T.filter fun z => u z ∈ zeroLocus E P
omit [Finite σ] in
theorem mem_incident {z : J} :
    z ∈ incident P T u ↔ z ∈ T ∧ u z ∈ zeroLocus E P := mem_filter
omit [Finite σ] in
theorem incident_sub : incident P T u ⊆ T := filter_subset _ _
omit [Finite σ] in
theorem incident_eval {z : J} (h : z ∈ incident P T u) (hg : g ∈ P) :
    eval (u z) g = 0 := by
  rw [←aeval_eq_eval]
  exact (mem_incident.mp h).2 g hg
omit [Finite σ] in
theorem load_incident (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    load P (incident P T u) u w = load P T u w := by
  funext n
  apply sum_subset incident_sub
  intro z hz h
  rw [localSize_off _ _ n (fun h' => h (mem_incident.mpr ⟨hz,h'⟩)),mul_zero]
omit [Finite σ] in
theorem load_sub (S : Finset J) (h : S ⊆ T) :
    ∀ n, load P S u w n ≤ load P T u w n := fun _ => sum_le_sum_of_subset h
theorem RateCap.sub (h : RateCap B I T u w d b) {S : Finset J} (hs : S ⊆ T) :
    RateCap B I S u w d b := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (load_sub S hs) le_rfl
theorem RateCap.mono (h : RateCap B I T u w d b) (hb : b ≤ c) :
    RateCap B I T u w d c := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
theorem load_upper (hd : dim P = d) (hb : (∑ z ∈ T, w z:ℕ) ≤ b) :
    Cap (load P T u w) d (b*coeff B P d) := by
  have h := load_hilbert (B.pull P) T (B.image ∘ u) w
  have h' : (affineHilbertPolynomial (B.pull P)).natDegree = d :=
    (B.dimension P).trans hd
  rw [B.dimension P,hd,Polynomial.leadingCoeff,h'] at h
  refine cap_mono h (fun n => ?_) (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
  rw [load,load]
  simp only [Function.comp_apply,B.local_eq,le_refl]
theorem load_unit (hd : dim P = d) (hb : (T.card:ℚ) ≤ b) :
    Cap (load P T u (fun _ => 1)) d (b*coeff B P d) :=
  load_upper hd (by simpa using hb)
omit [Finite σ] in
theorem prime_map (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial σ E →+* F), P = RingHom.ker φ := by
  let _ := hp
  let R := MvPolynomial σ E ⧸ P
  let F := FractionRing R
  let ρ := algebraMap R F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_⟩
  ext g
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective R F),
    Ideal.Quotient.eq_zero_iff_mem]
end Dew71
end
end

/- AtlasDewRich71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
theorem interpolate_thick (N n : ℕ)
    (h : load P T u (fun _ => 1) n < affineHilbertFunction (B.pull P) N) :
    ∃ g, g ∉ P ∧ B.lifts g N ∧ ∀ z ∈ T, g ∈ P ⊔ thick (u z) (n+1) := by
  let R := MvPolynomial σ E
  let A := quotientDegreeLE (B.pull P) N
  let U (z : T) := P ⊔ thick (u z.val) (n+1)
  have hu (z : T) : P ≤ U z := le_sup_left
  let F : A →ₗ[E] ((z : T) → R ⧸ U z) :=
    LinearMap.pi fun z => ((Ideal.Quotient.factorₐ E (hu z)).toLinearMap.comp
      (B.factor P).toLinearMap).domRestrict A
  let _ : ∀ z : T, Module.Finite E (R ⧸ U z) := fun z => thick_finite P (u z.val) n
  have hn : ¬ Function.Injective F := by
    intro hF
    have hb := LinearMap.finrank_le_finrank_of_injective hF
    rw [Module.finrank_pi_fintype] at hb
    rw [load,←sum_coe_sort] at h
    simp only [one_mul] at h
    exact h.not_ge hb
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he,hne⟩ := hn
  obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hx
  refine ⟨B.tile p,?_,⟨p,hp,rfl⟩,?_⟩
  · intro hm
    exact hne (Subtype.ext ((Ideal.Quotient.eq_zero_iff_mem).mpr hm))
  intro z hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he ⟨z,hz⟩)
omit [Finite σ] in
theorem lower_eventual {Q : Ideal (MvPolynomial τ E)} (hd : dim Q = d)
    (hc : c < (affineHilbertPolynomial Q).coeff d) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℚ)^d < affineHilbertFunction Q n := by
  have hl : (Polynomial.monomial d c).natDegree ≤ d := Polynomial.natDegree_monomial_le c
  have hh : (Polynomial.monomial d c).coeff d < (affineHilbertPolynomial Q).coeff d := by
    simpa using hc
  filter_upwards [cap_lower hl hd.le hh,eventually_eval_affineHilbertPolynomial Q] with n hn he
  rwa [Polynomial.eval_monomial,he] at hn
theorem rich (h : Cap (load P T u (fun _ => 1)) d c)
    (hd : dim P = d) {a : ℕ} (ha : 0 < a) (hl : 0 < l)
    (hc : c*(l:ℚ)^d < coeff B P d*(a:ℚ)^d) :
    ∃ n : ℕ, 0 < n ∧ ∃ g, g ∉ P ∧ B.lifts g (a*n) ∧
      ∀ z ∈ T, g ∈ P ⊔ thick (u z) (l*n) := by
  have ha' : 0 < (a:ℚ)^d := by positivity
  have hl' : 0 < (l:ℚ)^d := by positivity
  obtain ⟨x,hx,hx'⟩ := exists_between hc
  have hv := h.strict ((lt_div_iff₀ hl').mpr hx)
  have hh := lower_eventual ((B.dimension P).trans hd) ((div_lt_iff₀ ha').mpr hx')
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  let n := N+M+1
  have hn : 0 < n := by unfold n;omega
  have h₁ := hN (l*n) ((show N ≤ n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ hl))
  have h₂ := hM (a*n) ((show M ≤ n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ ha))
  rw [Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ hl'.ne'] at h₁
  rw [Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ ha'.ne'] at h₂
  have h₃ : load P T u (fun _ => 1) (l*n) < affineHilbertFunction (B.pull P) (a*n) :=
    by exact_mod_cast h₁.trans h₂
  obtain ⟨g,hg,hg',hv⟩ := interpolate_thick _ _ h₃
  exact ⟨n,hn,g,hg,hg',fun z hz => (sup_le_sup_left (thick_anti _ (Nat.le_succ _)) _) (hv z hz)⟩
end Dew71
end
end

/- AtlasDewSurface71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
theorem RateCap.uniform (h : RateCap B I T u (fun _ => 1) (d-1) b) (hb : 0 ≤ b)
    (hd : 1 < d) (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) {a : ℚ} (ha : Allowed B g a)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) l) (hl : 0 < l)
    (hc : b*a ≤ l*c) :
    Cap (load P T u (fun _ => 1)) d (c*coeff B P d) := by
  have H := h.cut hb hd hP hp he hg ha (v:=fun _ => l) hv
  have hw : (fun _ : J => 1 * l) = fun _ => l * 1 := by simp
  rw [hw,load_scale (w:=fun _ => 1)] at H
  refine cap_cancel H hl ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (coeff_nonneg he.le)
omit [Finite σ] [Finite τ] in
theorem lift_allowed {n : ℕ} (h : B.lifts g n) : Allowed B g n :=
  ⟨1,n,by decide,by simpa using h,by simp⟩
theorem reduce_step {a m : ℕ} (ha : a < m) (hl : 0 < l) :
    ((a:ℚ)/l * ((m+1:ℚ)/l))*l^2 < (m:ℚ)^2 := by
  have hx : (a:ℚ)+1 ≤ (m:ℚ) := by exact_mod_cast ha
  have h := mul_le_mul_of_nonneg_right hx (show 0 ≤ (m:ℚ)+1 by positivity)
  have h' : (a:ℚ)*(m+1) < (m:ℚ)^2 := by linarith
  convert h' using 1
  field_simp
theorem RateCap.reduce {a m : ℕ}
    (h : RateCap B I T u (fun _ => 1) 1 ((a:ℚ)/l))
    (hP : I ≤ P) (hp : P.IsPrime) (hd : dim P = 2)
    (ha : a < m) (hl : 0 < l)
    (hcap : Cap (load P T u (fun _ => 1)) 2
      ((a:ℚ)/l*((m+1:ℚ)/l)*coeff B P 2)) :
    Cap (load P T u (fun _ => 1)) 2 ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2) := by
  have hc := mul_lt_mul_of_pos_left (reduce_step ha hl) (coeff_pos (B:=B) hp.ne_top hd)
  rw [←mul_assoc,mul_comm (coeff B P 2)] at hc
  obtain ⟨n,hn,g,hg,hg',hv⟩ := rich hcap hd (Nat.zero_lt_of_lt ha) hl hc
  refine h.uniform (d:=2) (by positivity) (by decide) hP hp hd hg (lift_allowed hg') hv
    (by positivity) ?_
  rw [Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by field_simp)
theorem RateCap.surface {a : ℕ} (h : RateCap B I T u (fun _ => 1) 1 ((a:ℚ)/l))
    (ha : 0 < a) (hl : 0 < l) :
    RateCap B I T u (fun _ => 1) 2 ((a:ℚ)/l*((a+1:ℚ)/l)) := by
  intro P hP hp hd
  let H (m : ℕ) := Cap (load P T u (fun _ => 1)) 2
    ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2)
  have hex : ∃ m, a < m ∧ H m := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((T.card:ℚ)*l/((a:ℚ)/l))
    refine ⟨n+a+1,by omega,load_unit hd ?_⟩
    rw [div_lt_iff₀ (by positivity),mul_comm (n:ℚ)] at hn
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact hn.le.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega)) (by positivity))
  obtain ⟨m,hm,hm'⟩ := hex
  have aux (n : ℕ) (hn : a < n) (hn' : H n) : H (a+1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases he : n = a+1
      · rwa [←he]
      cases n with
      | zero => omega
      | succ n =>
        have hc : H n := h.reduce hP hp hd (by omega) hl (by simpa [H] using hn')
        exact ih n (by omega) (by omega) hc
  simpa [H] using aux m hm hm'
end Dew71
end
end

/- AtlasDewJets71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord}  {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}
structure JetData (f : Family) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (i : Coord) (n : ℕ) : Prop where
  constant : ∀ c, d (ι c) = 0
  unit : d u = 1
  char : ∀ m, m+1 < n → (m+1:E) ≠ 0
  fresh : ∀ a, nodeAt ι u a ≠ 0
  inside : T ⊆ f.labels
  values : Set.InjOn (fun z => j z 0) (T : Set K)
  init : ∀ z ∈ T, j z 0 = (translate ι u (f.g z)).coeff 0
  aligned : ∀ z ∈ T, Aligned d (j z) i
theorem JetData.inj (h : JetData f ι u d j T i n) : Set.InjOn j (T : Set K) :=
  fun _ hz _ hy h' => h.values hz hy (congrFun h' 0)
theorem JetData.sub {a : Coord} (h : JetData f ι u d j T i n)
    (hs : S ⊆ T) (ha : a ≤ i) : JetData f ι u d j S a n :=
  ⟨h.constant,h.unit,h.char,h.fresh,Subset.trans hs h.inside,h.values.mono hs,
    fun z hz => h.init z (hs hz),fun z hz => (h.aligned z (hs hz)).sub ha⟩
structure Speeds (B : Box Coord) (l s v : ℕ) : Prop where
  first : B.S = fun _ => 1
  second : B.T = Fin.val
  pos : 0 < l
  ordinary : 0 < s
  index : 0 < v
  horizontal : l*s ≤ B.a
  vertical : l*v ≤ B.b
theorem after_one (i j : Coord) :
    WeightCap (fun _ => 1) (1+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · exact WeightCap.var _
  exact WeightCap.zero
theorem after_index (i j : Coord) :
    WeightCap Fin.val (j.val+1) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · exact WeightCap.var _
  exact WeightCap.zero
structure Law (Q : MvPolynomial Coord E) (i : Coord) (b w : ℕ) : Prop where
  ordinary : Q.totalDegree ≤ b
  index : WeightCap Fin.val w Q
  upper : active Q i
theorem Law.first (h : Law Q i b w) (hs : 0 < s) (hb : 2*(b-1) ≤ s) :
    (Implicit.motion d (after i) Q i 0).Small (fun _ => 1) s :=
  Implicit.small _ _ _ _ _ (after_one i) (WeightCap.of_total h.ordinary) hs hb
theorem Law.second (h : Law Q i b w) (hw : 2*(w-i.val)+1 ≤ v) :
    (Implicit.motion d (after i) Q i 0).Small Fin.val v :=
  Implicit.small _ _ _ _ _ (after_index i) h.index (Nat.zero_le _) hw
theorem Law.allowed (h : Law Q i b w) (hc : Speeds B l s v) (hb : 2*(b-1) ≤ s)
    (hw : 2*(w-i.val)+1 ≤ v) :
    Allowed (B.chart E) (pderiv i Q) (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact ((WeightCap.of_total h.ordinary).pd i).mono (by omega)
  · rw [hc.second,one_mul]
    exact (h.index.pd i).mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]
end Dew71
end
end

/- AtlasDewStill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {R : Type} [CommRing R] {P : Ideal R} {D : Derivation ℤ R R}
  {f g : R} {m n : ℕ}
def Still (D : Derivation ℤ R R) (P : Ideal R) (n : ℕ) (f : R) :=
  ∀ i < n, D^[i] f ∈ P
def Tangent (D : Derivation ℤ R R) (P : Ideal R) := ∀ f ∈ P, D f ∈ P
theorem Tangent.still (h : Tangent D P) (hf : f ∈ P) (n : ℕ) : Still D P n f := by
  intro i hi
  clear hi
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih
theorem iter_add (D : Derivation ℤ R R) (n : ℕ) (f g : R) :
    D^[n] (f+g) = D^[n] f + D^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_add,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
theorem iter_product (D : Derivation ℤ R R) (n : ℕ) (f g : R) :
    D^[n+1] (f*g) = D^[n] (D f*g) + D^[n] (f*D g) := by
  rw [Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm g,
    iter_add]
namespace Still
theorem mono (h : Still D P n f) (hm : m ≤ n) : Still D P m f :=
  fun i hi => h i (hi.trans_le hm)
theorem now (h : Still D P (n+1) f) : f ∈ P := h 0 (by omega)
theorem step (h : Still D P (n+1) f) : Still D P n (D f) :=
  fun i hi => h (i+1) (by omega)
theorem mul (h : Still D P n f) (g : R) : Still D P n (f*g) := by
  induction n generalizing f g with
  | zero => intro _ hi; omega
  | succ n ih =>
    rintro (_|i) hi
    · exact Ideal.mul_mem_right _ _ h.now
    rw [iter_product]
    exact P.add_mem (ih h.step _ i (by omega)) (ih (h.mono (Nat.le_succ _)) _ i (by omega))
theorem leading (h : Still D P n f) (g : R) :
    D^[n] (f*g) - D^[n] f*g ∈ P := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iter_product,Function.iterate_succ_apply,add_sub_right_comm]
    exact P.add_mem (ih h.step) (h.mul (D g) n (Nat.lt_succ_self _))
theorem next (h : Still D P n f) (g : R) :
    D^[n+1] (f*g) - D^[n+1] f*g - (n+1:R)*D^[n] f*D g ∈ P := by
  induction n generalizing f with
  | zero =>
    rw [iter_product]
    simp
  | succ n ih =>
    have h₁ := ih h.step
    have h₂ := h.leading (D g)
    convert P.add_mem h₁ h₂ using 1
    rw [iter_product,Function.iterate_succ_apply (n:=n+1),
      Function.iterate_succ_apply (n:=n) D f,Nat.cast_add_one]
    ring
def ideal (D : Derivation ℤ R R) (P : Ideal R) (n : ℕ) : Ideal R where
  carrier := {f | Still D P n f}
  zero_mem' := by
    intro i hi
    clear hi
    have he : D^[i] 0 = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih,map_zero]
    rw [he]
    exact P.zero_mem
  add_mem' := by
    intro f g hf hg i hi
    rw [iter_add]
    exact P.add_mem (hf i hi) (hg i hi)
  smul_mem' := by
    intro r f hf
    rw [smul_eq_mul,mul_comm]
    exact Still.mul hf r
theorem mem_ideal : f ∈ ideal D P n ↔ Still D P n f := Iff.rfl
theorem cancel (hp : P.IsPrime) (hg : g ∈ P) (ht : D g ∉ P)
    (hc : ∀ i : ℕ, i < n → (i+1:R) ∉ P) (h : Still D P (n+1) (f*g)) :
    Still D P n f := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hh : Still D P i f := fun j hj => ih j hj (hj.trans hi)
    have h₁ := P.sub_mem (h (i+1) (by omega)) (Ideal.mul_mem_left P (D^[i+1] f) hg)
    have h₂ := P.sub_mem h₁ (hh.next g)
    rw [sub_sub_cancel] at h₂
    exact (hp.mem_or_mem ((hp.mem_or_mem h₂).resolve_right ht)).resolve_left (hc i hi)
end Still
end Dew71
end
end

/- AtlasDewFraction71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open scoped Classical
variable {R E F : Type} [CommRing R] [Field E] [Field F]
  {φ : R →+* F} {D : Derivation ℤ R R}
def Fractions (φ : R →+* F) : Prop :=
  ∀ x, ∃ a b, φ b ≠ 0 ∧ φ a = x * φ b
def DifferentialAt (φ : R →+* F) (D : Derivation ℤ R R) (x y : F) :=
  ∃ a b, φ b ≠ 0 ∧ φ a = x * φ b ∧ φ (D a) = y*φ b + x*φ (D b)
namespace DifferentialAt
variable {x y z w : F}
theorem mapped (φ : R →+* F) (D : Derivation ℤ R R) (a : R) :
    DifferentialAt φ D (φ a) (φ (D a)) :=
  ⟨a,1,by simp,by simp,by simp⟩
theorem exists_value (h : Fractions φ) (D : Derivation ℤ R R) (x : F) :
    ∃ y, DifferentialAt φ D x y := by
  obtain ⟨a,b,hb,he⟩ := h x
  refine ⟨(φ (D a) - x*φ (D b))/φ b,a,b,hb,he,?_⟩
  rw [div_mul_cancel₀ _ hb,sub_add_cancel]
theorem unique (ht : Tangent D (RingHom.ker φ))
    (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D x z) : y = z := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  have h₀ : a*d-c*b ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_mul,ha,hc]
    ring
  have he := RingHom.mem_ker.mp (ht _ h₀)
  rw [map_sub,Derivation.leibniz,Derivation.leibniz] at he
  simp only [smul_eq_mul,map_sub,map_add,map_mul,ha,hc,h₁,h₂] at he
  apply mul_left_cancel₀ hb
  apply mul_left_cancel₀ hd
  linear_combination he
theorem add (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D z w) :
    DifferentialAt φ D (x+z) (y+w) := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
  ring
theorem mul (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D z w) :
    DifferentialAt φ D (x*z) (x*w+z*y) := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,ha,hc];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
  ring
end DifferentialAt
theorem Fractions.extend (h : Fractions φ) (ht : Tangent D (RingHom.ker φ)) :
    ∃ d : Derivation ℤ F F, ∀ a, d (φ a) = φ (D a) := by
  choose g hg using DifferentialAt.exists_value h D
  let f : F →+ F :=
    { toFun := g
      map_zero' := (hg 0).unique ht (by simpa using DifferentialAt.mapped φ D 0)
      map_add' := fun x y => (hg _).unique ht ((hg x).add (hg y)) }
  let d : Derivation ℤ F F := Derivation.mk' f.toIntLinearMap (fun x y =>
    (hg _).unique ht ((hg x).mul (hg y)))
  exact ⟨d,fun a => (hg _).unique ht (DifferentialAt.mapped φ D a)⟩
theorem fraction_point (P : Ideal R) (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : R →+* F), P = RingHom.ker φ ∧ Fractions φ := by
  let _ := hp
  let A := R ⧸ P
  let F := FractionRing A
  let ρ := algebraMap A F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_,?_⟩
  · ext a
    rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective A F),
      Ideal.Quotient.eq_zero_iff_mem]
  intro x
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=A) x
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hv : ρ (Ideal.Quotient.mk P v) ≠ 0 :=
    (map_ne_zero_iff ρ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨u,v,hv,(div_eq_iff hv).mp he⟩
end Dew71
end
end

/- AtlasDewSweep71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}
def sweep (d : Derivation ℤ E E) : Derivation ℤ (Polynomial E) (Polynomial E) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs - derivative'.restrictScalars ℤ
theorem sweep_coeff (d : Derivation ℤ E E) (P : Polynomial E) (i : ℕ) :
    (sweep d P).coeff i = d (P.coeff i) - (i+1:E)*P.coeff (i+1) := by
  change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P) - derivative P).coeff i = _
  rw [coeff_sub,coeff_derivative,mul_comm]
  rfl
theorem sweep_C (d : Derivation ℤ E E) (a : E) : sweep d (C a) = C (d a) := by
  ext i
  rw [sweep_coeff,coeff_C,coeff_C,coeff_C]
  split_ifs <;> simp_all
theorem sweep_X (d : Derivation ℤ E E) : sweep d Polynomial.X = -1 := by
  ext i
  rw [sweep_coeff]
  cases i <;> simp [coeff_X,coeff_one]
  split <;> simp
theorem sweep_degree (d : Derivation ℤ E E) (A : Polynomial E) :
    (sweep d A).natDegree ≤ A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [sweep_coeff,coeff_eq_zero_of_natDegree_lt hi,
    coeff_eq_zero_of_natDegree_lt (show A.natDegree < i+1 by omega),map_zero,mul_zero,sub_zero]
theorem sweep_last (d : Derivation ℤ E E) (A : Polynomial E) :
    (sweep d A).coeff A.natDegree = d A.leadingCoeff := by
  rw [sweep_coeff,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
  rfl
def Horizontal (d : Derivation ℤ E E) (n : ℕ) (A : Polynomial E) :=
  Polynomial.X^n ∣ sweep d A
namespace Horizontal
theorem of_zero (h : sweep d A = 0) : Horizontal d n A := by rw [Horizontal,h];exact dvd_zero _
theorem mono (h : Horizontal d n A) (hm : m ≤ n) : Horizontal d m A :=
  (pow_dvd_pow _ hm).trans h
theorem add (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A+B) := by
  rw [Horizontal,map_add];exact dvd_add h h'
theorem sub (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A-B) := by
  rw [Horizontal,map_sub];exact dvd_sub h h'
theorem mul (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A*B) := by
  rw [Horizontal,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)
theorem drop (h : Polynomial.X^(n+1) ∣ A) : Horizontal d n A := by
  rw [Horizontal,Polynomial.X_pow_dvd_iff]
  rw [Polynomial.X_pow_dvd_iff] at h
  intro i hi
  rw [sweep_coeff,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]
theorem recurrence : Horizontal d n A ↔
    ∀ i < n, d (A.coeff i) = (i+1:E)*A.coeff (i+1) := by
  simp only [Horizontal,Polynomial.X_pow_dvd_iff,sweep_coeff,sub_eq_zero]
theorem extend_order (h : Horizontal d n A) (h₀ : A.coeff 0 = 0)
    (hc : ∀ i < n, (i+1:E) ≠ 0) : Polynomial.X^(n+1) ∣ A := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih =>
    exact (mul_eq_zero.mp (((recurrence.mp h _ (by omega)).symm).trans
      (by rw [ih (by omega),map_zero]))).resolve_left (hc i (by omega))
end Horizontal
end Dew71
end
end

/- AtlasDewHorizontal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}
theorem square_primitive (h : Approx V W k b A B)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W) :
    ∃ x, k ≤ x ∧ x < b ∧ Nonempty (Primitive V W k x (2*x+2)) := by
  obtain ⟨hl,hm⟩ := h.nonzero hv hw
  obtain ⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩ := coprime_pair hl hm
  obtain ⟨_,ha,hb,hc⟩ := h
  rw [natDegree_mul hL hP] at ha
  rw [natDegree_mul hL hQ] at hb
  let x := max (P.natDegree-k) (Q.natDegree+k)
  have hx : x = max (P.natDegree-k) (Q.natDegree+k) := rfl
  refine ⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
  apply order_cancel_degree hL (by omega : L.natDegree+(2*x+2) ≤ 2*b)
  rwa [show L*(V*P+W*Q) = V*(L*P)+W*(L*Q) by ring]
namespace Primitive
variable (p : Primitive V W k x (2*x+2))
theorem scalar_sweep (hv : ¬ Polynomial.X ∣ V)
    (h₁ : Horizontal d (2*x+1) V) (h₂ : Horizontal d (2*x+1) W) :
    ∃ z : E, sweep d p.A = C z*p.A ∧ sweep d p.B = C z*p.B := by
  obtain ⟨L,hL,hA,hB⟩ := (p.kernel (L:=sweep d p.A) (M:=sweep d p.B) (k:=1)
    hv (by omega) (by decide)).mp (by
      refine ⟨(sweep_degree _ _).trans_lt (Nat.lt_succ_of_le p.capA),
        (Nat.add_le_add_right (sweep_degree _ _) _).trans_lt (Nat.lt_succ_of_le p.capB),?_⟩
      have hh := Horizontal.drop (d:=d) (n:=2*x+1) p.contact
      have hh' := dvd_add (dvd_mul_of_dvd_right h₁ p.A) (dvd_mul_of_dvd_right h₂ p.B)
      have ht := dvd_sub hh hh'
      rw [map_add,Derivation.leibniz,Derivation.leibniz] at ht
      simp only [smul_eq_mul] at ht
      convert ht using 1
      ring)
  have he := eq_C_of_natDegree_eq_zero (show L.natDegree = 0 by omega)
  exact ⟨L.coeff 0,by rw [←he,hA],by rw [←he,hB]⟩
include p in
theorem normalized (hv : ¬ Polynomial.X ∣ V)
    (h₁ : Horizontal d (2*x+1) V) (h₂ : Horizontal d (2*x+1) W) :
    ∃ q : Primitive V W k x (2*x+2), sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  obtain ⟨z,hA,hB⟩ := p.scalar_sweep hv h₁ h₂
  let a := p.A.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr p.nonzeroA
  have h₀ : d a = z*a := by
    rw [show a=p.A.leadingCoeff from rfl,←sweep_last,hA,coeff_C_mul]
    rfl
  have hi : d a⁻¹ + a⁻¹*z = 0 := by
    have ht := d.leibniz a a⁻¹
    rw [mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    linear_combination -ht
  have norm {T : Polynomial E} (hT : sweep d T = C z*T) :
      sweep d (C a⁻¹*T) = 0 := by
    rw [Derivation.leibniz,hT,sweep_C,smul_eq_mul,smul_eq_mul]
    calc
      _ = C (d a⁻¹ + a⁻¹*z)*T := by rw [map_add,map_mul];ring
      _ = 0 := by rw [hi,map_zero,zero_mul]
  have he : C a⁻¹ * C a = 1 := by rw [←map_mul,inv_mul_cancel₀ ha,map_one]
  have hu : C a⁻¹ ≠ (0:Polynomial E) := left_ne_zero_of_mul_eq_one he
  have hcop : IsCoprime (C a⁻¹*p.A) (C a⁻¹*p.B) := by
    obtain ⟨L,M,h⟩ := p.gcd
    refine ⟨C a*L,C a*M,?_⟩
    calc
      _ = (C a⁻¹*C a)*(L*p.A+M*p.B) := by ring
      _ = 1 := by rw [he,h,one_mul]
  have hd (T : Polynomial E) : (C a⁻¹*T).natDegree = T.natDegree :=
    natDegree_C_mul (inv_ne_zero ha)
  refine ⟨⟨_,_,mul_ne_zero hu p.nonzeroA,mul_ne_zero hu p.nonzeroB,hcop,
    (hd _).trans_le p.capA,by rw [hd];exact p.capB,by rw [hd,hd];exact p.full,?_⟩,
    norm hA,norm hB⟩
  rw [show V*(C a⁻¹*p.A) + W*(C a⁻¹*p.B) = C a⁻¹*(V*p.A+W*p.B) by ring]
  exact dvd_mul_of_dvd_right p.contact _
end Primitive
end Dew71
end
end

/- AtlasDewCenter71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}
variable {u : E}
def coeffDer (d : Derivation ℤ E E) : Derivation ℤ (Polynomial E) (Polynomial E) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem coeffDer_coeff (d : Derivation ℤ E E) (P : Polynomial E) (i : ℕ) :
    (coeffDer d P).coeff i = d (P.coeff i) := rfl
theorem coeffDer_C (d : Derivation ℤ E E) (a : E) :
    coeffDer d (C a) = C (d a) := by
  ext i;rw [coeffDer_coeff,coeff_C,coeff_C];split <;> simp
theorem translate_sweep (hu : d u = 1) (P : Polynomial E) :
    sweep d (taylor u P) = taylor u (coeffDer d P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add _ p q,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    induction n with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,sweep_C,coeffDer_C,taylor_C]
    | succ n ih =>
      have hX : coeffDer d Polynomial.X = 0 := by
        ext i;rw [coeffDer_coeff,coeff_X];split <;> simp
      rw [mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
        taylor_X,map_add _ Polynomial.X,sweep_X,sweep_C,hu,map_one,neg_add_cancel,
        mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]
theorem sweep_back (hu : d u = 1) (hp : sweep d P = 0) :
    coeffDer d (taylor (-u) P) = 0 := by
  have hh := translate_sweep hu (taylor (-u) P)
  rw [taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
  have he := congrArg (taylor (-u)) hh.symm
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem const_zero (hu : d u = 1) (hp : coeffDer d P = 0)
    (hc : ∀ i < P.natDegree, (i+1:E) ≠ 0) (he : eval u P = 0) : P = 0 := by
  have hh : Horizontal d P.natDegree (taylor u P) :=
    Horizontal.of_zero (by rw [translate_sweep hu,hp,map_zero])
  have h0 : (taylor u P).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
  have hs : (taylor u P).natDegree < P.natDegree+1 := by rw [natDegree_taylor];omega
  have h := small_power hs (hh.extend_order h0 hc)
  have he := congrArg (taylor (-u)) h
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem coeffDer_map (φ : F →+* E) (hd : ∀ x, d (φ x) = 0) (p : Polynomial F) :
    coeffDer d (p.map φ) = 0 := by
  ext i;rw [coeffDer_coeff,coeff_map,hd,coeff_zero]
end Dew71
end
end

/- AtlasDewFreshBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def NaturalDeriv (k : Type) [Field k] [Algebra (Polynomial k) E]
    (d : Derivation ℤ E E) :=
  ∀ p : Polynomial k, d (algebraMap (Polynomial k) E p) = algebraMap (Polynomial k) E (derivative p)
theorem fractions_field (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : Fractions (algebraMap (Polynomial k) E) := by
  intro z
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective (Polynomial k) z
  have hn : algebraMap (Polynomial k) E q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
  exact ⟨p,q,hn,(div_eq_iff hn).mp h⟩
theorem natural_exists (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : ∃ d : Derivation ℤ E E,NaturalDeriv k d := by
  let D : Derivation ℤ (Polynomial k) (Polynomial k) := derivative'.restrictScalars ℤ
  apply (fractions_field k E).extend (D:=D)
  intro f hf
  have h0 := IsFractionRing.injective (Polynomial k) E
    ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
  rw [h0,map_zero]
  exact zero_mem _
theorem NaturalDeriv.var (h : NaturalDeriv k d) : d (ν Polynomial.X) = 1 := by
  rw [h,derivative_X,map_one]
theorem NaturalDeriv.constant (h : NaturalDeriv k d) (a : k) :
    d (lifted E a) = 0 := by
  change d (ν (C a)) = 0
  rw [h,derivative_C,map_zero]
variable [Algebra k F]
def freshMap (k E F H : Type) [Field k] [Field E] [Field F] [Field H]
    [Algebra k F] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [Algebra (Polynomial F) H] [IsFractionRing (Polynomial F) H] : E →+* H :=
  IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
    ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))
theorem freshMap_apply (p : Polynomial k) :
    freshMap k E F H (ν p) = κ (p.map (algebraMap k F)) :=
  IsFractionRing.lift_algebraMap _ p
variable [Algebra E H]
theorem Fresh.deriv (h : Fresh k F E H)
    (he : NaturalDeriv k d) (hf : NaturalDeriv F δ) (a : E) :
    δ (algebraMap E H a) = algebraMap E H (d a) := by
  let f := algebraMap E H
  have hp (p : Polynomial k) : δ (f (ν p)) = f (d (ν p)) := by
    unfold f
    rw [he,h,h,hf,derivative_map]
  obtain ⟨p,q,hq,h'⟩ := fractions_field k E a
  apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
  have hh := hp p
  rw [h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
  exact add_left_cancel hh
end Dew71
end
end

/- AtlasDewSpecial71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def Same (v x : F) (a : H) :=
  ∃ p q : Polynomial F, eval v q ≠ 0 ∧ eval v p = x*eval v q ∧ κ p = a*κ q
theorem Same.add (h : Same v x a) (g : Same v y b) : Same v (x+y) (a+b) := by
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  obtain ⟨r,s,hs,hr,hr'⟩ := g
  refine ⟨p*s+q*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
  · rw [map_add,map_mul,map_mul,map_mul,hp',hr'];ring
theorem Same.mul (h : Same v x a) (g : Same v y b) : Same v (x*y) (a*b) := by
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  obtain ⟨r,s,hs,hr,hr'⟩ := g
  refine ⟨p*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
  · rw [eval_mul,eval_mul,hp,hr];ring
  · rw [map_mul,map_mul,hp',hr'];ring
theorem Same.zero (h : Same v x a) (ha : a = 0) : x = 0 := by
  subst a
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  rw [zero_mul] at hp'
  have he := (map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
  rw [he,eval_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_right hq
theorem same_map (ρ : E →+* F) [Algebra k F]
    (hc : ∀ a : k, ρ (lifted E a) = algebraMap k F a)
    (p : Polynomial k) :
    eval (ρ (ν Polynomial.X)) (p.map (algebraMap k F)) = ρ (ν p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
      map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_mul,map_pow,map_pow,←hc]
    rfl
variable [Algebra k F] [Algebra E H]
theorem Fresh.same (h : Fresh k F E H) (ρ : E →+* F)
    (hc : ∀ a : k, ρ (lifted E a) = algebraMap k F a) (w : E) :
    Same (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w) := by
  obtain ⟨p,q,hq,he⟩ := fractions_field k E w
  refine ⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
  · rw [same_map ρ hc]
    exact (map_ne_zero_iff _ ρ.injective).mpr hq
  · rw [same_map ρ hc,same_map ρ hc,he,map_mul]
  · rw [←h,←h,he,map_mul]
theorem same_polynomial (hc : ∀ a, Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
    (hv : ∀ i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) (p : MvPolynomial σ E) :
    Same v (φ p) (ψ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hc a
  | add _ _ h g => rw [map_add,map_add];exact h.add g
  | mul_X _ i h => rw [map_mul,map_mul];exact h.mul (hv i)
theorem same_prime (hc : ∀ a, Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
    (hv : ∀ i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) :
    RingHom.ker ψ ≤ RingHom.ker φ :=
  fun p hp => (same_polynomial hc hv p).zero hp
end Dew71
end
end

/- AtlasDewMinor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
theorem price_pad {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I (MvPolynomial σ E)} {l q : ℕ}
    (u v h : I → ℕ)
    (hh : ∀ i j, Priced w c (h i) (u i) (v j) (M i j))
    (hu : l + (∑ i,u i) ≤ r + ∑ i,v i) (ht : (∑ i,h i) ≤ q)
    (hD : WeightCap w c D) :
    WeightCap w (r*c+q) (D^l * M.det) := by
  rw [det_apply',mul_sum]
  refine WeightCap.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
  refine WeightCap.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he,mul_zero]
    exact WeightCap.zero
  have hc (i : I) := hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  apply ((hD.pow l).mul (WeightCap.prod (fun i _ => (hc i).2))).mono
  rw [sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
  have hu' : l + ((∑ i,(u (π i)-v i))+(∑ i,v i)) ≤ r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  omega
def chooseRows (E : Type) [CommRing E] (f : Fin k → Col a b) :=
  (1 : Matrix (Col a b) (Col a b) E).submatrix f id
theorem chooseRows_map {R S : Type} [CommRing R] [CommRing S]
    (η : R →+* S) (f : Fin k → Col a b) :
    (chooseRows R f).map η = chooseRows S f := by
  ext i j : 1
  simp [chooseRows,Matrix.one_apply]
theorem chooseRows_mul {R : Type} [CommRing R]
    (f : Fin k → Col a b) (M : Matrix (Col a b) (Fin k) R) :
    (chooseRows R f) * M = M.submatrix f id := by
  ext i j : 1
  change ((1 : Matrix (Col a b) (Col a b) R) * M) (f i) j = M (f i) j
  exact congrArg (fun N : Matrix (Col a b) (Fin k) R => N (f i) j) (Matrix.one_mul M)
theorem chooseRows_scale {R : Type} [CommRing R] (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q : Polynomial R) (f : Fin k → Col a b) :
    D^baseWeight a b * stackDet e (tableau P Q a b m) (chooseRows R f) =
    D^(∑ i, index (f i)) * stackDet e (panel D P Q a b m) (chooseRows R f) := by
  let g : Fin m ⊕ Fin k → R := Sum.elim (fun _ => 1) (fun i => D^index (f i))
  let h : Fin m ⊕ Fin k → R := fun i => D^index (e i)
  have hg : D^(∑ i, index (f i)) = ∏ i, g i := by
    simp [g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
  have hh : D^baseWeight a b = ∏ i,h i := by
    unfold h baseWeight
    rw [prod_pow_eq_pow_sum,Equiv.sum_comp e index]
  rw [hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i =>
    change D^index (e j)*shiftRow P Q i (e j) = 1*(D^index (e j)*shiftRow P Q i (e j))
    rw [one_mul]
  | inr i =>
    change D^index (e j)*chooseRows R f i (e j) = D^index (f i)*chooseRows R f i (e j)
    simp only [chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
    split_ifs with he
    · rw [he]
    · rw [mul_zero,mul_zero]
theorem Budget.minor (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (f : Fin k → Col a b)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (hf : (∑ i,index (f i)) ≤ tailWeight t k) :
    WeightCap w (tariff d x k t*c+m*s)
      (D^(tailWeight t k - ∑ i,index (f i)) *
       stackDet e (tableau P Q a b m) (chooseRows _ f)) := by
  let L : Fin m ⊕ Fin k → ℕ := Sum.elim Fin.val (fun i => index (f i))
  let J : Fin m ⊕ Fin k → ℕ := Sum.elim (fun _ => s) (fun _ => 0)
  refine price_pad L (fun i => index (e i)) J ?_ ?_ ?_ hD
  · rintro (i|i) j
    · exact h.row (i.isLt.trans_le hn) (e j)
    · change Priced w c 0 (index (f i)) (index (e j)) (chooseRows _ f i (e j))
      simp only [chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
      split_ifs with he
      · rw [he]
        exact fun _ => ⟨le_rfl,WeightCap.one.mono (Nat.zero_le _)⟩
      · exact fun h => (h rfl).elim
  · rw [Equiv.sum_comp e index,Fintype.sum_sum_type]
    change _ + (ladder m + (∑ i,index (f i))) ≤ _ + baseWeight a b
    have := price_identity ha hb hm hd t
    omega
  · simp [J,Fintype.sum_sum_type]
end Dew71
end
end

/- AtlasDewPlate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
theorem shift_limit (ha : A.natDegree ≤ t) (hb : B.natDegree ≤ t)
    {f : Fin k → Col a b} (hf : tailWeight t k < (∑ i,index (f i))) :
    (chooseRows F f * shifts A B a b k).det = 0 := by
  rw [chooseRows_mul,det_apply']
  refine sum_eq_zero fun π _ => ?_
  suffices H : ∏ i, (shifts A B a b k) (f (π i)) i = 0 from (mul_eq_zero_of_right _ H)
  by_contra he
  have hi (i : Fin k) : index (f (π i)) ≤ t+i.val := by
    have hn := prod_ne_zero_iff.mp he i (mem_univ i)
    by_contra! h
    apply hn
    cases hj : f (π i) with
    | inl j =>
      rw [hj] at h
      change (A * Polynomial.X^i.val).coeff j = 0
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X_pow]; exact (Nat.add_le_add_right ha _).trans_lt h))
    | inr j =>
      rw [hj] at h
      change (B * Polynomial.X^i.val).coeff j = 0
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X_pow]; exact (Nat.add_le_add_right hb _).trans_lt h))
  apply hf.not_ge
  have h := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [Equiv.sum_comp π (fun i => index (f i)),sum_add_distrib] at h
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,tailWeight,ladder] using h
def Fits (φ : MvPolynomial σ E →+* F) (w : σ → ℕ) (m : ℕ) (v : F) :=
  ∃ g, WeightCap w m g ∧ φ g = v
theorem Fits.zero : Fits φ w m 0 := ⟨0,WeightCap.zero,map_zero _⟩
theorem Fits.sum {ι : Type} {S : Finset ι} {v : ι → F}
    (h : ∀ i ∈ S, Fits φ w m (v i)) : Fits φ w m (∑ i ∈ S,v i) := by
  choose! g hc he using h
  exact ⟨_,WeightCap.sum hc,by rw [map_sum]; exact sum_congr rfl he⟩
theorem Fits.scal {v : F} (h : Fits φ w m v) (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (z : E) : Fits φ w m (ρ z * v) := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_,hg.scal z,by rw [map_mul,hc]⟩
namespace Common
variable (H : Common φ ρ e D P Q A B)
include H
theorem minor (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (f : Fin k → Col a b) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      (((φ D)^baseWeight a b)⁻¹ * ((φ D)^tailWeight (x+d) k *
        φ (stackDet e (panel D P Q a b m) (chooseRows _ f)))) := by
  rcases le_or_gt (∑ i,index (f i)) (tailWeight (x+d) k) with hf|hf
  · refine ⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (baseWeight a b) H.unit)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
    rw [←map_pow,←map_mul,←map_pow,←map_mul]
    apply congrArg φ
    rw [mul_left_comm,chooseRows_scale,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
  have hc := H.mul (chooseRows E f)
  rw [chooseRows_map,chooseRows_map,shift_limit (A:=A) (B:=B)
    (by have := H.capA; omega) (by have := H.capB;omega) hf,mul_zero] at hc
  rw [hc,mul_zero,mul_zero]
  exact Fits.zero
theorem all (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (N : Matrix (Fin k) (Col a b) E) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      ((((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c) *
        (N.map ρ * shifts A B a b k).det) := by
  rw [mul_assoc,mul_assoc,←H.mul,← Matrix.mul_one (N.map MvPolynomial.C),
    stack_sum,map_sum,mul_sum,mul_sum]
  refine Fits.sum fun f _ => ?_
  have hh := (H.minor h hD ha hb hm hd hn f).scal H.coeff (∏ i,N i (f i))
  rw [map_mul,map_prod]
  simp_rw [Matrix.map_apply,H.coeff]
  rw [map_prod] at hh
  rw [mul_left_comm ((φ D)^tailWeight (x+d) k),mul_left_comm (((φ D)^baseWeight a b)⁻¹)]
  exact hh
end Common
end Dew71
end
end

/- AtlasDewVander71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
def readRow (u : Fin k → E) (y : Fin k → Bool) (a b : ℕ) : Matrix (Fin k) (Col a b) E :=
  Matrix.of fun i j => eval (u i) (pairColumns (if y i then 1 else 0) (if y i then 0 else 1) j)
theorem readRow_mul (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (u : Fin k → E) (y : Fin k → Bool) (ρ : E →+* F) (i j : Fin k) :
    ((readRow u y a b).map ρ * shifts A B a b k) i j =
      eval (ρ (u i)) (if y i then A else B) * ρ (u i ^ j.val) := by
  let U : Polynomial F := if y i then 1 else 0
  let V : Polynomial F := if y i then 0 else 1
  let L := fun i : Fin k => leval (ρ (u i))
  have hrow (l : Col a b) :
      (readRow u y a b).map ρ i l = completion U V L a b i l := by
    change ρ (eval (u i) (pairColumns _ _ l)) = eval (ρ (u i)) (pairColumns U V l)
    cases l <;> cases hy : y i <;> simp [pairColumns,U,V,hy]
  rw [Matrix.mul_apply]
  simp_rw [hrow]
  rw [←Matrix.mul_apply,completion_mul A B U V L ha hb i j]
  change eval _ _ = _
  cases hy : y i <;> simp [U,V,hy]
theorem readRow_det (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (u : Fin k → E) (y : Fin k → Bool) (ρ : E →+* F) :
    ((readRow u y a b).map ρ * shifts A B a b k).det =
      (∏ i,eval (ρ (u i)) (if y i then A else B)) * ρ (vandermonde u).det := by
  rw [RingHom.map_det,←det_mul_column]
  congr 1
  ext i j
  exact readRow_mul ha hb u y ρ i j
theorem Common.evals (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (u : Fin k → E) (hu : Function.Injective u) (y : Fin k → Bool) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      ((((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c) *
        ∏ i,eval (ρ (u i)) (if y i then A else B)) := by
  have hh := (H.all h hD ha hb hm hd hn (readRow u y a b)).scal H.coeff
    (vandermonde u).det⁻¹
  rw [readRow_det H.capA H.capB,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
    mul_left_comm,inv_mul_cancel₀
      ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
  exact hh
end Dew71
end
end

/- AtlasDewInterpolate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
theorem vander_eval (ρ : E →+* F) (u : Fin k → E) (h : A.natDegree < k) :
    (vandermonde u).map ρ *ᵥ toFn k A = fun i => eval (ρ (u i)) A := by
  funext i
  have he := functional_sum (leval (ρ (u i))) 1 (toFn k A)
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
  refine Eq.trans ?_ he
  unfold mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  change ρ (u i ^ j.val) * _ = eval _ _ * _
  rw [one_mul,eval_X_pow,map_pow]
theorem Fits.coeff_of_eval [Infinite E] (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (S : Set E) (hS : S.Finite) (v : F) (w : σ → ℕ) (m : ℕ)
    (h : ∀ z ∉ S, Fits φ w m (v * eval (ρ z) A)) (l : ℕ) :
    Fits φ w m (v * A.coeff l) := by
  let k := A.natDegree+1
  let e := hS.infinite_compl.natEmbedding _
  let u := fun i : Fin k => (e i.val).val
  have hu : Function.Injective u :=
    fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have hv := nonsing_inv_mul (vandermonde u)
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
  have hI := congrArg (fun M : Matrix (Fin k) (Fin k) E => M.map ρ) hv
  rw [Matrix.map_mul,Matrix.map_one] at hI <;> try simp
  have he : ((vandermonde u)⁻¹).map ρ *ᵥ (fun i => eval (ρ (u i)) A) = toFn k A := by
    rw [←vander_eval ρ u (show A.natDegree < k from Nat.lt_succ_self _),
      mulVec_mulVec,hI,one_mulVec]
  by_cases hl : l < k
  · change Fits φ w m (v * toFn k A ⟨l,hl⟩)
    rw [←he,mulVec,dotProduct,mul_sum]
    refine Fits.sum fun i _ => ?_
    rw [Matrix.map_apply,mul_left_comm]
    exact (h (u i) (e i.val).property).scal hc _
  rw [coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
  exact Fits.zero
end Dew71
end
end

/- AtlasDewBlock71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
theorem Fits.prod_coeff [Infinite E] (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (p : Fin k → Polynomial F) (v : F)
    (h : ∀ u : Fin k → E, Function.Injective u →
      Fits φ w m (v * ∏ i,eval (ρ (u i)) (p i))) (l : Fin k → ℕ) :
    Fits φ w m (v * ∏ i,(p i).coeff (l i)) := by
  let g := fun (s : Finset (Fin k)) (u : Fin k → E) (i : Fin k) =>
    if i ∈ s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
  have hS (s : Finset (Fin k)) (u : Fin k → E) (hu : ∀ i ∉ s, ∀ j ∉ s, u i = u j → i=j) :
      Fits φ w m (v * ∏ i,g s u i) := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      simpa [g] using h u (fun i j hh => hu i (by simp) j (by simp) hh)
    | @insert i s hi ih =>
      rw [←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i = _ from
        if_pos (mem_insert_self i s)]
      refine Fits.coeff_of_eval hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
      intro z hz
      let u' := Function.update u i z
      have hu' : ∀ a ∉ s, ∀ b ∉ s, u' a = u' b → a=b := by
        intro a ha b hb he
        by_cases ha' : a=i
        · subst a
          by_contra hb'
          simp only [u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
          exact hz ⟨b,he.symm⟩
        by_cases hb' : b=i
        · subst b
          simp only [u',Function.update_self,Function.update_of_ne ha'] at he
          exact (hz ⟨a,he⟩).elim
        apply hu a (by simp [ha,ha']) b (by simp [hb,hb'])
        simpa [u',ha',hb'] using he
      have hv := ih u' hu'
      have he : (∏ j ∈ univ.erase i, g s u' j) =
          ∏ j ∈ univ.erase i, g (insert i s) u j := by
        apply prod_congr rfl
        intro j hj
        simp [g,u',(mem_erase.mp hj).1]
      rw [←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
      simpa only [g,u',if_neg hi,Function.update_self] using hv
  simpa [g] using hS univ (fun _ => 0) (by simp)
theorem Common.block [Infinite E] (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (tariff d x k (x+d)*c+m*s)
        (v * ∏ i,(if y i then A else B).coeff (l i)) := by
  refine ⟨(((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c),
    mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
      (pow_ne_zero _ H.unit)) H.ne,fun y l => ?_⟩
  exact Fits.prod_coeff H.coeff (fun i => if y i then A else B) _
    (fun u hu => H.evals h hD ha hb hm hd hn u hu y) l
end Dew71
end
end
end UnitFrost087
