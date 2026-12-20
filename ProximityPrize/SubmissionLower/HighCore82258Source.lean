import ProximityPrize.SubmissionLower.FrontBranch3
import ProximityPrize.SubmissionLower.ListProofA
set_option Elab.async false

-- merged module GoldBranch3
section Merged_GoldBranch3

set_option Elab.async false

-- merged module FrontBranch5
section Merged_FrontBranch5
set_option Elab.async false
set_option autoImplicit true
section
namespace P1_5
noncomputable section
open Polynomial P1
structure Direction (u : Words) (deleted : Finset I) where
  den : (Polynomial K)
  U : (Polynomial K)
  V : (Polynomial K)
  A : Fin 2 → (Polynomial K)
  out : Fin 2 → Fin 2 → (Polynomial K)
  den_nodes : ∀ i, den.eval (node i) ≠ 0
  U_ne : U ≠ 0
  V_ne : V ≠ 0
  U_dvd : U ∣ den
  coprime : IsCoprime U V
  phase : U * den.map twist = V * den
  degrees_eq : V.natDegree = U.natDegree
  primitive : IsCoprime (A 0) (A 1)
  height : U.natDegree + amplitudeDegree (A 0) (A 1) + deleted.card ≤ heightCap
  out_degree : ∀ i j, (out i j).degree <
    (k + U.natDegree + amplitudeDegree (A 0) (A 1) : ℕ)
  nodes : ∀ x ∉ deleted, ∀ i j, (out i j).eval (node x) =
    U.eval (node x) * ((A i).map twist).eval (node x) * u j x -
    V.eval (node x) * (A j).eval (node x) * twist (u i x)
variable {u : Words} {deleted : Finset I}
def Direction.s (F : Direction u deleted) := amplitudeDegree (F.A 0) (F.A 1)
def Direction.amp (F : Direction u deleted) (γ : K) := F.A 0 + C γ * F.A 1
structure Regular (F : Direction u deleted) (γ : K) : Prop where
  amp_ne : F.amp γ ≠ 0
  degree_eq : (F.amp γ).natDegree = F.s
  adjacent : IsCoprime (F.amp γ) ((F.amp γ).map twist)
  content_unit : IsCoprime (F.amp γ) F.U
  node_unit : ∀ i ∉ deleted, (F.amp γ).eval (node i) ≠ 0
def excluded (F : Direction u deleted) (Γ : Finset K) : Finset K := by
  classical exact Γ.filter (fun γ => ¬ Regular F γ)
structure CrossLift (F : Direction u deleted) where
  G : (Polynomial K)
  L : (Polynomial K)
  monic : G.Monic
  left : G ∣ F.U
  right : G.map twist ∣ F.V
  degree_lt : L.degree < (k + F.s + G.natDegree : ℕ)
  nodes : ∀ i ∉ deleted, L.eval (node i) = G.eval (node i) *
    ((F.A 0).eval (node i) * u 1 i - (F.A 1).eval (node i) * u 0 i)
structure Offset (F : Direction u deleted) {η : K} (anchor : BadMark u η) where
  pencil : (Polynomial K)
  pencil_degree : pencil.degree < k
  E : (Polynomial K)
  Q : (Polynomial K)
  E_monic : E.Monic
  left : E ∣ F.U
  right : E.map twist ∣ F.V
  proper : Q.degree < E.degree
  reduced : IsCoprime Q E
  raw : I → K
  raw_fixed : ∀ i ∉ deleted, twist (raw i) = raw i
  first : ∀ i ∉ deleted, u 0 i + η * u 1 i - anchor.decoder.eval (node i) =
    (F.amp η).eval (node i) * raw i / F.den.eval (node i)
  second : ∀ i ∉ deleted, u 1 i - pencil.eval (node i) =
    Q.eval (node i) / E.eval (node i) + (F.A 1).eval (node i) * raw i / F.den.eval (node i)
end
end P1_5
end
section
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
namespace P1_5
noncomputable section
open Polynomial P1
open ProximityPrize.Benchmark
open scoped BigOperators
variable {u : Words} {deleted : Finset I}
private theorem coprime_amplitudes (F : Direction u deleted) {γ δ : K} (hne : γ ≠ δ) :
    IsCoprime (F.amp γ) (F.amp δ) := by
  have hd : F.amp δ - F.amp γ * 1 = C (δ - γ) * F.A 1 := by
    simp only [Direction.amp, mul_one, map_sub]
    ring
  have hunit : IsUnit (C (δ - γ)) :=
    isUnit_C.mpr (sub_ne_zero.mpr hne.symm).isUnit
  apply (IsCoprime.sub_mul_left_right_iff (x := F.amp γ) (y := F.amp δ) (z := 1)).mp
  rw [hd, isCoprime_mul_unit_left_right hunit]
  exact F.primitive.add_mul_right_left _
private theorem card_of_failed_coprime (F : Direction u deleted) (S : Finset K)
    (Q : K → (Polynomial K)) {P : (Polynomial K)} (hP : P ≠ 0)
    (hbad : ∀ γ ∈ S, ¬ IsCoprime (F.amp γ) (Q γ))
    (hdiv : ∀ γ ∈ S, GCDMonoid.gcd (F.amp γ) (Q γ) ∣ P) :
    S.card ≤ P.natDegree := by
  classical
  let g (γ : K) := GCDMonoid.gcd (F.amp γ) (Q γ)
  have hne (γ : K) (hγ : γ ∈ S) : g γ ≠ 0 := by
    intro hz
    obtain ⟨H, hH⟩ := hdiv γ hγ
    change P = g γ * H at hH
    exact hP (by simpa only [hz, zero_mul] using hH)
  have hpos (γ : K) (hγ : γ ∈ S) : 1 ≤ (g γ).natDegree := by
    by_contra! h
    have hd : (g γ).natDegree = 0 := by omega
    have hu : IsUnit (g γ) := isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree (hne γ hγ), hd]
      rfl)
    exact hbad γ hγ ((gcd_isUnit_iff _ _).mp hu)
  have hpairs : (S : Set K).Pairwise (fun γ δ => IsCoprime (g γ) (g δ)) := by
    intro γ _ δ _ hne
    exact (coprime_amplitudes F hne).mono (gcd_dvd_left _ _) (gcd_dvd_left _ _)
  have hprod : (∏ γ ∈ S, g γ) ∣ P := Finset.prod_dvd_of_coprime hpairs hdiv
  calc
    S.card = ∑ γ ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ γ ∈ S, (g γ).natDegree := Finset.sum_le_sum hpos
    _ = (∏ γ ∈ S, g γ).natDegree := (natDegree_prod S g hne).symm
    _ ≤ P.natDegree := natDegree_le_of_dvd hprod hP
private def eliminant (F : Direction u deleted) (q : ℕ) (σ : K →+* K) : (Polynomial K) :=
  ((F.A 0).map σ) * F.A 1 ^ q - (F.A 0 ^ q) * ((F.A 1).map σ)
private theorem gcd_dvd_eliminant (F : Direction u deleted) (q : ℕ) [ExpChar K q]
    (σ : K →+* K) (hσ : ∀ γ, σ γ = γ ^ q) (hq : q ≠ 0) (γ : K) :
    GCDMonoid.gcd (F.amp γ) ((F.amp γ).map σ) ∣ eliminant F q σ := by
  have hpow : (F.amp γ)^q = F.A 0 ^ q + C (σ γ) * F.A 1 ^ q := by
    rw [Direction.amp, add_pow_expChar _ _ q, mul_pow, ← C_pow, ← hσ γ]
  have heq : eliminant F q σ =
      ((F.amp γ).map σ) * F.A 1 ^ q - (F.amp γ)^q * ((F.A 1).map σ) := by
    rw [hpow]
    simp only [eliminant, Direction.amp, Polynomial.map_add, Polynomial.map_mul, map_C]
    ring
  have hd : GCDMonoid.gcd (F.amp γ) ((F.amp γ).map σ) ∣ F.amp γ :=
    gcd_dvd_left _ _
  rw [heq]
  exact dvd_sub ((gcd_dvd_right _ _).mul_right _)
    ((hd.trans (dvd_pow_self _ hq)).mul_right _)
private theorem degree_zero_of_power_dvd_map {q : ℕ} (hq : 2 ≤ q) {σ : K →+* K}
    {P : (Polynomial K)} (hdiv : P ^ q ∣ P.map σ) : P.natDegree = 0 := by
  by_cases hP : P = 0
  · simp [hP]
  have h := natDegree_le_of_dvd hdiv (Polynomial.map_ne_zero hP)
  rw [natDegree_pow, natDegree_map_eq_of_injective σ.injective] at h
  have htwo := (Nat.mul_le_mul_right P.natDegree hq).trans h
  omega
private theorem eliminant_ne (F : Direction u deleted) {q : ℕ} (hq : 2 ≤ q)
    (σ : K →+* K) (hs : F.s ≠ 0) : eliminant F q σ ≠ 0 := by
  intro hz
  have hcross : ((F.A 0).map σ) * F.A 1 ^ q = F.A 0 ^ q * ((F.A 1).map σ) :=
    sub_eq_zero.mp hz
  have hp : IsCoprime (F.A 0 ^ q) (F.A 1 ^ q) := F.primitive.pow
  have h0 : F.A 0 ^ q ∣ (F.A 0).map σ := hp.dvd_of_dvd_mul_right
    (by rw [hcross]; exact dvd_mul_right _ _)
  have h1 : F.A 1 ^ q ∣ (F.A 1).map σ := hp.symm.dvd_of_dvd_mul_left
    (by rw [← hcross]; exact dvd_mul_left _ _)
  exact hs (by simp [Direction.s, amplitudeDegree, degree_zero_of_power_dvd_map hq h0,
    degree_zero_of_power_dvd_map hq h1])
private theorem eliminant_degree (F : Direction u deleted) (q : ℕ) (σ : K →+* K) :
    (eliminant F q σ).natDegree ≤ (q + 1) * F.s := by
  have h0 : (F.A 0).natDegree ≤ F.s := le_max_left _ _
  have h1 : (F.A 1).natDegree ≤ F.s := le_max_right _ _
  rw [eliminant, Nat.add_mul, one_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [add_comm]
    exact natDegree_mul_le_of_le (natDegree_map_le.trans h0) (natDegree_pow_le_of_le q h1)
  · exact natDegree_mul_le_of_le (natDegree_pow_le_of_le q h0) (natDegree_map_le.trans h1)
private theorem same_label {a b γ δ : K} (hpair : a ≠ 0 ∨ b ≠ 0)
    (hγ : a + γ * b = 0) (hδ : a + δ * b = 0) : γ = δ := by
  have hb : b ≠ 0 := by
    intro hz
    exact hpair.elim (fun ha => ha (by simpa [hz] using hγ)) (fun hb => hb hz)
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (show (γ - δ) * b = 0 from ?_)).resolve_right hb
  linear_combination hγ - hδ
private theorem top_pair (F : Direction u deleted) :
    (F.A 0).coeff F.s ≠ 0 ∨ (F.A 1).coeff F.s ≠ 0 := by
  have at_top (P : (Polynomial K)) (hp : P ≠ 0) (hd : P.natDegree = F.s) :
      P.coeff F.s ≠ 0 := by
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  by_cases h0 : F.A 0 = 0
  · exact Or.inr (at_top _ (F.primitive.ne_zero_or_ne_zero.resolve_left (by simp [h0]))
      (by simp [Direction.s, amplitudeDegree, h0]))
  by_cases h1 : F.A 1 = 0
  · exact Or.inl (at_top _ h0 (by simp [Direction.s, amplitudeDegree, h1]))
  rcases le_total (F.A 0).natDegree (F.A 1).natDegree with h | h
  · exact Or.inr (at_top _ h1 (max_eq_right h).symm)
  · exact Or.inl (at_top _ h0 (max_eq_left h).symm)
private theorem amp_degree_le (F : Direction u deleted) (γ : K) :
    (F.amp γ).natDegree ≤ F.s :=
  natDegree_add_le_of_degree_le (le_max_left _ _)
    ((natDegree_C_mul_le _ _).trans (le_max_right _ _))
private theorem card_node_failures (F : Direction u deleted) (S : Finset K)
    (hS : ∀ γ ∈ S, ∃ i : I, (F.amp γ).eval (node i) = 0) : S.card ≤ blockLength := by
  classical
  choose f hf using fun γ : S => hS γ γ.property
  rw [blockLength, ← IRSProfile.card_index, ← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro γ δ he
  apply Subtype.ext
  have hγ := hf γ
  have hδ := hf δ
  rw [← he] at hδ
  exact same_label
    ((F.primitive.map (evalRingHom (node (f γ)))).ne_zero_or_ne_zero)
    (by simpa [Direction.amp] using hγ)
    (by simpa [Direction.amp] using hδ)
theorem excluded_card_le (F : Direction u deleted) (Γ : Finset K) :
    (excluded F Γ).card ≤ (p + 1) * F.s + F.U.natDegree + blockLength + 1 := by
  classical
  let A := Γ.filter (fun γ => F.amp γ ≠ 0 ∧ ¬ IsCoprime (F.amp γ) ((F.amp γ).map twist))
  let U := Γ.filter (fun γ => ¬ IsCoprime (F.amp γ) F.U)
  let N := Γ.filter (fun γ => ∃ i : I, (F.amp γ).eval (node i) = 0)
  let L := Γ.filter (fun γ => (F.amp γ).coeff F.s = 0)
  have ha : A.card ≤ (p + 1) * F.s := by
    by_cases hs : F.s = 0
    · have hempty : A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro γ hγ
        obtain ⟨hamp, hbad⟩ := (Finset.mem_filter.mp hγ).2
        have hd := amp_degree_le F γ
        rw [hs, Nat.le_zero] at hd
        have hunit : IsUnit (F.amp γ) := isUnit_iff_degree_eq_zero.mpr (by
          rw [degree_eq_natDegree hamp, hd]
          rfl)
        exact hbad (by simpa only [mul_one] using
          (isCoprime_mul_unit_left_left hunit 1 _).mpr isCoprime_one_left)
      simp [hempty]
    · exact (card_of_failed_coprime F A (fun γ => (F.amp γ).map twist)
        (eliminant_ne F (by decide : 2 ≤ p) twist hs)
        (fun _ hγ => (Finset.mem_filter.mp hγ).2.2)
        (fun γ _ => gcd_dvd_eliminant F p twist (fun _ => rfl) (by decide) γ)).trans
          (eliminant_degree F p twist)
  have hu : U.card ≤ F.U.natDegree :=
    card_of_failed_coprime F U (fun _ => F.U) F.U_ne
      (fun _ hγ => (Finset.mem_filter.mp hγ).2) (fun _ _ => gcd_dvd_right _ _)
  have hn : N.card ≤ blockLength :=
    card_node_failures F N (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hl : L.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro γ hγ δ hδ
    exact same_label (top_pair F)
      (by simpa only [Direction.amp, coeff_add, coeff_C_mul] using (Finset.mem_filter.mp hγ).2)
      (by simpa only [Direction.amp, coeff_add, coeff_C_mul] using (Finset.mem_filter.mp hδ).2)
  have hsub : excluded F Γ ⊆ ((A ∪ U) ∪ N) ∪ L := by
    intro γ hγ
    obtain ⟨hΓ, hbad⟩ := Finset.mem_filter.mp hγ
    by_contra h
    simp only [Finset.mem_union, A, U, N, L, Finset.mem_filter, hΓ, true_and,
      not_or] at h
    obtain ⟨⟨⟨hA, hU⟩, hN⟩, hL⟩ := h
    have hne : F.amp γ ≠ 0 := by
      intro hz
      exact hL (by simp [hz])
    exact hbad ⟨hne, natDegree_eq_of_le_of_coeff_ne_zero (amp_degree_le F γ) hL,
      not_not.mp (fun hbadA => hA ⟨hne, hbadA⟩), not_not.mp hU,
      fun i _ hi => hN ⟨i, hi⟩⟩
  have hcount := Finset.card_le_card hsub
  have hAU := Finset.card_union_le A U
  have hAUN := Finset.card_union_le (A ∪ U) N
  have hAUNL := Finset.card_union_le ((A ∪ U) ∪ N) L
  omega
end
end P1_5
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace P1_5
noncomputable section
open Polynomial P1
open K1_12 (eq_on_puncture natDegree_lt_of_degree_lt_pos eval_unit_of_dvd)
open K1_12 (cancel_pair)
theorem eval_twist (P : (Polynomial K)) (i : I) :
    (P.map twist).eval (node i) = twist (P.eval (node i)) :=
  K1_12.eval_twist P i
theorem cross_lift {u deleted} (F : Direction u deleted) : Nonempty (CrossLift F) := by
  classical
  let d := k + F.U.natDegree + F.s
  let w (i : I) := (F.A 0).eval (node i) * u 1 i - (F.A 1).eval (node i) * u 0 i
  let A' (j : Fin 2) := (F.A j).map twist
  let P (j : Fin 2) := F.A 0 * F.out j 1 - F.A 1 * F.out j 0
  let P' (j : Fin 2) := A' 1 * F.out 0 j - A' 0 * F.out 1 j
  have hheight := F.height
  change F.U.natDegree + F.s + deleted.card ≤ heightCap at hheight
  have hmargin : k + 3 * heightCap ≤ blockLength := by decide
  have hroom : d + 2 * F.s + deleted.card ≤ blockLength := by
    dsimp only [d]
    omega
  have hk : 0 < k := by decide
  have hpos : 0 < d := by dsimp only [d]; omega
  have ha (j : Fin 2) : (F.A j).natDegree ≤ F.s := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have ha' (j : Fin 2) : (A' j).natDegree ≤ F.s := natDegree_map_le.trans (ha j)
  have hout (i j : Fin 2) : (F.out i j).natDegree < d :=
    natDegree_lt_of_degree_lt_pos hpos (F.out_degree i j)
  have hprod {a : (Polynomial K)} (ha : a.natDegree ≤ F.s) (i j : Fin 2) :
      (a * F.out i j).natDegree < d + F.s :=
    natDegree_mul_le.trans_lt (by have := hout i j; omega)
  obtain ⟨leftLift,hY,hYn⟩ := cancel_pair deleted (fun i => F.U.eval (node i)*w i) A' P d F.s
    (by simp only [A', natDegree_map_eq_of_injective twist.injective]; rfl)
    (F.primitive.map (Polynomial.mapRingHom twist)) hpos hroom
    (fun j => (natDegree_sub_le _ _).trans_lt (max_lt (hprod (ha 0) j 1) (hprod (ha 1) j 0)))
    (by intro i hi j; simp only [P, A', w, eval_sub, eval_mul, F.nodes i hi]; ring)
  obtain ⟨rightLift,hZ,hZn⟩ := cancel_pair deleted (fun i => F.V.eval (node i)*twist (w i)) F.A P' d F.s
    rfl F.primitive hpos hroom
    (fun j => (natDegree_sub_le _ _).trans_lt (max_lt (hprod (ha' 1) 0 j) (hprod (ha' 0) 1 j)))
    (by intro i hi j
        simp only [P', A', w, eval_sub, eval_mul, F.nodes i hi, eval_twist, map_sub, map_mul]
        ring)
  let f : RatFunc K := algebraMap (Polynomial K) (RatFunc K) leftLift / algebraMap (Polynomial K) (RatFunc K) F.U
  have heq : f.num * F.U = leftLift * f.denom := (RatFunc.num_mul_eq_mul_denom_iff F.U_ne).mpr rfl
  have hn (i : I) (hi : i ∉ deleted) : f.num.eval (node i) = f.denom.eval (node i) * w i := by
    have h := congrArg (eval (node i)) heq
    simp only [eval_mul, hYn i hi] at h
    apply mul_left_cancel₀ (eval_unit_of_dvd F.U_dvd (F.den_nodes i))
    linear_combination h
  have hleft : f.denom ∣ F.U := RatFunc.denom_div_dvd _ _
  have hdegG := natDegree_le_of_dvd hleft F.U_ne
  have hnf : f.num.natDegree < k + F.s + f.denom.natDegree := by
    by_cases hzero : f.num = 0
    · simp [hzero]
    have hy : leftLift ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at heq
      exact mul_ne_zero hzero F.U_ne heq
    have h := congrArg natDegree heq
    rw [natDegree_mul hzero F.U_ne, natDegree_mul hy f.denom_ne_zero] at h
    dsimp [d] at hY
    omega
  have heq' : f.denom.map twist * rightLift = f.num.map twist * F.V := by
    apply eq_on_puncture (deleted := deleted) (d := d + F.U.natDegree)
    · change d + F.U.natDegree + deleted.card ≤ blockLength
      dsimp only [d]
      omega
    · apply natDegree_mul_le.trans_lt
      have hg : (f.denom.map twist).natDegree ≤ f.denom.natDegree := natDegree_map_le
      omega
    · apply natDegree_mul_le.trans_lt
      have hg : (f.num.map twist).natDegree ≤ f.num.natDegree := natDegree_map_le
      have hh := F.degrees_eq
      dsimp [d]
      omega
    · intro i hi
      simp only [eval_mul, eval_twist, hn i hi, hZn i hi, map_mul]
      ring
  have hcop : IsCoprime (f.denom.map twist) (f.num.map twist) :=
    f.isCoprime_num_denom.symm.map (Polynomial.mapRingHom twist)
  exact ⟨⟨f.denom, f.num, f.monic_denom, hleft,
    hcop.dvd_of_dvd_mul_left (by rw [← heq']; exact dvd_mul_right _ _),
    degree_le_natDegree.trans_lt (by exact_mod_cast hnf), hn⟩⟩
end
end P1_5
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace P1_5_2
noncomputable section
open Polynomial P1 FrobeniusLocator ProximityPrize.Benchmark
open P1_5 (Direction Regular Offset eval_twist)
open K1_12 (eval_unit_of_dvd invariant_multiple)
open K1_12 (coprime_factor_of_label)
variable {u : Words} {deleted : Finset I} {F : Direction u deleted} {η γ : K}
  {anchor : BadMark u η}
private def translated (O : Offset F anchor) (m : BadMark u γ) :=
  m.decoder - anchor.decoder - C (γ-η) * O.pencil
private def numerator (O : Offset F anchor) (m : BadMark u γ) :=
  O.E * translated O m - C (γ-η) * O.Q
private theorem E_nodes (O : Offset F anchor) (i : I) : O.E.eval (node i) ≠ 0 :=
  eval_unit_of_dvd (O.left.trans F.U_dvd) (F.den_nodes i)
private theorem translated_degree (O : Offset F anchor) (m : BadMark u γ) :
    (translated O m).degree < k := by
  unfold translated
  rw [C_mul']
  exact Principal.degree_sub_lt (Principal.degree_sub_lt m.degree anchor.degree)
    (Principal.degree_smul_lt _ O.pencil_degree)
private theorem numerator_degree (O : Offset F anchor) (m : BadMark u γ) :
    (numerator O m).natDegree < k + O.E.natDegree := by
  have hQ := O.proper.trans_le (degree_le_natDegree (p := O.E))
  by_cases hz : numerator O m = 0
  · simpa only [hz, natDegree_zero] using
      (Nat.lt_of_lt_of_le (show 0 < k by decide) (Nat.le_add_right k O.E.natDegree))
  apply (natDegree_lt_iff_degree_lt hz).mpr
  apply Principal.degree_sub_lt (Strata.degree_mul_lt_add O.E (translated O m)
    O.E.natDegree k le_rfl (translated_degree O m))
  rw [C_mul']
  exact Principal.degree_smul_lt _ (hQ.trans_le (by exact_mod_cast Nat.le_add_left _ _))
private theorem hits (O : Offset F anchor) (W : (Polynomial K)) (hW : F.den = O.E * W)
    (m : BadMark u γ) (avoid : Disjoint m.support deleted) (i : I) (hi : i ∈ m.support) :
    W.eval (node i) * (numerator O m).eval (node i) = (F.amp γ).eval (node i) * O.raw i := by
  have hd := Finset.disjoint_left.mp avoid hi
  have he := E_nodes O i
  have hf := O.first i hd
  have hs := O.second i hd
  have hn := F.den_nodes i
  have hw : F.den.eval (node i) = O.E.eval (node i) * W.eval (node i) := by rw [hW, eval_mul]
  simp only [Direction.amp, eval_add, eval_C, eval_mul] at hf ⊢
  rw [eq_div_iff hn] at hf
  have hs' : O.E.eval (node i) * F.den.eval (node i) * (u 1 i - O.pencil.eval (node i)) =
      F.den.eval (node i) * O.Q.eval (node i) + O.E.eval (node i) * ((F.A 1).eval (node i) * O.raw i) := by
    rw [hs]
    field_simp [he, hn]
  simp only [numerator, translated, eval_sub, eval_mul, eval_C, m.hits i hi]
  apply mul_left_cancel₀ he
  rw [← mul_assoc, ← hw]
  linear_combination O.E.eval (node i) * hf + (γ - η) * hs'
private theorem fixed_numerator (O : Offset F anchor) (W : (Polynomial K)) (hW : F.den = O.E * W)
    (m : BadMark u γ) (avoid : Disjoint m.support deleted) (reg : Regular F γ) :
    ∃ N : (Polynomial K), numerator O m = F.amp γ * N ∧ (W*N).map twist = W*N := by
  classical
  obtain ⟨l, hl⟩ := O.left
  obtain ⟨r, hr⟩ := O.right
  have hl0 : l ≠ 0 := fun hz => F.U_ne (by simp [hl, hz])
  have hr0 : r ≠ 0 := fun hz => F.V_ne (by simp [hr, hz])
  have hWnodes (i : I) : W.eval (node i) ≠ 0 :=
    eval_unit_of_dvd (hW ▸ dvd_mul_left W O.E) (F.den_nodes i)
  have hEσ : O.E.map twist ≠ 0 := (O.E_monic.map twist).ne_zero
  have hphase : l * W.map twist = r * W := by
    apply mul_left_cancel₀ (mul_ne_zero O.E_monic.ne_zero hEσ)
    have h := F.phase
    rw [hl, hr, hW, Polynomial.map_mul] at h
    linear_combination h
  let a := F.amp γ
  let P := numerator O m
  let diff := l * a.map twist * P - r * a * P.map twist
  have zero_at (i : I) (hi : i ∈ m.support) : diff.eval (node i) = 0 := by
    have hrw := O.raw_fixed i (Finset.disjoint_left.mp avoid hi)
    have h1 := hits O W hW m avoid i hi
    have h2 := congrArg twist h1
    simp only [map_mul, hrw] at h2
    have h3 := congrArg (eval (node i)) hphase
    simp only [eval_mul, eval_twist] at h3
    simp only [diff, eval_sub, eval_mul, eval_twist]
    change W.eval (node i) * P.eval (node i) = a.eval (node i) * O.raw i at h1
    change twist (W.eval (node i)) * twist (P.eval (node i)) =
      twist (a.eval (node i)) * O.raw i at h2
    apply (mul_eq_zero.mp (show W.eval (node i) * _ = 0 from ?_)).resolve_left (hWnodes i)
    linear_combination l.eval (node i) * twist (a.eval (node i)) * h1 -
      l.eval (node i) * a.eval (node i) * h2 +
      a.eval (node i) * twist (P.eval (node i)) * h3
  have ident : diff = 0 := by
    by_contra hne
    have hroot := Strata.root_nodes_card_le node IRSProfile.domain.injective diff hne m.support zero_at
    have hld : O.E.natDegree + l.natDegree = F.U.natDegree := by
      rw [hl, natDegree_mul O.E_monic.ne_zero hl0]
    have hrd : O.E.natDegree + r.natDegree = F.U.natDegree := by
      rw [← F.degrees_eq, hr, natDegree_mul hEσ hr0, natDegree_map_eq_of_injective twist.injective]
    have hP := numerator_degree O m
    have hA := reg.degree_eq
    have hheight := F.height
    change F.U.natDegree + F.s + deleted.card ≤ heightCap at hheight
    have hmargin : k + heightCap ≤ agreement := by
      change 164399 ≤ 179944
      decide
    have hdeg : diff.natDegree ≤ max (l.natDegree + a.natDegree + P.natDegree)
        (r.natDegree + a.natDegree + P.natDegree) := by
      apply (natDegree_sub_le _ _).trans
      exact max_le_max
        (natDegree_mul_le.trans (Nat.add_le_add_right
          (natDegree_mul_le.trans (Nat.add_le_add_left natDegree_map_le _)) _))
        (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le natDegree_map_le))
    change P.natDegree < _ at hP
    change a.natDegree = _ at hA
    have hcount := m.agreement
    omega
  have eqn : l * a.map twist * P = r * a * P.map twist := sub_eq_zero.mp ident
  have hlU : l ∣ F.U := hl ▸ dvd_mul_left l O.E
  have cop : IsCoprime a (l * a.map twist) :=
    (reg.content_unit.of_isCoprime_of_dvd_right hlU).mul_right reg.adjacent
  have hdvd : a ∣ P := by
    apply cop.dvd_of_dvd_mul_left
    rw [eqn]
    exact (dvd_mul_left a r).mul_right _
  obtain ⟨N, hN⟩ := hdvd
  refine ⟨N, hN, ?_⟩
  have hred : l*N = r*N.map twist := by
    apply mul_left_cancel₀ (mul_ne_zero reg.amp_ne ((Polynomial.map_ne_zero_iff twist.injective).mpr reg.amp_ne))
    rw [hN, Polynomial.map_mul] at eqn
    linear_combination eqn
  rw [Polynomial.map_mul]
  apply mul_left_cancel₀ hl0
  linear_combination N.map twist * hphase - W * hred
end
end P1_5_2
end

end Merged_FrontBranch5

-- merged module GoldBranch5
section Merged_GoldBranch5
set_option Elab.async false
set_option autoImplicit true

end Merged_GoldBranch5

-- merged module GoldBranch3
section Merged_GoldBranch3
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_3
noncomputable section
open P3 Polynomial
open P1_3 (Bank cutDegree)
end
end P3_3
end

end Merged_GoldBranch3

end Merged_GoldBranch3

-- merged module UpperBranch5
section Merged_UpperBranch5

set_option Elab.async false

-- merged module GoldBranch6
section Merged_GoldBranch6
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_6
noncomputable section
open Polynomial
open P3 (I K agreement)
open K1_13 (Geom extend Row Shape shape InBox Fits Contact remaining chart liftedChart
  mixed32 ceilDiv atJet OrderAt indexDegree)
open scoped BigOperators
abbrev physicalDegree := P3.physicalDegree
abbrev taylorLength : ℕ := physicalDegree + 1
abbrev incidenceGap : ℕ := agreement - physicalDegree
abbrev primaryBox : Shape := P0_9.primaryBox
def TrueWeightLE {n : ℕ} (P : Row n) (D : ℕ) : Prop :=
  ∀ m ∈ P.support, (P.coeff m).natDegree +
    m.sum (fun i a => (physicalDegree - i.val) * a) ≤ D
abbrev factorCap : ℕ := 0x32cdf437872295e
abbrev commonBox : Shape := ⟨6245, 2022, 0⟩
abbrev resultantBox : Shape := ⟨0x38c7faf0, 0x13315480, 0⟩
abbrev fatOrder : ℕ := 69360
abbrev divisorOrder : ℕ := 56875
abbrev isolatedOrder : ℕ := 1734
structure FatEquations where
  common : Row 3
  residual : Row 3
  common_ne : common ≠ 0
  residual_ne : residual ≠ 0
  common_total : common.totalDegree ≤ commonBox.b
  common_index : indexDegree common ≤ commonBox.j
  residual_total : residual.totalDegree ≤ resultantBox.b
  residual_index : indexDegree residual ≤ resultantBox.j
def linearChart (p : Shape) : Shape :=
  let i := 3 + taylorLength * (p.j - 2)
  ⟨max (1 + taylorLength * (p.b - 1)) i, i, min (taylorLength + 1) (i / 3)⟩
def surfaceNumerator32 (p q : Shape) : ℕ :=
  let L := taylorLength
  let g : Shape := ⟨max p.b (p.j + 1), p.j + 1, min (p.t + 1) ((p.j + 1) / 3)⟩
  let a := liftedChart (L + 1) p
  let b := liftedChart (L + 2) p
  min (mixed32 p q (chart (L + 1) p) (chart (L + 2) p))
    (mixed32 p q a b + (L + 1) * mixed32 p q g b + (L + 2) * mixed32 p q g a)
def physicalPrice (x : Shape) (l : ℕ) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let numerator := ceilDiv (surfaceNumerator32 p q) 32 +
    ceilDiv ((P3.t + 2 * incidenceGap) * x.b * q.b * (chart (taylorLength + 1) p).b)
      incidenceGap
  let auxBox := q.plus (p.scale 4)
  let curves := mixed32 p q auxBox h + 2 * x.t * mixed32 p p p h
  let points := mixed32 p q auxBox p + 2 * x.t * mixed32 p p p p
  ceilDiv numerator l + 2 * physicalDegree * x.b * q.b +
    ceilDiv (P3.t * curves + 2 * incidenceGap * points) (32 * incidenceGap)
def fatPrice (x : Shape) : ℕ :=
  let p := x.chamber
  let h := if x.t = 1 then linearChart p else chart (taylorLength + 4) p
  let q : Shape := resultantBox
  let big : Shape := ⟨commonBox.b + q.b / divisorOrder, commonBox.j + q.j / divisorOrder, 0⟩
  let cut : Shape := ⟨max (max h.b big.b) (max h.j (big.j + 1)),
    max h.j (big.j + 1), max 1 h.t⟩
  let divisors := ceilDiv (P3.t * mixed32 p big cut h) (32 * incidenceGap) +
    ceilDiv (mixed32 p big cut p) 32 + 20 * p.b * h.b^2 + 5 * physicalDegree * p.b * h.b + 1
  let singular := if 1 < x.t then ceilDiv (4 * x.t * mixed32 p p h h) 32 + x.t * x.b^2 + 1 else 0
  let curveLength := (fatOrder - isolatedOrder + 1) * (fatOrder - divisorOrder + 2 - isolatedOrder)
  let curves := ceilDiv (P3.t * mixed32 p q q h + incidenceGap * mixed32 p q q p)
    (32 * incidenceGap * curveLength)
  let isolated := ceilDiv (3 * q.j^2 * (2 * q.b - q.j)) (4 * fatOrder * (fatOrder - divisorOrder + 1) * isolatedOrder)
  divisors + singular + curves + isolated
end
end P3_6
end
section
namespace P3_6
noncomputable section
open P3 (K)
open K1_13 (extend Row Shape shape Fits atJet OnFactor FatEligible)
open scoped BigOperators
end
end P3_6
end

end Merged_GoldBranch6

-- merged module GoldBranch6N4
section Merged_GoldBranch6N4
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_6_4
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev firstOrder : ℕ := 6317872
abbrev secondOrder : ℕ := 3661738
abbrev bankRank : ℕ := 0x4b8ba3f30d83cce664
def mixedWeight (a : SeedVar →₀ ℕ) : ℕ :=
  6819 * a none + 48914 * a.some.degree
theorem mixedWeight_add (a b : SeedVar →₀ ℕ) :
    mixedWeight (a + b) = mixedWeight a + mixedWeight b := by
  simp only [mixedWeight, Finsupp.add_apply, Finsupp.some_add, map_add, Nat.mul_add]
  ac_rfl
def MixedOrder (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (translate (atPoint z y) F).support, d ≤ mixedWeight a
def PairOrders (F G : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) : Prop :=
  MixedOrder F z y firstOrder ∧ MixedOrder G z y secondOrder
structure CommonPair (F G : GenericRow) where
  fixed : Finset GenericRow
  moving : Finset GenericRow
  pure : (Polynomial GenericX)
  exponent : GenericRow → ℕ
  left : GenericRow
  right : GenericRow
  pure_ne : pure ≠ 0
  pure_degree : pure.natDegree ≤ 140000
  fixed_kind : ∀ f ∈ fixed, Irreducible f ∧ 0 < jetTotal f ∧ seedDegree f = 0
  moving_kind : ∀ f ∈ moving, Irreducible f ∧ 0 < jetTotal f ∧
    0 < seedDegree f ∧ f.degreeOf (some 2) = 0
  fixed_total : jetTotal (∏ f ∈ fixed, f) ≤ 125
  fixed_index : jetIndex (∏ f ∈ fixed, f) ≤ 42
  moving_total : jetTotal (∏ f ∈ moving, f) ≤ 17
  moving_index : jetIndex (∏ f ∈ moving, f) ≤ 5
  moving_seed : seedDegree (∏ f ∈ moving, f) ≤ 180
  left_eq : F = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) *
    (∏ f ∈ moving, f ^ exponent f)) * left
  right_eq : G = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) *
    (∏ f ∈ moving, f ^ exponent f)) * right
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  proper : IsRelPrime left right
  left_caps : Caps firstBox left
  right_caps : Caps secondBox right
end
end P3_6_4
end
section
namespace P3_6_4
noncomputable section
open K1_13 K1_13_4 MvPolynomial
open scoped Polynomial BigOperators
open P0_9_4 (clear_denominators)
open P0_9_4 (inclX_injective coefficientDerivative coeff_coefficientDerivative dotted polynomialPoint eval_dotted eval_map_point degreeOf_le_of_support_subset dotted_weight seed_weight)
private theorem small_cast_ne_zero (n : ℕ) (hpos : 0 < n) (hsmall : n ≤ 17) :
    (n : GenericX) ≠ 0 := by
  let : CharP GenericX K1.p := charP_of_injective_ringHom (inclConst.comp embed).injective K1.p
  intro hz
  have hlarge : 17 < K1.p := by decide
  exact (not_le_of_gt (hsmall.trans_lt hlarge))
    (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff GenericX K1.p n).mp hz))
private theorem pderiv_moved {P : GenericRow} {i j k : SeedVar} (h : P.degreeOf k = 0) :
    pderiv k (MvPolynomial.X j * pderiv i P) = pderiv k (MvPolynomial.X j : GenericRow) * pderiv i P := by
  have hzero : pderiv k (pderiv i P) = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le i k P).trans_eq h))
  rw [pderiv_mul, hzero, mul_zero, add_zero]
private theorem partial_not_dvd {f g : GenericRow} (i k : SeedVar) (a : GenericX)
    (hi : 0 < f.degreeOf i) (hsmall : f.degreeOf i ≤ 17) (hk : f.degreeOf k = 0)
    (ha : a ≠ 0) (hg : pderiv k g = C a * pderiv i f) : ¬ f ∣ g := by
  have hpartial : pderiv i f ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero i f (small_cast_ne_zero _ hi hsmall)
  have hnonzero : C a * pderiv i f ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) hpartial
  have hdegree : (C a * pderiv i f).degreeOf i ≤ f.degreeOf i - 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_pderiv_le_sub_one i f)
  rintro ⟨q, hq⟩
  rw [hq, pderiv_mul, pderiv_eq_zero_of_degreeOf_eq_zero hk, zero_mul, zero_add] at hg
  have hq' : pderiv k q ≠ 0 := by
    intro hz
    exact hnonzero (by rw [← hg, hz, mul_zero])
  rw [← hg, degreeOf_mul_eq (ne_zero_of_degreeOf_ne_zero hi.ne') hq'] at hdegree
  omega
private theorem dotted_relPrime {f r : GenericRow} (hf : Irreducible f)
    (hb : 0 < jetTotal f) (ht : jetTotal f ≤ 17) (htop : f.degreeOf (some 2) = 0)
    (hr : r.support ⊆ f.support) (a : GenericX) (ha : a ≠ 0) :
    IsRelPrime f (dotted r (C a * f)) := by
  have hd (i : SeedVar) : (C a * f).degreeOf i = f.degreeOf i := by
    rw [degreeOf_mul_eq (C_ne_zero.mpr ha) hf.ne_zero, degreeOf_C, zero_add]
  have hsmall (i : Fin 3) : f.degreeOf (some i) ≤ 17 :=
    (degreeOf_le_weightedTotalDegree (fun j : SeedVar => j.elim 0 (fun _ => 1))
      (some i) (show 0 < (1 : ℕ) by decide) f).trans ht
  have hzero (i : SeedVar) (hi : f.degreeOf i = 0) : pderiv i r = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
      ((degreeOf_le_of_support_subset hr i).trans_eq hi))
  have htop' : (C a * f).degreeOf (some 2) = 0 := (hd _).trans htop
  apply hf.isRelPrime_iff_not_dvd.mpr
  by_cases h₁ : f.degreeOf (some 1) = 0
  · have h₀ : 0 < f.degreeOf (some 0) := by
      by_contra! h₀
      have hz : jetTotal f ≤ 0 := by
        apply Finset.sup_le
        intro m hm
        have hm₀ := (le_degreeOf_of_mem_support (some 0) hm).trans h₀
        have hm₁ := (le_degreeOf_of_mem_support (some 1) hm).trans_eq h₁
        have hm₂ := (le_degreeOf_of_mem_support (some 2) hm).trans_eq htop
        rw [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three]
        simp [Nat.eq_zero_of_le_zero hm₀, Nat.eq_zero_of_le_zero hm₁, Nat.eq_zero_of_le_zero hm₂]
      omega
    have h₁' : (C a * f).degreeOf (some 1) = 0 := (hd _).trans h₁
    refine partial_not_dvd (some 0) (some 1) a h₀ (hsmall 0) h₁ ha ?_
    unfold dotted
    rw [pderiv_eq_zero_of_degreeOf_eq_zero h₁']
    simp only [mul_zero, add_zero, map_add, hzero _ h₁, zero_add, pderiv_moved h₁',
      pderiv_X_self, one_mul]
    rw [pderiv_C_mul]
  · refine partial_not_dvd (some 1) (some 2) ((2 : GenericX) * a) (Nat.pos_of_ne_zero h₁)
      (hsmall 1) htop (mul_ne_zero (small_cast_ne_zero 2 (by decide) (by decide)) ha) ?_
    unfold dotted
    rw [map_add, map_add, hzero _ htop, pderiv_moved (i := some 0) (j := some 1) htop',
      pderiv_X_of_ne (by decide : (some 1 : SeedVar) ≠ some 2), zero_mul, add_zero,
      pderiv_C_mul, pderiv_moved htop', pderiv_X_self, one_mul, pderiv_C_mul]
    simp only [zero_add, map_mul, mul_assoc]
theorem moving_cutter (f : GenericRow) (hf : Irreducible f)
    (hb : 0 < jetTotal f) (ht : jetTotal f ≤ 17) (htop : f.degreeOf (some 2) = 0) :
    ∃ g : GenericRow, IsRelPrime f g ∧ seedDegree g ≤ seedDegree f ∧
      jetTotal g ≤ jetTotal f ∧ jetIndex g ≤ jetIndex f + 1 ∧
      ∀ (z : Geom) (S : (Polynomial Geom)),
        eval (atPoint (inclConst z) (trajectory S)) f = 0 →
        eval (atPoint (inclConst z) (trajectory S)) g = 0 := by
  obtain ⟨d, P, hd, hs, hP⟩ := clear_denominators f
  let r := MvPolynomial.map inclX (coefficientDerivative P)
  let A := MvPolynomial.map inclX P
  have hA : A.support = f.support := (support_map_of_injective P inclX_injective).trans hs
  have hr : r.support ⊆ f.support := by
    intro m hm
    rw [← hs, MvPolynomial.mem_support_iff]
    rw [MvPolynomial.mem_support_iff, coeff_map, coeff_coefficientDerivative] at hm
    intro hz
    exact hm (by rw [hz, map_zero, map_zero])
  have htopP : P.degreeOf (some 2) = 0 := by rwa [degreeOf_eq_sup, hs, ← degreeOf_eq_sup]
  have ha : inclX d ≠ 0 := (map_ne_zero_iff inclX inclX_injective).mpr hd
  refine ⟨dotted r A, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show A = C (inclX d) * f from hP]
    exact dotted_relPrime hf hb ht htop hr _ ha
  · rw [← seed_weight, ← seed_weight]
    simpa [weightedTotalDegree, hA] using
      dotted_weight (Pi.single none 1) r A 0 (hA.symm ▸ hr) (by decide) (by decide)
  · simpa [jetTotal, weightedTotalDegree, hA] using
      dotted_weight (fun i => i.elim 0 (fun _ => 1)) r A 0 (hA.symm ▸ hr) (by decide) (by decide)
  · simpa [jetIndex, weightedTotalDegree, hA] using
      dotted_weight (fun i => i.elim 0 Fin.val) r A 1 (hA.symm ▸ hr) (by decide) (by decide)
  · intro z S hz
    have hzP : eval (polynomialPoint z S) P = 0 := by
      apply inclX_injective
      rw [map_zero, ← eval_map_point, hP, map_mul, hz, mul_zero]
    have hmap : dotted r A = MvPolynomial.map inclX (dotted (coefficientDerivative P) P) := by
      simp only [dotted, A, r, map_add, map_mul, map_X, pderiv_map, map_ofNat]
    rw [hmap, eval_map_point, eval_dotted P z S htopP, hzP, map_zero, map_zero]
end
end P3_6_4
end
section
namespace P3_6_4
noncomputable section
open K1 K1_13 K1_13_4_5
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
private theorem mixedWeight_pos {a : SeedVar →₀ ℕ} (ha : a ≠ 0) : 0 < mixedWeight a := by
  by_contra! h
  change 6819 * a none + 48914 * a.some.degree ≤ 0 at h
  have hn : a none = 0 := by omega
  have hd : a.some.degree = 0 := by omega
  have hs := (Finsupp.degree_eq_zero_iff _).mp hd
  apply ha
  ext i
  cases i with
  | none => simpa using hn
  | some i => simpa using DFunLike.congr_fun hs i
private theorem order_cancel_coeff (A B : GenericRow) (d : ℕ) (hA : A.coeff 0 ≠ 0)
    (hAB : ∀ a, mixedWeight a < d → (A * B).coeff a = 0) :
    ∀ a, mixedWeight a < d → B.coeff a = 0 := by
  classical
  suffices h : ∀ n a, mixedWeight a = n → n < d → B.coeff a = 0 by
    exact fun a ha => h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hd
    have hab := hAB a (ha.symm ▸ hd)
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single_of_mem (0, a) (by simp)] at hab
    · exact (mul_eq_zero.mp hab).resolve_left hA
    · intro b hb hbne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb₁ : b.1 ≠ 0 := by
        intro hz
        apply hbne
        exact Prod.ext hz (by simpa [hz] using hs)
      have hw := mixedWeight_add b.1 b.2
      rw [hs, ha] at hw
      have hpos := mixedWeight_pos hb₁
      rw [ih (mixedWeight b.2) (by omega) b.2 rfl (by omega), mul_zero]
private theorem translated_const (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) :
    (translate (atPoint z y) F).coeff 0 = MvPolynomial.eval (atPoint z y) F := by
  let e : GenericRow →+* GenericX := MvPolynomial.eval (fun _ => 0)
  have he : e.comp (K1_13_4.translate (atPoint z y)) = MvPolynomial.eval (atPoint z y) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [e, K1_13_4.translate]
    · intro i
      simp [e, K1_13_4.translate]
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero']
  exact DFunLike.congr_fun he F
private theorem mixedOrder_cancel (A B : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ)
    (hA : MvPolynomial.eval (atPoint z y) A ≠ 0) (h : MixedOrder (A * B) z y d) :
    MixedOrder B z y d := by
  intro a ha
  by_contra! hlt
  refine (MvPolynomial.mem_support_iff.mp ha) (order_cancel_coeff
    (translate (atPoint z y) A) (translate (atPoint z y) B) d ?_ ?_ a hlt)
  · rwa [translated_const]
  · intro b hb
    rw [← map_mul]
    by_contra hne
    exact (Nat.not_lt_of_ge (h b (MvPolynomial.mem_support_iff.mpr hne))) hb
theorem moving_lower (f : GenericRow)
    (hf : Irreducible f) (hb : 0 < jetTotal f) (ht : jetTotal f ≤ 17)
    (hu : 0 < seedDegree f) (htop : f.degreeOf (some 2) = 0) :
    ∃ q : Lower, q ≠ 0 ∧ q.totalDegree ≤ 2 * seedDegree f * jetTotal f ∧
      lowerIndex q ≤ (2 * jetIndex f + 1) * seedDegree f ∧
      ∀ (z : Geom) (S : (Polynomial Geom)),
        MvPolynomial.eval (atPoint (inclConst z) (trajectory S)) f = 0 →
        MvPolynomial.eval (trajectory S) q = 0 := by
  obtain ⟨g, hrel, hgu, hgb, hgj, htraj⟩ := moving_cutter f hf hb ht htop
  obtain ⟨htot, hind⟩ := K1_13_4_5_2.proof f g
  refine ⟨actualSeedResultant f g, actual_resultant_ne_zero hf hu hrel, ?_, ?_, fun z S hz =>
    actual_resultant_vanishes hu hz (htraj z S hz)⟩
  · calc
      _ ≤ seedDegree f * jetTotal f + seedDegree f * jetTotal f :=
        htot.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hgu) (Nat.mul_le_mul_left _ hgb))
      _ = _ := by ring
  · calc
      _ ≤ seedDegree f * jetIndex f + seedDegree f * (jetIndex f + 1) :=
        hind.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hgu) (Nat.mul_le_mul_left _ hgj))
      _ = _ := by ring
theorem total_prod {ι : Type*} (s : Finset ι) (q : ι → Lower)
    (hn : ∀ i ∈ s, q i ≠ 0) :
    (∏ i ∈ s, q i).totalDegree = ∑ i ∈ s, (q i).totalDegree := by
  simp only [← MvPolynomial.weightedTotalDegree_one]
  exact MvPolynomial.weightedTotalDegree_prod _ s q hn
theorem index_prod {ι : Type*} (s : Finset ι) (q : ι → Lower)
    (hn : ∀ i ∈ s, q i ≠ 0) :
    lowerIndex (∏ i ∈ s, q i) = ∑ i ∈ s, lowerIndex (q i) := by
  simp only [lowerIndex_eq_weighted]
  exact MvPolynomial.weightedTotalDegree_prod _ s q hn
theorem eval_prod_factor_ne_zero {ι : Type*} {s : Finset ι} {q : ι → Lower}
    {y : Fin 3 → GenericX} (hq : MvPolynomial.eval y (∏ i ∈ s, q i) ≠ 0)
    {i : ι} (hi : i ∈ s) : MvPolynomial.eval y (q i) ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using hq)) i hi
theorem eliminate_common (Γ : Finset K) (z : K → Geom) (S : K → (Polynomial Geom))
    (hzinj : Function.Injective z) {F G : GenericRow} (D : CommonPair F G)
    (hOrders : ∀ γ ∈ Γ, PairOrders F G (inclConst (z γ)) (trajectory (S γ))) :
      ∃ (book : Finset K) (Q : Lower), book.card ≤ 140000 ∧ Q ≠ 0 ∧
        Q.totalDegree ≤ 6245 ∧ lowerIndex Q ≤ 2022 ∧
        ∀ γ ∈ Γ, γ ∉ book → MvPolynomial.eval (trajectory (S γ)) Q = 0 ∨
          PairOrders D.left D.right (inclConst (z γ)) (trajectory (S γ)) := by
  classical
  have fix_ne (f : GenericRow) (hf : f ∈ D.fixed) : f ≠ 0 :=
    (D.fixed_kind f hf).1.ne_zero
  have mov_ne (f : GenericRow) (hf : f ∈ D.moving) : f ≠ 0 :=
    (D.moving_kind f hf).1.ne_zero
  have mov_total : (∑ f ∈ D.moving, jetTotal f) ≤ 17 := by
    simpa only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
      using D.moving_total
  have mov_index : (∑ f ∈ D.moving, jetIndex f) ≤ 5 := by
    simpa only [jetIndex, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
      using D.moving_index
  have mov_seed : (∑ f ∈ D.moving, seedDegree f) ≤ 180 := by
    simpa only [seedDegree, MvPolynomial.degreeOf_prod_eq _ _ mov_ne] using D.moving_seed
  have seed_le (f : GenericRow) (hf : f ∈ D.moving) : seedDegree f ≤ 180 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans mov_seed
  choose! q qn qt qi qe using
    (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  have exists_moving (f : GenericRow) (hf : f ∈ D.moving) :=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans mov_total)
      (D.moving_kind f hf).2.2.1 (D.moving_kind f hf).2.2.2
  choose! r rn rt ri re using exists_moving
  let P : Lower := ∏ f ∈ D.fixed, q f
  let R : Lower := ∏ f ∈ D.moving, r f
  have Pn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr qn
  have Rn : R ≠ 0 := Finset.prod_ne_zero_iff.mpr rn
  have Pt : P.totalDegree ≤ 125 := by
    change (∏ f ∈ D.fixed, q f).totalDegree ≤ 125
    rw [total_prod _ _ qn]
    calc
      _ = ∑ f ∈ D.fixed, jetTotal f := Finset.sum_congr rfl qt
      _ ≤ _ := by
        simpa only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne]
          using D.fixed_total
  have Pi : lowerIndex P ≤ 42 := by
    change lowerIndex (∏ f ∈ D.fixed, q f) ≤ 42
    rw [index_prod _ _ qn]
    calc
      _ = ∑ f ∈ D.fixed, jetIndex f := Finset.sum_congr rfl qi
      _ ≤ _ := by
        simpa only [jetIndex, MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne]
          using D.fixed_index
  have Rt : R.totalDegree ≤ 2 * 180 * 17 := by
    change (∏ f ∈ D.moving, r f).totalDegree ≤ 2 * 180 * 17
    rw [total_prod _ _ rn]
    calc
      _ ≤ ∑ f ∈ D.moving, (2 * 180) * jetTotal f :=
        Finset.sum_le_sum fun f hf => (rt f hf).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ mov_total
  have Ri : lowerIndex R ≤ (2 * 5 + 1) * 180 := by
    change lowerIndex (∏ f ∈ D.moving, r f) ≤ (2 * 5 + 1) * 180
    rw [index_prod _ _ rn]
    calc
      _ ≤ ∑ f ∈ D.moving, ((2 * 180) * jetIndex f + seedDegree f) := by
        apply Finset.sum_le_sum
        intro f hf
        refine (ri f hf).trans ?_
        rw [Nat.add_mul, one_mul, Nat.mul_right_comm 2]
        exact Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hh := Nat.mul_le_mul_left (2 * 180) mov_index
        omega
  let book := seedBook Γ z D.pure
  have hbook : book.card ≤ 140000 :=
    (count_seed_roots Γ z hzinj D.pure D.pure_ne).trans D.pure_degree
  refine ⟨book, P * R, hbook, mul_ne_zero Pn Rn, ?_, ?_, ?_⟩
  · simp only [← MvPolynomial.weightedTotalDegree_one] at Pt Rt ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pt Rt).trans (show 125 + 2 * 180 * 17 ≤ 6245 by decide)
  · simp only [lowerIndex_eq_weighted] at Pi Ri ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pi Ri).trans (show 42 + (2 * 5 + 1) * 180 ≤ 2022 by decide)
  · intro γ hγ hnot
    let a := inclConst (z γ)
    let y := trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ PairOrders D.left D.right a y
    by_cases hn : MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f : GenericRow) (hf : f ∈ D.fixed) :
        MvPolynomial.eval (atPoint a y) f ≠ 0 := by
      rw [qe f hf]
      exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f : GenericRow) (hf : f ∈ D.moving) :
        MvPolynomial.eval (atPoint a y) f ≠ 0 := by
      intro h0
      exact (eval_prod_factor_ne_zero (right_ne_zero_of_mul hn) hf) (re f hf _ _ h0)
    have hp : D.pure.eval a ≠ 0 := fun he => hnot (mem_seedBook.mpr ⟨hγ, he⟩)
    let A := pureSeed D.pure * (∏ f ∈ D.fixed, f ^ D.exponent f) *
      (∏ f ∈ D.moving, f ^ D.exponent f)
    have hA : MvPolynomial.eval (atPoint a y) A ≠ 0 := by
      simp only [A, map_mul, map_prod, map_pow, pure_eval]
      exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hmoving f hf))
    refine Or.inr ⟨mixedOrder_cancel A D.left a y _ hA ?_,
      mixedOrder_cancel A D.right a y _ hA ?_⟩
    · simpa only [A, ← D.left_eq] using (hOrders γ hγ).1
    · simpa only [A, ← D.right_eq] using (hOrders γ hγ).2
end
end P3_6_4
end
section
namespace P3_6_4
open Polynomial
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
theorem resultant_taylor_formal {R : Type*} [CommRing R]
    (F G : (Polynomial R)) (z : R) {m n : ℕ} (hF : F.natDegree ≤ m) (hG : G.natDegree ≤ n) :
    resultant (F.taylor z) (G.taylor z) m n = resultant F G m n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hF
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hG
  have expand (P Q : (Polynomial R)) :
      resultant P Q (P.natDegree + a) (Q.natDegree + b) =
        (-1) ^ ((Q.natDegree + b) * a) * Q.coeff (Q.natDegree + b) ^ a *
          (P.leadingCoeff ^ b * resultant P Q) := by
    rw [resultant_add_left_deg _ _ _ _ _ le_rfl,
      resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree]
  have coeff_preserved :
      (G.taylor z).coeff (G.natDegree + b) = G.coeff (G.natDegree + b) := by
    by_cases hb : b = 0
    · simp [hb]
    · have hlt : G.natDegree < G.natDegree + b := by omega
      rw [coeff_eq_zero_of_natDegree_lt hlt,
        coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor] using hlt)]
  have h := expand (F.taylor z) (G.taylor z)
  rw [resultant_taylor] at h
  simp only [natDegree_taylor, leadingCoeff_taylor, coeff_preserved] at h
  exact h.trans (expand F G).symm
private def weight (d i : ℕ) : ℕ := d - 6819 * i
private def power (w : ℕ) : ℕ := (48913 + w) / 48914
private theorem coefficient_bound {k : Type*} [CommRing k]
    (P : (Polynomial (Polynomial k))) (d e i j : ℕ) (hij : j ≤ i)
    (hP : ∀ i l : ℕ, 6819 * i + 48914 * l < d → (P.coeff i).coeff l = 0) :
    (Polynomial.X : (Polynomial k)) ^ power (weight (d + e) i - weight e j) ∣ P.coeff (i - j) := by
  have hweight : weight (d + e) i ≤ weight e j + weight d (i - j) := by
    unfold weight
    omega
  apply X_pow_dvd_iff.mpr
  intro l hl
  apply hP
  unfold power at hl
  have hsmall : 48914 * l < weight (d + e) i - weight e j := by omega
  unfold weight at hweight hsmall
  omega
private def columnWeight {m n : ℕ} (j : Fin (m + n)) : ℕ :=
  j.addCases (fun j : Fin m => weight firstOrder j) (fun j : Fin n => weight secondOrder j)
private theorem sylvester_entry {k : Type*} [CommRing k]
    (F G : (Polynomial (Polynomial k))) (m n : ℕ)
    (hF : ∀ i l : ℕ, 6819 * i + 48914 * l < firstOrder → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 6819 * i + 48914 * l < secondOrder → (G.coeff i).coeff l = 0)
    (i j : Fin (m + n)) :
    (Polynomial.X : (Polynomial k)) ^ power (weight (firstOrder + secondOrder) i - columnWeight j) ∣
      sylvester F G m n i j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, columnWeight, Set.mem_Icc]
    split_ifs with h
    · simpa only [add_comm secondOrder firstOrder] using
        coefficient_bound G secondOrder firstOrder i j h.1 hG
    · exact dvd_zero _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, columnWeight, Set.mem_Icc]
    split_ifs with h
    · exact coefficient_bound F firstOrder secondOrder i j h.1 hF
    · exact dvd_zero _
private theorem det_bound {k : Type*} [CommRing k] {N D : ℕ}
    (M : Matrix (Fin N) (Fin N) (Polynomial k)) (row col : Fin N → ℕ)
    (hM : ∀ i j, (Polynomial.X : (Polynomial k)) ^ power (row i - col j) ∣ M i j)
    (hbudget : (∑ j, col j) + 48914 * D ≤ (∑ i, row i) + 48913) :
    (Polynomial.X : (Polynomial k)) ^ D ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  let a : Fin N → ℕ := fun j => power (row (σ j) - col j)
  have hprod : (Polynomial.X : (Polynomial k)) ^ (∑ j, a j) ∣ ∏ j, M (σ j) j := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => hM (σ j) j)
  have hsum : (∑ i, row i) ≤ (∑ j, col j) + 48914 * (∑ j, a j) := by
    rw [← Equiv.sum_comp σ row, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp only [a, power]
    omega
  have hD : D ≤ ∑ j, a j := by omega
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hD).trans hprod) _
private theorem sum_weight {d t N : ℕ} (ht : t ≤ N) (hend : d ≤ 6819 * t)
    (hbefore : ∀ i < t, 6819 * i ≤ d) :
    (∑ i : Fin N, weight d i) = t * d - 6819 * (t * (t - 1) / 2) := by
  rw [Fin.sum_univ_eq_sum_range]
  have htrim : (∑ i ∈ Finset.range t, weight d i) = ∑ i ∈ Finset.range N, weight d i := by
    apply Finset.sum_subset (Finset.range_mono ht)
    intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    unfold weight
    omega
  rw [← htrim]
  have hsum : (∑ i ∈ Finset.range t, weight d i) + 6819 * (∑ i ∈ Finset.range t, i) =
      t * d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ Finset.range t, d := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := hbefore i (Finset.mem_range.mp hi)
        unfold weight
        omega
      _ = _ := by simp [Nat.mul_comm]
  rw [Finset.sum_range_id] at hsum
  omega
private theorem benchmark_budget :
    (∑ j : Fin (70000 + 70000), columnWeight (m := 70000) (n := 70000) j) + 48914 * 69360 ≤
      (∑ i : Fin (70000 + 70000), weight (firstOrder + secondOrder) i) + 48913 := by
  have hF : (∑ i : Fin 70000, weight firstOrder i) = 0xaea36c7d := by
    rw [sum_weight (t := 927) (by decide) (by decide)
      (by intro i hi; simp only [firstOrder]; omega)]
    decide
  have hG : (∑ i : Fin 70000, weight secondOrder i) = 0x3ab5c196 := by
    rw [sum_weight (t := 537) (by decide) (by decide)
      (by intro i hi; simp only [secondOrder]; omega)]
    decide
  have hFG : (∑ i : Fin (70000 + 70000), weight (firstOrder + secondOrder) i) =
      0x1b390b664 := by
    rw [sum_weight (t := 1464) (by decide) (by decide)
      (by intro i hi; simp only [firstOrder, secondOrder]; omega)]
    decide
  rw [Fin.sum_univ_add, hFG]
  simp only [columnWeight, Fin.addCases_left, Fin.addCases_right, hF, hG]
  decide
private theorem resultant_bound
    (F G : (Polynomial (Polynomial GenericX))) (z : GenericX) {m n D : ℕ} (hF : F.natDegree ≤ m) (hG : G.natDegree ≤ n)
    (hFO : ∀ i l : ℕ, 6819 * i + 48914 * l < firstOrder →
      ((F.taylor (C z)).coeff i).coeff l = 0)
    (hGO : ∀ i l : ℕ, 6819 * i + 48914 * l < secondOrder →
      ((G.taylor (C z)).coeff i).coeff l = 0)
    (hbudget : (∑ j : Fin (m + n), columnWeight (m := m) (n := n) j) + 48914 * D ≤
      (∑ i : Fin (m + n), weight (firstOrder + secondOrder) i) + 48913) :
    (Polynomial.X : (Polynomial GenericX)) ^ D ∣ resultant F G m n := by
  rw [← resultant_taylor_formal F G (C z) hF hG]
  unfold resultant
  exact det_bound
    (sylvester (F.taylor (C z)) (G.taylor (C z)) m n)
    (fun i => weight (firstOrder + secondOrder) i)
    (columnWeight (m := m) (n := n))
    (sylvester_entry _ _ m n hFO hGO) hbudget
theorem line_resultant_order (F G : (Polynomial (Polynomial GenericX))) (z : GenericX)
    (hF : F.natDegree ≤ 70000) (hG : G.natDegree ≤ 70000)
    (hFO : ∀ i j, 6819 * i + 48914 * j < firstOrder →
      ((F.taylor (Polynomial.C z)).coeff i).coeff j = 0)
    (hGO : ∀ i j, 6819 * i + 48914 * j < secondOrder →
      ((G.taylor (Polynomial.C z)).coeff i).coeff j = 0) :
    (Polynomial.X : (Polynomial GenericX)) ^ 69360 ∣ Polynomial.resultant F G 70000 70000 := by
  exact resultant_bound F G z (m := 70000) (n := 70000) (D := 69360)
    hF hG hFO hGO benchmark_budget
end P3_6_4
end
section
namespace P3_6_4
noncomputable section
open K1_13 Polynomial
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open scoped BigOperators
set_option maxRecDepth 4000
private def ray (v : Fin 3 → GenericX) : Lower →+* (Polynomial GenericX) :=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)
private theorem ray_monomial (v : Fin 3 → GenericX) (a : Fin 3 →₀ ℕ) (c : GenericX) :
    ray v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)) := by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [ray, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial, mul_pow,
    Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, ← mul_assoc]
  simp only [map_mul, map_prod, map_pow]
private theorem ray_coeff (v : Fin 3 → GenericX) (Q : Lower) (j : ℕ) :
    (ray v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray_monomial, coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h : a.degree = j
    · simp [h]
    · simp [h, Ne.symm h]
  | add Q R hQ hR =>
    rw [map_add, coeff_add, hQ, hR, map_add, map_add]
private theorem line_translation (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX) :
    ((asSeedPoly F).map ((ray v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (ray v) := by
  let e := (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left := (compRingHom (Polynomial.X + C (C z))).comp ((mapRingHom ((ray v).comp (K1_13_4.translate y))).comp e)
  let right := (mapRingHom (ray v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [left, right, e, K1_13_4.translate, ray]
    · intro i
      cases i <;>
        simp [left, right, e, K1_13_4.translate, ray, atPoint]
  exact DFunLike.congr_fun he F
private theorem line_order (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX)
    (d : ℕ) (hF : MixedOrder F z y d) :
    ∀ i j, 6819 * i + 48914 * j < d →
      ((((asSeedPoly F).map ((ray v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0 := by
  intro i j h
  change ((((asSeedPoly F).map ((ray v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translation, coeff_map, ray_coeff]
  suffices hc : MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc, map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem : a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support := by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]
    exact ha
  have hb := hF _ hmem
  have hweight : mixedWeight (a.optionElim i) = 6819 * i + 48914 * j := by
    change 6819 * a.optionElim i none + 48914 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none, Finsupp.some_optionElim, hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h
private theorem order_of_rays (Q : Lower) (y : Fin 3 → GenericX) (d : ℕ)
    (h : ∀ v, Polynomial.X ^ d ∣ ray v (K1_13_4.translate y Q)) :
    LowerOrder Q y d := by
  let _ : Infinite GenericX := Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm : MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, ← ray_coeff]
    exact (X_pow_dvd_iff (n := d) (f := ray v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc := congrArg (fun P : Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc
private theorem line_resultant (F G : GenericRow) (y v : Fin 3 → GenericX) :
    resultant ((asSeedPoly F).map ((ray v).comp (K1_13_4.translate y)))
      ((asSeedPoly G).map ((ray v).comp (K1_13_4.translate y))) 70000 70000 =
        ray v (K1_13_4.translate y (seedResultant F G)) := by
  unfold seedResultant
  rw [resultant_map_map, RingHom.comp_apply]
theorem resultant_order (F G : GenericRow) (z : GenericX)
    (y : Fin 3 → GenericX) (hF : (asSeedPoly F).natDegree ≤ 70000)
    (hG : (asSeedPoly G).natDegree ≤ 70000) (h : PairOrders F G z y) :
    LowerOrder (seedResultant F G) y 69360 := by
  apply order_of_rays
  intro v
  rw [← line_resultant F G y v]
  exact line_resultant_order _ _ z (natDegree_map_le.trans hF) (natDegree_map_le.trans hG)
    (line_order F z y v _ h.1) (line_order G z y v _ h.2)
end
end P3_6_4
end
section
namespace P3_6_4
noncomputable section
open K1 K1_13
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open P0_9_4 (clear_denominators)
open scoped Polynomial BigOperators
private theorem inclX_injective : Function.Injective inclX :=
  IsFractionRing.injective (Polynomial Geom) GenericX
theorem eval_cleared {Q : Row 3} {R : Lower} {d : (Polynomial Geom)}
    (hQ : MvPolynomial.map inclX Q = MvPolynomial.C (inclX d) * R) (S : (Polynomial Geom))
    (hR : MvPolynomial.eval (trajectory S) R = 0) : atJet Q S = 0 := by
  have hcomm : inclX (atJet Q S) =
      MvPolynomial.eval (trajectory S) (MvPolynomial.map inclX Q) := by
    rw [atJet, MvPolynomial.eval_map]
    exact MvPolynomial.eval₂_comp inclX (jet S) Q
  apply inclX_injective
  rw [map_zero, hcomm, hQ, map_mul, hR, mul_zero]
private theorem map_shift (Q : Row 3) (S : (Polynomial Geom)) :
    MvPolynomial.map inclX (shiftJet Q S) =
      K1_13_4.translate (trajectory S) (MvPolynomial.map inclX Q) := by
  have hc : (MvPolynomial.map (σ := Fin 3) inclX).comp MvPolynomial.C =
      MvPolynomial.C.comp inclX := by
    apply RingHom.ext
    intro x
    simp
  unfold K1_13.shiftJet
  rw [MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (trajectory S i)) (MvPolynomial.map inclX Q)
  rw [MvPolynomial.eval₂_map, hc]
  congr 1
  funext i
  simp [trajectory]
theorem order_cleared {Q : Row 3} {R : Lower} {d : (Polynomial Geom)}
    (hQ : MvPolynomial.map inclX Q = MvPolynomial.C (inclX d) * R)
    (S : (Polynomial Geom)) {m : ℕ} (hR : LowerOrder R (trajectory S) m) : OrderAt Q S m := by
  have hs : MvPolynomial.map inclX (shiftJet Q S) =
      MvPolynomial.C (inclX d) * K1_13_4.translate (trajectory S) R := by
    rw [map_shift, hQ, map_mul, K1_13_4.translate, MvPolynomial.eval₂Hom_C]
  intro a ha
  apply hR
  have hcoeff := congrArg (fun P : Lower => P.coeff a) hs
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at hcoeff
  rw [MvPolynomial.mem_support_iff] at ha ⊢
  intro hz
  rw [hz, mul_zero] at hcoeff
  exact ha (inclX_injective (hcoeff.trans (map_zero _).symm))
end
end P3_6_4
end
section
namespace P3_6_4_2
noncomputable section
open K1_13_4 hiding CommonPair
open K1_13_4_4 (FactorsFor factorProduct)
open P3_6_4 (CommonPair)
open scoped Polynomial BigOperators
open K1_13_4_4 (pureEval pureEval_section pure_degree_le caps_of_dvd)
end
end P3_6_4_2
end

end Merged_GoldBranch6N4

-- merged module UpperBranch5
section Merged_UpperBranch5
set_option Elab.async false
set_option autoImplicit true
section
namespace P1_7_5
open K1_14 (Shape slots shapeSum)
def kept (U v g r : ℕ) : ℕ :=
  if r ≤ g then slots U (r*v) else 0
end P1_7_5
end
section
namespace P1_7_5
noncomputable section
open Polynomial Finset MvPolynomial
open K1_14 (FX Jet Equation Shape SeedBound shapeSum slots triangle)
open K1_14_3 (RowCaps)
open K1_14_4 (gradeWidth seedDegree seedDegree_le_iff seedDegree_mul seedDegree_pow)
open K1_14_4 (flatten)
open K1_14_4 (gradeMap mem_filtered finrank_le_grades)
open K1_14_4 (shapeSum_swap)
end
end P1_7_5
end
section
namespace P1_7_5
open Finset
open K1_14 (Shape shapeSum slots triangle)
open P1 (agreement)
open K1_14_4 (slots_antitone sum_slot_drops sum_interval power_threshold)
theorem position_sum (top step t j U v g : ℕ) (hj : j ≤ t) (hs : 0 < step) :
    (∑ W ∈ range top, if t ≤ W+j then
      kept U v g (1+(top-1-W)/step-j) else 0) +
    ((∑ a ∈ range g, (slots U (a*v) - slots U ((a+1)*v)) * (top+j-t-step*(j+a))) +
      slots U (g*v) * (top+j-t-step*(j+g))) =
    triangle U * (top+j-t) := by
  let A := kept U v g
  let L W := 1+(top-1-W)/step-j
  have hmono : Antitone A := by
    intro a b hab
    by_cases hb : b ≤ g
    · simpa only [A, kept, ite_eq_left hb, ite_eq_left (hab.trans hb)] using
        slots_antitone U (Nat.mul_le_mul_right v hab)
    · simp [A, kept, hb]
  have hmin (l : ℕ) : A (min (g+1) l) = A l := by
    by_cases hl : l ≤ g+1
    · rw [min_eq_right hl]
    · rw [min_eq_left (by omega)]
      simp [A, kept, show ¬ g+1 ≤ g by omega, show ¬ l ≤ g by omega]
  have hsplit :
      (∑ a ∈ range (g+1), (A a - A (a+1)) * (top+j-t-step*(j+a))) =
        (∑ a ∈ range g, (slots U (a*v) - slots U ((a+1)*v)) * (top+j-t-step*(j+a))) +
        slots U (g*v) * (top+j-t-step*(j+g)) := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro a ha
      simp [A, kept, (mem_range.mp ha).le, Nat.succ_le_of_lt (mem_range.mp ha)]
    · simp [A, kept, show ¬ g+1 ≤ g by omega]
  rw [← hsplit]
  change (∑ W ∈ range top, if t ≤ W+j then A (L W) else 0) + _ = _
  have hzero : A 0 = triangle U := by simp [A, kept, slots]
  rw [← hzero]
  simp_rw [← sum_interval top j t _ _ hj]
  rw [sum_comm (s := range (g+1)), ← sum_add_distrib]
  have hbase := sum_interval top j t 0 (A 0) hj
  rw [Nat.sub_zero] at hbase
  rw [← hbase]
  apply sum_congr rfl
  intro W hW
  have hWt := mem_range.mp hW
  by_cases h : t ≤ W+j
  · simp only [h, true_and, Nat.add_zero, hWt, ite_true]
    have hsum := sum_slot_drops A hmono (g+1) (L W)
    rw [hmin, add_comm] at hsum
    rw [← hsum]
    congr 1
    apply sum_congr rfl
    intro a _
    simp only [show a < L W ↔ W+step*(j+a) < top from power_threshold _ _ _ _ _ hWt hs]
  · simp [h]
end P1_7_5
end

end Merged_UpperBranch5

end Merged_UpperBranch5

-- merged module GoldBranch6N8
section Merged_GoldBranch6N8
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_6_2
noncomputable section
open K1_13 Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open K1_13_2 (SourcePolynomial SourceExponent Local topWeight toRow)
open P3 (I K node)
open MvPolynomial (mem_support_iff)
open P0_9_2 (weight_eq_sum pointContact)
def SourceEligible (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 4012 ∧
  e.weight jetDerivativeWeight ≤ 1650 ∧
  e.weight topWeight ≤ 550 ∧
  e.weight (differentialWeight 133344) ≤ 3000 * 179983 - 1
def sourceExponents : Set SourceExponent := { e | SourceEligible e }
theorem sourceExponents_finite : sourceExponents.Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) 133344)
    ?_ (3000 * 179983 - 1)).subset (fun e he => he.2.2.2)
  intro v
  cases v with
  | none => decide
  | some j =>
    exact (differentialWeight_some_pos_of_order_lt_degree (by decide : 3 < 133344) j).ne'
def SourceSpace : Submodule Geom SourcePolynomial :=
  MvPolynomial.restrictSupport Geom sourceExponents
instance : Module.Finite Geom SourceSpace :=
  MvPolynomial.restrictSupport_finite sourceExponents_finite
end
end P3_6_2
end
section
namespace P3_6_2
noncomputable section
open K1_13 PolynomialDifferential ReedSolomon.HiddenDerivative
open K1_13_2 (SourceExponent Local toRow)
open P3 (I K node)
open scoped BigOperators
open P0_9_2 (high_monomial_vanishes map_independent_family)
end
end P3_6_2
end
section
namespace P3_6_3
noncomputable section
open P3 (I K)
open P3_6 (TrueWeightLE primaryBox  )
open K1_13 (Row InBox shape Contact)
def BankRow (w : I → K) (T : ℕ) (P : Row 4) : Prop :=
  InBox (shape P) primaryBox ∧ TrueWeightLE P T ∧ Contact w P
end
end P3_6_3
end
section
namespace P3_6_3_3
noncomputable section
open Polynomial
open P3 (I K node)
open P3_6 (TrueWeightLE physicalDegree )
open P3_6_3 (BankRow)
open K1_13 (Geom embed Row InBox shape indexDegree Contact atJet)
open K1_13_3 (Symbol symbolAt)
open P0_9_3 (jetEval jetEval_apply dvd_smul_poly coefficientArray symbolLinear linearFactor linearFactor_ne linearFactor_degree divide_specialization support_linear_mul)
open scoped BigOperators
set_option maxRecDepth 1024
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
private abbrev Exponent := Fin 4 →₀ ℕ
private def jetWeight (m : Exponent) : ℕ :=
  m.sum (fun i a => (physicalDegree - i.val) * a)
private theorem bankRow_iff {w : I → K} {T : ℕ} {P : Row 4} :
    BankRow w T P ↔
      (∀ m ∈ P.support, m.sum (fun _ a => a) ≤ 4012 ∧
        m.sum (fun i a => i.val * a) ≤ 1650 ∧ m 3 ≤ 550 ∧
        (P.coeff m).natDegree + jetWeight m ≤ T) ∧ Contact w P := by
  simp only [BankRow, InBox, shape, indexDegree, MvPolynomial.totalDegree,
    MvPolynomial.degreeOf_le_iff, Finset.sup_le_iff, TrueWeightLE]
  constructor
  · rintro ⟨⟨hb, hj, ht⟩, hT, hc⟩
    exact ⟨fun m hm => ⟨hb m hm, hj m hm, ht m hm, hT m hm⟩, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨⟨fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2.1⟩,
      fun m hm => (h m hm).2.2.2, hc⟩
private def bank (w : I → K) (T : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | BankRow w T P}
  zero_mem' := by
    apply bankRow_iff.mpr
    simp [Contact, atJet]
  add_mem' {P Q} hP hQ := by
    obtain ⟨hP, hp⟩ := bankRow_iff.mp hP
    obtain ⟨hQ, hq⟩ := bankRow_iff.mp hQ
    apply bankRow_iff.mpr
    constructor
    · intro m hm
      have hor := Finset.mem_union.mp (MvPolynomial.support_add hm)
      have bounds :
          m.sum (fun _ a => a) ≤ 4012 ∧ m.sum (fun i a => i.val * a) ≤ 1650 ∧
            m 3 ≤ 550 ∧ jetWeight m ≤ T := by
        rcases hor with h | h
        · obtain ⟨hb, hj, ht, hw⟩ := hP m h
          exact ⟨hb, hj, ht, by omega⟩
        · obtain ⟨hb, hj, ht, hw⟩ := hQ m h
          exact ⟨hb, hj, ht, by omega⟩
      obtain ⟨hb, hj, ht, hw⟩ := bounds
      refine ⟨hb, hj, ht, ?_⟩
      have hsum : ((P + Q).coeff m).natDegree ≤
          max (P.coeff m).natDegree (Q.coeff m).natDegree := by
        change ((P.coeff m) + (Q.coeff m)).natDegree ≤ _
        exact natDegree_add_le _ _
      have hdegree (R : Row 4) (hR : m ∈ R.support → (R.coeff m).natDegree + jetWeight m ≤ T) :
          (R.coeff m).natDegree ≤ T - jetWeight m := by
        by_cases h : m ∈ R.support
        · have := hR h
          omega
        · have hz : R.coeff m = 0 := by
            by_contra hnz
            exact h (MvPolynomial.mem_support_iff.mpr hnz)
          rw [hz, natDegree_zero]
          exact Nat.zero_le _
      have hp' := hdegree P (fun h => (hP m h).2.2.2)
      have hq' := hdegree Q (fun h => (hQ m h).2.2.2)
      have := hsum.trans (max_le hp' hq')
      omega
    · intro i S hS
      rw [← jetEval_apply, map_add, jetEval_apply, jetEval_apply]
      exact dvd_add (hp i S hS) (hq i S hS)
  smul_mem' c P hP := by
    obtain ⟨hP, hp⟩ := bankRow_iff.mp hP
    apply bankRow_iff.mpr
    constructor
    · intro m hm
      obtain ⟨hb, hj, ht, hw⟩ := hP m (MvPolynomial.support_smul hm)
      refine ⟨hb, hj, ht, ?_⟩
      rw [MvPolynomial.coeff_smul]
      exact (Nat.add_le_add_right (natDegree_smul_le c (P.coeff m)) _).trans hw
    · intro i S hS
      have h : jetEval S (c • P) = c • jetEval S P := (jetEval S).map_smul c P
      rw [jetEval_apply, jetEval_apply] at h
      rw [h]
      exact dvd_smul_poly _ _ c (hp i S hS)
private instance finiteBank (w : I → K) (T : ℕ) : Module.Finite Geom (bank w T) := by
  classical
  let f : bank w T →ₗ[Geom] (((Fin 4 → Fin 4013) × Fin (T + 1)) → Geom) :=
    (coefficientArray T).comp (bank w T).subtype
  have hzero (Q : bank w T) (hQ : f Q = 0) : Q = 0 := by
    obtain ⟨P, hP⟩ := Q
    change BankRow w T P at hP
    apply Subtype.ext
    change P = 0
    apply MvPolynomial.ext
    intro m
    change _ = 0
    by_contra hnz
    have hm := MvPolynomial.mem_support_iff.mpr hnz
    have hT : (P.coeff m).natDegree ≤ T := (Nat.le_add_right _ _).trans (hP.2.1 m hm)
    let u : Fin 4 → Fin 4013 := fun i => ⟨m i, Nat.lt_succ_of_le <|
      (MvPolynomial.le_degreeOf_of_mem_support i hm).trans <|
        (P.degreeOf_le_totalDegree i).trans hP.1.1⟩
    apply hnz
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < T + 1
    · have hval := congrFun hQ (u, ⟨k, hk⟩)
      change (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (u i).val))).coeff k = 0 at hval
      have heq : Finsupp.equivFunOnFinite.symm (fun i => (u i).val) = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rwa [heq] at hval
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  apply Module.Finite.of_injective f
  intro P Q h
  apply sub_eq_zero.mp
  have hz := f.map_sub P Q
  rw [h, sub_self] at hz
  exact hzero (P - Q) hz
end
end P3_6_3_3
end
section
namespace P3_6_8
open K1_13 (Shape)
open K1_13_8_2 (Threshold orderFor)
abbrev oneReserve : ℕ := 0x572a200a42ce14
abbrev twoReserve : ℕ := 0xf915c8e214a19b
abbrev twoOrder : ℕ := 72
def emptyThresholds : List Threshold :=
  [⟨107, 46, 56⟩, ⟨14, 41, 53⟩, ⟨61, 31, 52⟩, ⟨8, 13, 32⟩,
    ⟨9, 7, 9⟩, ⟨22, 4, 8⟩, ⟨3, 7, 4⟩, ⟨4, 10, 22⟩,
    ⟨10, 28, 48⟩]
def emptyOrder (a : Shape) : ℕ := orderFor a.b a.j emptyThresholds
end P3_6_8
end
section
namespace P3_6_8
open K1_13 (Shape Fits InBox FatEligible remaining)
open K1_13_8 (Valid zeroShape  zeroMass availableMass layerTerm layerCount)
open K1_13_8_2 (orderFor)
open P0_9_8 (oneStart twoStart oneOrder indexBudget symbol_count availableMass_anti_prefix
  orderFor_select orderFor_mono  )
open P3_6 (factorCap)
open scoped BigOperators
def shapeSum {ι : Type*} (a : ι → Shape) (s : Finset ι) : Shape :=
  ⟨∑ i ∈ s, (a i).b, ∑ i ∈ s, (a i).j, ∑ i ∈ s, (a i).t⟩
theorem shapeSum_empty {ι : Type*} (a : ι → Shape) :
    shapeSum a ∅ = zeroShape := by simp [shapeSum, zeroShape]
theorem shapeSum_insert {ι : Type*} [DecidableEq ι] (a : ι → Shape)
    {i : ι} {s : Finset ι} (hi : i ∉ s) :
    shapeSum a (insert i s) = (shapeSum a s).plus (a i) := by
  simp [shapeSum, Shape.plus, Finset.sum_insert hi, Nat.add_comm]
theorem shapeSum_union {ι : Type*} [DecidableEq ι] (a : ι → Shape)
    {s t : Finset ι} (h : Disjoint s t) :
    shapeSum a (s ∪ t) = (shapeSum a s).plus (shapeSum a t) := by
  simp [shapeSum, Shape.plus, Finset.sum_union h]
theorem shapeSum_mono {ι : Type*} (a : ι → Shape) {s t : Finset ι}
    (h : s ⊆ t) : InBox (shapeSum a s) (shapeSum a t) :=
  ⟨Finset.sum_le_sum_of_subset h, Finset.sum_le_sum_of_subset h, Finset.sum_le_sum_of_subset h⟩
theorem inBox_trans {a b c : Shape} (hab : InBox a b) (hbc : InBox b c) :
    InBox a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩
theorem inBox_shapeSum {ι : Type*} (a : ι → Shape) {i : ι} {s : Finset ι}
    (hi : i ∈ s) : InBox (a i) (shapeSum a s) :=
  ⟨Finset.single_le_sum (f := fun i => (a i).b) (fun _ _ => Nat.zero_le _) hi,
    Finset.single_le_sum (f := fun i => (a i).j) (fun _ _ => Nat.zero_le _) hi,
    Finset.single_le_sum (f := fun i => (a i).t) (fun _ _ => Nat.zero_le _) hi⟩
theorem shapeSum_valid_or_empty {ι : Type*} {a : ι → Shape}
    (ha : ∀ i, Valid (a i)) (s : Finset ι) :
    s = ∅ ∨ Valid (shapeSum a s) := by
  by_cases he : s.Nonempty
  · obtain ⟨i, hi⟩ := he
    refine Or.inr ⟨(ha i).1.trans (inBox_shapeSum a hi).2.2, ?_, ?_⟩
    · change 3 * (∑ i ∈ s, (a i).t) ≤ ∑ i ∈ s, (a i).j
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (ha i).2.1
    · change (∑ i ∈ s, (a i).j) ≤ 3 * ∑ i ∈ s, (a i).b
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (ha i).2.2
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp he)
theorem spend_le {ι : Type*} [DecidableEq ι] [Fintype ι] {l : ι → ℕ}
    (f : ι → ℕ) {z s : Finset ι} {q d L : ℕ}
    (hz : ∀ i ∈ z, l i = 0) (hs : ∀ i ∈ s, l i ≤ L) (hdisj : Disjoint z s)
    (hq : q ≤ ∑ i ∈ z, f i) :
    d * q + (d - L) * (∑ i ∈ s, f i) ≤ ∑ i, (d - l i) * f i := by
  calc
    _ ≤ d * (∑ i ∈ z, f i) + (d - L) * (∑ i ∈ s, f i) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _
    _ = (∑ i ∈ z, d * f i) + ∑ i ∈ s, (d - L) * f i := by
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (∑ i ∈ z, (d - l i) * f i) + ∑ i ∈ s, (d - l i) * f i := by
      apply Nat.add_le_add
      · exact Finset.sum_le_sum fun i hi => by rw [hz i hi, Nat.sub_zero]
      · exact Finset.sum_le_sum fun i hi =>
          Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (hs i hi) _)
    _ = ∑ i ∈ z ∪ s, (d - l i) * f i := (Finset.sum_union hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
end P3_6_8
end
section
namespace P3_6_8_1
open K1_13_8 (fastRemaining zeroMass)
open scoped BigOperators
def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n
theorem sumBelow_eq (f : ℕ → ℕ) (n : ℕ) :
    sumBelow f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih => rw [sumBelow, Finset.sum_range_succ, ih]
theorem sumBelow_add (f : ℕ → ℕ) (m n : ℕ) :
    sumBelow f (m + n) = sumBelow f m + sumBelow (fun k => f (m + k)) n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    change sumBelow f (m + n) + f (m + n) =
      sumBelow f m + (sumBelow (fun k => f (m + k)) n + f (m + n))
    rw [ih, Nat.add_assoc]
def term (b j k : ℕ) : ℕ :=
  fastRemaining ((k + 1) * b) ((k + 1) * j)
theorem mass_eq {b j m : ℕ} (hm : m ≤ 1650 / j)
    (hb : 4012 < (m + 1) * b ∨ m = 1650 / j) :
    zeroMass b j = sumBelow (term b j) m := by
  unfold zeroMass
  rw [sumBelow_eq]
  rcases hb with hb | h
  · apply K1_13_8.sum_range_truncate _ hm
    intro k hk
    have h := hb.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_succ hk))
    simp [term, fastRemaining, Nat.not_le_of_gt h]
  · rw [h] <;> rfl
theorem extend {f : ℕ → ℕ} {m n N x y total : ℕ}
    (hleft : sumBelow f m = x)
    (hright : sumBelow (fun k => f (m + k)) n = y)
    (hlen : m + n = N) (hvalue : x + y = total) :
    sumBelow f N = total := by
  rw [← hlen, sumBelow_add, hleft, hright, hvalue]
local notation "row!" h "," len "," nxt "," v "," z =>
  extend (n := len) (N := nxt) (y := v) (total := z) h rfl rfl rfl
end P3_6_8_1
end
section
namespace P3_6_8_2
open K1_13 (Shape chart ceilDiv mixed32)
open K1_13_8 (Valid)
open K1_13_8_4 (TotalLE IndexFits mixed_mono_total)
open P3_6 (fatPrice linearChart taylorLength physicalDegree incidenceGap
  resultantBox commonBox fatOrder divisorOrder isolatedOrder)
open P3_6_8 ( oneReserve twoReserve)
private def fatChart (x : Shape) : Shape :=
  if x.t = 1 then linearChart x.chamber else chart (taylorLength + 4) x.chamber
private abbrev divisorBox : Shape :=
  ⟨commonBox.b + resultantBox.b / divisorOrder, commonBox.j + resultantBox.j / divisorOrder, 0⟩
private theorem shape_eq {x y : Shape}
    (hb : x.b = y.b) (hj : x.j = y.j) (ht : x.t = y.t) : x = y := by
  cases x
  cases y
  simp_all
local notation "shape!" => shape_eq (by decide) (by decide) (by decide)
private theorem divisorBox_eq : divisorBox = ⟨22994,7683,0⟩ := shape!
private def divisorCut (h : Shape) : Shape :=
  ⟨max (max h.b divisorBox.b) (max h.j (divisorBox.j + 1)),
    max h.j (divisorBox.j + 1), max 1 h.t⟩
private def divisorFee (p h : Shape) (md mp : ℕ) : ℕ :=
  ceilDiv (P3.t * md) (32 * incidenceGap) + ceilDiv mp 32 +
    20 * p.b * h.b ^ 2 + 5 * physicalDegree * p.b * h.b + 1
private def singularFee (x : Shape) (ms : ℕ) : ℕ :=
  if 1 < x.t then ceilDiv (4 * x.t * ms) 32 + x.t * x.b ^ 2 + 1 else 0
private def curveFee (mc mq : ℕ) : ℕ :=
  let length := (fatOrder - isolatedOrder + 1) * (fatOrder - divisorOrder + 2 - isolatedOrder)
  ceilDiv (P3.t * mc + incidenceGap * mq) (32 * incidenceGap * length)
private def isolatedFee : ℕ :=
  ceilDiv (3 * resultantBox.j ^ 2 * (2 * resultantBox.b - resultantBox.j))
    (4 * fatOrder * (fatOrder - divisorOrder + 1) * isolatedOrder)
private theorem fatPrice_expand (x : Shape) :
    fatPrice x =
      divisorFee x.chamber (fatChart x)
        (mixed32 x.chamber divisorBox (divisorCut (fatChart x)) (fatChart x))
        (mixed32 x.chamber divisorBox (divisorCut (fatChart x)) x.chamber) +
      singularFee x (mixed32 x.chamber x.chamber (fatChart x) (fatChart x)) +
      curveFee (mixed32 x.chamber resultantBox resultantBox (fatChart x))
        (mixed32 x.chamber resultantBox resultantBox x.chamber) + isolatedFee := rfl
private def fromSlack (p : Shape) : Shape :=
  ⟨p.b + p.j + 3 * p.t, p.j + 3 * p.t, p.t⟩
private def degreeCoeff (p q r : Shape) : ℕ :=
  16 * (p.j * q.j * r.t + p.j * q.t * r.j + p.t * q.j * r.j) +
  48 * (p.j * q.t * r.t + p.t * q.j * r.t + p.t * q.t * r.j) + 144 * p.t * q.t * r.t
private def degreePart (p q r s : Shape) : ℕ :=
  p.b * degreeCoeff q r s + q.b * degreeCoeff p r s +
  r.b * degreeCoeff p q s + s.b * degreeCoeff p q r
private def indexPart (p q r s : Shape) : ℕ :=
  24 * (p.j * q.j * r.j * s.t + p.j * q.j * r.t * s.j +
    p.j * q.t * r.j * s.j + p.t * q.j * r.j * s.j) +
  104 * (p.j * q.j * r.t * s.t + (p.j * q.t + p.t * q.j) * (r.j * s.t + r.t * s.j) +
    p.t * q.t * r.j * s.j) +
  312 * ((p.j * q.t + p.t * q.j) * r.t * s.t + p.t * q.t * (r.j * s.t + r.t * s.j)) +
  936 * p.t * q.t * r.t * s.t
set_option maxHeartbeats 2000000 in
private theorem mixed_from_parts (p q r s : Shape) (d i : ℕ)
    (hd : degreePart p q r s = d) (hi : indexPart p q r s = i) :
    mixed32 (fromSlack p) (fromSlack q) (fromSlack r) (fromSlack s) = d + i := by
  have h :
      K1_13.difference (K1_13.difference (K1_13.difference
        (K1_13.difference K1_13.volume32 (fromSlack p)) (fromSlack q)) (fromSlack r))
        (fromSlack s) ⟨0,0,0⟩ = (↑(degreePart p q r s + indexPart p q r s) : ℤ) := by
    simp only [K1_13.difference, K1_13.volume32, Shape.plus, fromSlack,
      degreePart, degreeCoeff, indexPart, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat]
    ring
  unfold mixed32
  rw [h, Int.toNat_natCast, hd, hi]
private abbrev divisorSlack : Shape := ⟨15311,7683,0⟩
private abbrev resultantSlack : Shape := ⟨0x2596a670,0x13315480,0⟩
private theorem isolated_value : isolatedFee = 0x4a9107dde10a := by decide
private theorem fee_of_parts {x h : Shape} {md mp mc mq divs singular curves cap : ℕ}
    (hx : x.chamber = x) (hh : fatChart x = h) (hc : divisorCut h = h)
    (hd : mixed32 x ⟨22994,7683,0⟩ h h = md)
    (hp : mixed32 x ⟨22994,7683,0⟩ h x = mp)
    (hcurve : mixed32 x resultantBox resultantBox h = mc)
    (hpoint : mixed32 x resultantBox resultantBox x = mq)
    (hdivs : divisorFee x h md mp = divs)
    (hsingular : singularFee x (mixed32 x.chamber x.chamber (fatChart x) (fatChart x)) = singular)
    (hcurves : curveFee mc mq = curves) (hcap : divs + singular + curves + 0x4a9107dde10a ≤ cap) :
    fatPrice x ≤ cap := by
  rw [fatPrice_expand, hsingular, hx, hh, hc, divisorBox_eq, hd, hp,
    hcurve, hpoint, hdivs, hcurves, isolated_value]
  exact hcap
local notation "mix!" p "," q "," r "," s "," d "," i =>
  mixed_from_parts p q r s d i (by decide) (by decide)
local notation "row!" p "," w "," limit "," sf "," sg "," dv "," cv ","
    dd "," di "," pd "," pi "," cd "," ci "," qd "," qi =>
  fee_of_parts (x := fromSlack p) (h := fromSlack w) (cap := limit)
    (divs := dv) (singular := sf) (curves := cv) rfl shape! shape!
    (mix! p, divisorSlack, w, w, dd, di) (mix! p, divisorSlack, w, p, pd, pi)
    (mix! p, resultantSlack, resultantSlack, w, cd, ci)
    (mix! p, resultantSlack, resultantSlack, p, qd, qi)
    (by decide) sg (by decide) (by decide)
end P3_6_8_2
end
section
namespace P3_6_8_3
open K1_13_8 (zeroShape availableMass zeroMass fastRemaining)
open K1_13_8_2 (Threshold)
open scoped BigOperators
private def sumBelow (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumBelow f n + f n
private theorem sumBelow_add (f : ℕ → ℕ) (m n : ℕ) :
    sumBelow f (m + n) = sumBelow f m + sumBelow (fun k => f (m + k)) n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    change sumBelow f (m + n) + f (m + n) =
      sumBelow f m + (sumBelow (fun k => f (m + k)) n + f (m + n))
    rw [ih, Nat.add_assoc]
private theorem extend {f : ℕ → ℕ} {m n N x total : ℕ}
    (hleft : sumBelow f m = x)
    (hright : sumBelow (fun k => f (m + k)) n = total - x)
    (hlen : m + n = N) (hle : x ≤ total) :
    sumBelow f N = total := by
  rw [← hlen, sumBelow_add, hleft, hright, Nat.add_sub_of_le hle]
local notation "block!" h "," len "," k "," t =>
  extend h (n := len) (N := k) (total := t) rfl rfl (by decide)
end P3_6_8_3
end
section
namespace P3_6_8_4
open K1_13 (Shape chart mixed32 ceilDiv)
open K1_13_8 (zeroShape)
open P0_9_8 (indexBudget)
open P3_6_8 (emptyOrder)
open P3_6 (physicalPrice physicalDegree incidenceGap primaryBox surfaceNumerator32 taylorLength factorCap)
def peak (b j : ℕ) : Shape := ⟨b, j, min 10 (j / 3)⟩
private def mainFee (x : Shape) : ℕ :=
  ceilDiv (surfaceNumerator32 x.chamber primaryBox) 32 +
    ceilDiv ((P3.t + 2 * incidenceGap) * x.b * primaryBox.b *
      (chart (taylorLength + 1) x.chamber).b) incidenceGap
private def auxFee (x : Shape) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let z := q.plus (p.scale 4)
  let curves := mixed32 p q z h + 2 * x.t * mixed32 p p p h
  let points := mixed32 p q z p + 2 * x.t * mixed32 p p p p
  2 * physicalDegree * x.b * q.b +
    ceilDiv (P3.t * curves + 2 * incidenceGap * points) (32 * incidenceGap)
private theorem price_eq (x : Shape) (l : ℕ) :
    physicalPrice x l = ceilDiv (mainFee x) l + auxFee x := by
  simp only [physicalPrice, mainFee, auxFee, Nat.add_assoc]
private abbrev RowBound (b j : ℕ) : Prop :=
  physicalPrice (peak b j) (emptyOrder (peak b j)) ≤ indexBudget zeroShape factorCap j
private theorem row (b j l main aux : ℕ)
    (horder : emptyOrder (peak b j) = l) (hmain : mainFee (peak b j) = main)
    (haux : auxFee (peak b j) = aux)
    (hle : ceilDiv main l + aux ≤ indexBudget zeroShape factorCap j) :
    RowBound b j := by
  change physicalPrice (peak b j) (emptyOrder (peak b j)) ≤ indexBudget zeroShape factorCap j
  rwa [price_eq, horder, hmain, haux]
local notation "row!" b "," j "," l "," m "," a => row b j l m a rfl rfl rfl (by decide)
end P3_6_8_4
end
section
namespace P3_6_8_5
open K1_13 (Shape)
open K1_13_8 (availableMass availableMass_eq_sum availableMass_mono fastRemaining
  remaining_anti)
open P0_9_8 (availableMass_anti_prefix oneOrder oneStart symbol_count)
open scoped BigOperators
private def capacity (j L k : ℕ) : ℕ :=
  fastRemaining (k + 1) ((k + 1) * 3 + (k + 1 - L) * j)
private theorem capacity_anti (j L : ℕ) : Antitone (capacity j L) := by
  intro a b hab
  simp only [capacity, ← symbol_count]
  exact remaining_anti (by omega) <|
    Nat.add_le_add (Nat.mul_le_mul_right 3 (by omega))
      (Nat.mul_le_mul_right j (by omega))
private def layerMass (j L s n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, capacity j L (s + k)
private theorem add_block (width count rest : ℕ) {j L s n cap : ℕ}
    (hw : width ≤ n) (hcount : capacity j L s ≤ count)
    (hrest : layerMass j L (s + width) (n - width) ≤ rest)
    (htotal : width * count + rest ≤ cap) : layerMass j L s n ≤ cap := by
  have hsplit : layerMass j L s n =
      layerMass j L s width + layerMass j L (s + width) (n - width) := by
    conv_lhs => rw [layerMass, ← Nat.add_sub_of_le hw, Finset.sum_range_add]
    simp only [layerMass, Nat.add_assoc]
  have hblock : layerMass j L s width ≤ width * count := by
    calc
      _ ≤ ∑ _k ∈ Finset.range width, count :=
        Finset.sum_le_sum fun k _ =>
          ((capacity_anti j L) (Nat.le_add_right s k)).trans hcount
      _ = _ := by simp
  rw [hsplit]
  exact (Nat.add_le_add hblock hrest).trans htotal
private theorem bounded_block (width rest : ℕ) {j L s n cap : ℕ}
    (hw : width ≤ n) (hr : rest ≤ cap)
    (hcount : capacity j L s ≤ (cap - rest) / width)
    (hrest : layerMass j L (s + width) (n - width) ≤ rest) :
    layerMass j L s n ≤ cap := by
  refine add_block width _ rest hw hcount hrest ?_
  calc
    width * ((cap - rest) / width) + rest ≤ (cap - rest) + rest := by
      rw [Nat.mul_comm width]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    _ = cap := Nat.sub_add_cancel hr
local notation "row!" w "," r => bounded_block w r (by decide) (by decide) (by decide) ?_
end P3_6_8_5
end
section
namespace P3_6_8_6
open K1_13 (Shape InBox chart liftedChart mixed32 ceilDiv)
open K1_13_8_2 (Chamber mixed_mono)
open P0_9_8 (oneStart oneOrder indexBudget)
open P3_6 (physicalPrice physicalDegree incidenceGap primaryBox taylorLength surfaceNumerator32)
open P3_6_8 (oneReserve)
private def peak (j : ℕ) : Shape := ⟨119, j, min 9 (j / 3)⟩
private def budget (j : ℕ) : ℕ := indexBudget oneStart (P3_6.factorCap - oneReserve) j
private abbrev PeakBound (j : ℕ) : Prop :=
  physicalPrice (peak j) (oneOrder (peak j)) ≤ budget j
private def mainFee (x : Shape) : ℕ :=
  ceilDiv (surfaceNumerator32 x.chamber primaryBox) 32 +
    ceilDiv ((P3.t + 2 * incidenceGap) * x.b * primaryBox.b *
      (chart (taylorLength + 1) x.chamber).b) incidenceGap
private def auxFee (x : Shape) : ℕ :=
  let p := x.chamber
  let q := primaryBox
  let h := chart taylorLength p
  let z := q.plus (p.scale 4)
  let curves := mixed32 p q z h + 2 * x.t * mixed32 p p p h
  let points := mixed32 p q z p + 2 * x.t * mixed32 p p p p
  2 * physicalDegree * x.b * q.b +
    ceilDiv (P3.t * curves + 2 * incidenceGap * points) (32 * incidenceGap)
private theorem price_eq (x : Shape) (l : ℕ) :
    physicalPrice x l = ceilDiv (mainFee x) l + auxFee x := by
  simp only [physicalPrice, mainFee, auxFee, Nat.add_assoc]
private theorem row (j l main aux fee allowance : ℕ)
    (horder : oneOrder (peak j) = l) (hmain : mainFee (peak j) = main)
    (haux : auxFee (peak j) = aux) (hfee : ceilDiv main l + aux = fee)
    (hbudget : budget j = allowance) (hle : fee ≤ allowance) : PeakBound j := by
  change physicalPrice (peak j) (oneOrder (peak j)) ≤ budget j
  rw [price_eq, horder, hmain, haux, hfee, hbudget]
  exact hle
local notation "paid[" j "," l "," main "," aux "," fee "," cap "]" =>
  row j l main aux fee cap rfl rfl rfl rfl rfl (by decide)
section
set_option maxRecDepth 4096
end
end P3_6_8_6
end
section
namespace P3_6_8_8
open K1_13 (Shape InBox chart liftedChart mixed32 ceilDiv)
open K1_13_8_2 (Chamber mixed_mono)
theorem ceil_mono {a b : ℕ} (h : a ≤ b) (l : ℕ) : ceilDiv a l ≤ ceilDiv b l :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h l) 1)
end P3_6_8_8
end
section
namespace P3_6_8_8
open K1_13 (Shape InBox chart liftedChart mixed32 ceilDiv)
open K1_13_8 (Valid )
open P0_9_8 (twoStart indexBudget)
open P3_6_8 (twoOrder twoReserve)
open P3_6 (physicalPrice factorCap)
private def budget (j : ℕ) : ℕ := indexBudget twoStart (factorCap - twoReserve) j
private def priceFromParts (f m₀ m₁ m₂ c₀ c₁ p₀ p₁ : ℕ) : ℕ :=
  ceilDiv (ceilDiv (m₀ + 133346 * m₁ + 133347 * m₂) 32 +
    ceilDiv ((82161 + 2 * 46639) * 118 * 4012 * 31202965) 46639) 72 +
  2 * 133344 * 118 * 4012 +
  ceilDiv (82161 * (c₀ + 2 * f * c₁) + 93278 * (p₀ + 2 * f * p₁)) 1492448
private theorem row_le (lo j f m₀ m₁ m₂ c₀ c₁ p₀ p₁ price allowance : ℕ) :
    let a : Shape := ⟨118, j, f⟩
    let p := a.chamber
    let q := P3_6.primaryBox
    let L := P3_6.taylorLength
    let g : Shape := ⟨max p.b (p.j + 1), p.j + 1, min (p.t + 1) ((p.j + 1) / 3)⟩
    let e₁ := liftedChart (L + 1) p
    let e₂ := liftedChart (L + 2) p
    let h := chart L p
    let z := q.plus (p.scale 4)
    mixed32 p q e₁ e₂ = m₀ → mixed32 p q g e₂ = m₁ → mixed32 p q g e₁ = m₂ →
    mixed32 p q z h = c₀ → mixed32 p p p h = c₁ →
    mixed32 p q z p = p₀ → mixed32 p p p p = p₁ →
    (chart (L + 1) p).b = 31202965 →
    priceFromParts f m₀ m₁ m₂ c₀ c₁ p₀ p₁ = price → budget lo = allowance →
    price ≤ allowance → P3_6.physicalPrice a twoOrder ≤ budget lo := by
  intro a p q L g e₁ e₂ h z hm₀ hm₁ hm₂ hc₀ hc₁ hp₀ hp₁ hb hprice hbudget hle
  have hsurface : P3_6.surfaceNumerator32 p q ≤ m₀ + 133346 * m₁ + 133347 * m₂ := by
    unfold P3_6.surfaceNumerator32
    change min _ (mixed32 p q e₁ e₂ + 133346 * mixed32 p q g e₂ +
      133347 * mixed32 p q g e₁) ≤ _
    rw [hm₀, hm₁, hm₂]
    exact min_le_right _ _
  have hpaid : P3_6.physicalPrice a twoOrder ≤ priceFromParts f m₀ m₁ m₂ c₀ c₁ p₀ p₁ := by
    unfold P3_6.physicalPrice priceFromParts
    change ceilDiv (ceilDiv (P3_6.surfaceNumerator32 p q) 32 +
          ceilDiv ((82161 + 2 * 46639) * 118 * 4012 * (chart (L + 1) p).b) 46639) 72 +
        2 * 133344 * 118 * 4012 +
        ceilDiv (82161 * (mixed32 p q z h + 2 * f * mixed32 p p p h) +
          93278 * (mixed32 p q z p + 2 * f * mixed32 p p p p)) 1492448 ≤ _
    rw [hb, hc₀, hc₁, hp₀, hp₁]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (ceil_mono (Nat.add_le_add_right (ceil_mono hsurface _) _) _) _) _
  rw [← hprice] at hle
  rw [hbudget]
  exact hpaid.trans hle
section
set_option maxRecDepth 4096
local notation "row!" lo "," hi "," f "," m₀ "," m₁ "," m₂ "," c₀ "," c₁ "," p₀ "," p₁
    "," price "," allowance =>
  row_le lo hi f m₀ m₁ m₂ c₀ c₁ p₀ p₁ price allowance
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
end
end P3_6_8_8
end

end Merged_GoldBranch6N8

-- merged module KoalaRectPoleBalance
section Merged_KoalaRectPoleBalance

set_option Elab.async false

-- merged module UpperBranch1
section Merged_UpperBranch1
set_option Elab.async false
set_option autoImplicit true
section
namespace P1_7_1
open K1_14 (Shape shapeSum)
open scoped BigOperators
def poleRows (s : Shape) : ℕ :=
  shapeSum s (fun q _ => s.B + s.J - q)
def nodeRows (s : Shape) : ℕ :=
  262144 * shapeSum s (fun q j => s.m + min q s.J - (q + 2*j))
def columnCount (B J t q : ℕ) : ℕ :=
  let low := J - t
  let high := min J (B + 2*J - 1 - t)
  min q high + 1 - low
def pivotCount (B J t q : ℕ) : ℕ :=
  min (columnCount B J t q) (B + 2*J - (t + q))
def largestGradeSum (B J t R : ℕ) : ℕ :=
  (Finset.range (B+1)).inf' Finset.nonempty_range_add_one fun k =>
    R*k + ∑ q ∈ Finset.range (B+1), (q-k) * columnCount B J t q
def offsetMoment (B J t : ℕ) : ℕ :=
  let R := ∑ q ∈ Finset.range (B+1), pivotCount B J t q
  largestGradeSum B J t R - ∑ q ∈ Finset.range (B+1), q * pivotCount B J t q
def groupedPoleMoment (B J : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (B+2*J), offsetMoment B J t
end P1_7_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P1_7_1
noncomputable section
open K1 (I)
open K1_14 (L FX Shape)
open K1_14_1 Polynomial
open scoped Polynomial BigOperators
open K1_14_1_8 (leading_forward)
open K1_14_1_8 (boundaryMap boundary_rank_le strict_of_ker ker_step_le)
theorem zero_of_strict_cutoff {h} (hhi : h ≤ 131070) {D : PoleData h}
    (Crt : CRTLift D) (s : Shape) (P : Source) (hp : P ∈ poleSpace Crt s)
    (hs : ∀ j i a e, coeffAt P j i a e ≠ 0 →
      a+(i+j)*(131071+h) < (s.B+s.J)*(2*h)+j) : P = 0 := by
  by_contra hP
  let j := P.natDegree
  let i := P.leadingCoeff.natDegree
  let g := P.leadingCoeff.leadingCoeff
  have hg : g ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
  obtain ⟨e, he⟩ : ∃ e, g.leadingCoeff.coeff e ≠ 0 := by
    by_contra! hh
    exact (leadingCoeff_ne_zero.mpr hg) (MvPolynomial.eq_zero_iff.mpr hh)
  have hcoeff : coeffAt P j i g.natDegree e ≠ 0 := by
    simpa [coeffAt, j, i, g, coeff_natDegree] using he
  have hlt := hs j i g.natDegree e hcoeff
  let H := rawBlock D
  have hm : H.Monic := ((D.monic 0).mul (D.monic 1)).map _
  have hd : H.natDegree = 2*h := K1_14_1_4.rawBlock_degree D
  have hinj : Function.Injective (algebraMap SeedPoly SeedField) :=
    IsFractionRing.injective SeedPoly SeedField
  have hg' : genericCoefficients g ≠ 0 := Polynomial.map_ne_zero_iff hinj |>.2 hg
  have hdeg : (genericCoefficients g).natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hinj g
  obtain ⟨Q, hQ⟩ := hp
  have hdvd : H^(s.B+s.J) ∣ genericCoefficients g * H^(i+j) := by
    refine ⟨(Q.coeff j).coeff i, ?_⟩
    have hc := congrArg (fun R : RawSource => (R.coeff j).coeff i) hQ
    change ((forward Crt P).coeff j).coeff i = _ at hc
    have hlead := leading_forward Crt P
    dsimp only at hlead
    rw [show j = P.natDegree from rfl, show i = P.leadingCoeff.natDegree from rfl, hlead] at hc
    simpa only [jetConstant, RingHom.comp_apply, coeff_C_mul, H, i, j, g] using hc
  have hlo := natDegree_le_of_dvd hdvd (mul_ne_zero hg' (pow_ne_zero _ hm.ne_zero))
  rw [natDegree_mul hg' (pow_ne_zero _ hm.ne_zero), hdeg, natDegree_pow, natDegree_pow, hd] at hlo
  have hweights : (i+j)*(131071+h) = (i+j)*(2*h) + (i+j)*(131071-h) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hj : j ≤ (i+j)*(131071-h) := (Nat.le_add_left j i).trans
    (by simpa using Nat.mul_le_mul_left (i+j) (show 1 ≤ 131071-h by omega))
  rw [hweights] at hlt
  omega
private theorem ker_zero {h} (hhi : h ≤ 131070) {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) (s : Shape) : (boundaryMap Crt word s 0).ker = ⊥ := by
  apply bot_unique
  intro P hP
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply zero_of_strict_cutoff hhi Crt s P P.property.2
  intro j i a e hn
  simpa only [zero_add] using strict_of_ker ⟨P, hP⟩ hn
theorem telescope {h : ℕ} (hraw : h ≤ 131070) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ) :
    Module.finrank L (complete Crt word s W) ≤
      ∑ t ∈ Finset.range (W+1), Module.finrank FX (evaluated Crt word s t) := by
  induction W with
  | zero =>
    have hr := (boundaryMap Crt word s 0).finrank_range_add_finrank_ker
    rw [ker_zero hraw Crt word s, finrank_bot, add_zero] at hr
    simpa [← hr] using boundary_rank_le Crt word s 0
  | succ W ih =>
    rw [Finset.sum_range_succ]
    have hr := (boundaryMap Crt word s (W+1)).finrank_range_add_finrank_ker
    have ha := boundary_rank_le Crt word s (W+1)
    have hb := ker_step_le Crt word s W
    omega
end
end P1_7_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P1_7_1
noncomputable section
open Polynomial
open K1_14 (L FX Shape liftPoly triangle)
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open P1 (K I)
open scoped BigOperators Polynomial
open K1_14_1_7 (poleTest_of_local)
open P0_10_1_1 (regular_deformation)
def c1 : Prop :=
  ∀ (F : Type) [Field F] [CharP F K1.p] (s : Shape),
    s.B < K1.p →
    ∀ (H : (Polynomial F)) (lift : (Polynomial (SeedFrac F)))
      (α : F) (side : Fin 2) (a b c : F),
      H.eval α = 0 → H.derivative.eval α ≠ 0 → b ≠ 0 →
      lift.eval (algebraMap F (SeedFrac F) α) = residue side a b c →
      ∃ d : Fin (poleRows s) → ℕ,
        (∑ r, d r) ≤ groupedPoleMoment s.B s.J ∧
        ∃ tests : Fin (poleRows s) → TrueSource F →ₗ[F] Seed F,
          (∀ r P, Shaped s P → SeedWindow s.U (d r) side (tests r P)) ∧
          ∀ P, Shaped s P → (∀ r, tests r P = 0) →
            (jetConstant ((Polynomial.X (R := SeedFrac F) -
                Polynomial.C (algebraMap F (SeedFrac F) α)) ^ (s.B+s.J)) :
              JetPolys (SeedFrac F)) ∣ forward H lift P
private abbrev ScalarRow {h : ℕ} (s : Shape) (d : Fin (2*h) → Fin (poleRows s) → ℕ) :=
  Σ t : Fin (2*h), Σ r : Fin (poleRows s), Fin (triangle s.U + (s.U+1)*d t r)
private theorem scalarRow_card_le {h : ℕ} (s : Shape)
    (d : Fin (2*h) → Fin (poleRows s) → ℕ) (hd : ∀ t, (∑ r, d t r) ≤ groupedPoleMoment s.B s.J) :
    Fintype.card (ScalarRow s d) ≤ poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J := by
  classical
  simp only [ScalarRow, Fintype.card_sigma, Fintype.card_fin]
  calc
    (∑ t : Fin (2*h), ∑ r : Fin (poleRows s), (triangle s.U + (s.U+1)*d t r)) ≤
        ∑ _ : Fin (2*h), (poleRows s * triangle s.U + (s.U+1)*groupedPoleMoment s.B s.J) := by
      apply Finset.sum_le_sum
      intro t _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd t)) _
    _ = poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (2*h)*(poleRows s * triangle s.U + (s.U+1)*groupedPoleMoment s.B s.J) = _
      unfold poleCredit poleRows
      ring
private theorem simple_rank_le (hlocal : c1)
    {F ι : Type} [Field F] [CharP F K1.p] [Fintype ι] {h : ℕ}
    {H : (Polynomial F)} {lift : (Polynomial (SeedFrac F))}
    (G : SimplePoles h H lift) (s : Shape) (hs : s.B < K1.p) (P : ι → TrueSource F)
    (hP : ∀ k, Shaped s (P k)) {n : ℕ} (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest s H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J := by
  classical
  have ht (t : Fin (2*h)) := hlocal F s hs H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
    (G.vanishes t) (G.simple t) (G.b_ne t) (G.centre t)
  choose d hd tests hwindow htest using ht
  have hread (t : Fin (2*h)) (r : Fin (poleRows s)) := seedWindow_read F s.U (d t r) (G.side t)
  choose read hread using hread
  let f : (ι → F) →ₗ[F] (ScalarRow s d → F) :=
    LinearMap.pi fun r =>
      ((LinearMap.proj r.2.2).comp (read r.1 r.2.1)).comp
        ((tests r.1 r.2.1).comp (Fintype.linearCombination F P))
  have hker : LinearMap.ker f ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply (hM v).mpr
    apply poleTest_of_local s G
    intro t
    have hv' := shaped_combination hP v
    apply htest t _ hv'
    intro r
    apply hread t r _ (hwindow t r _ hv')
    funext k
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨t, r, k⟩
  have hn := Submodule.finrank_mono hker
  have hr : Module.finrank F (LinearMap.range f) ≤
      poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi]
    exact scalarRow_card_le s d hd
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega
theorem pole_bound (hlocal : c1) {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (s : Shape) (hs : s.B < K1.p) (W : ℕ) :
    Module.finrank L (contacted h word s W) ≤
      poleCredit h s + 2*h*(s.U+1)*groupedPoleMoment s.B s.J +
        Module.finrank L (complete Crt word s W) := by
  classical
  obtain ⟨E⟩ := regular_deformation hpos hchar D Crt
  let A := contacted h word s W
  let _ : Module.Finite L A := contacted_finite h word s W
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source := fun k => basis k
  have hP (k : Fin d) : Shaped s (P k) := contacted_shaped (basis k).property
  obtain ⟨n, M, hspecial, hg⟩ := K1_14_1_7_4.proof E s (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  let _ : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  let _ : CharP GenericField K1.p :=
    charP_of_injective_ringHom (f := embed) (generic_injective.comp Polynomial.C_injective) K1.p
  have hgen := simple_rank_le hlocal E.genericPoles s hs _
    (fun k => shaped_map embed (hP k)) _ hg
  have hrank := (specialization_rank_le M).trans hgen
  let f := (M.map specialPoint).mulVecLin
  have hf : ∀ v : Fin d → L,
      Fintype.linearCombination L P v = ((basis.equivFun.symm v : A) : Source) := by
    intro v
    rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    symm
    simpa only [map_smul, Submodule.subtype_apply, P] using
      map_sum A.subtype (fun k => v k • basis k) Finset.univ
  have hk (v : LinearMap.ker f) :
      ((basis.equivFun.symm (v : Fin d → L) : A) : Source) ∈ complete Crt word s W := by
    have hv := (hspecial v.val).mp (LinearMap.mem_ker.mp v.property)
    rw [hf] at hv
    exact ⟨(basis.equivFun.symm v.val).property, hv⟩
  let g : LinearMap.ker f →ₗ[L] complete Crt word s W :=
    LinearMap.codRestrict _ ((A.subtype.comp basis.equivFun.symm.toLinearMap).comp
      (LinearMap.ker f).subtype) hk
  let _ : Module.Finite L (complete Crt word s W) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective _)
  have hginj : Function.Injective g := by
    intro v w hvw
    apply Subtype.ext
    apply basis.equivFun.symm.injective
    apply Subtype.ext
    exact congrArg (fun x : complete Crt word s W => (x : Source)) hvw
  have hkd := LinearMap.finrank_le_finrank_of_injective hginj
  have hdf := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdf
  change Module.finrank L (LinearMap.range f) ≤ _ at hrank
  change d ≤ _
  omega
end
end P1_7_1
end
section
set_option autoImplicit false
namespace P1_7_1_1
noncomputable section
open Polynomial
open K1_14 (Shape)
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount pivotCount)
open scoped BigOperators Polynomial
abbrev Offset (s : Shape) := Fin (s.B + 2*s.J)
def firstJet (s : Shape) (t : Offset s) : ℕ := s.J - t.val
def outputLength (s : Shape) (t : Offset s) (q : Grade s) : ℕ :=
  s.B + 2*s.J - (t.val + q.val)
abbrev Column (s : Shape) (t : Offset s) :=
  Σ q : Grade s, Fin (columnCount s.B s.J t.val q.val)
abbrev Pivot (s : Shape) (t : Offset s) :=
  Σ q : Grade s, Fin (pivotCount s.B s.J t.val q.val)
def columnJet {s : Shape} {t : Offset s} (u : Column s t) : ℕ :=
  firstJet s t + u.2.val
def columnOrder {s : Shape} {t : Offset s} (u : Column s t) : ℕ :=
  t.val + columnJet u - s.J
def pascal {R : Type} [Semiring R] (l n h : ℕ) :
    Matrix (Fin (min n h)) (Fin n) R :=
  fun i j => ((l + j.val).choose i.val : R)
def PascalSpans (F : Type) [Field F] (l n h : ℕ) : Prop :=
  ∀ i < h, ∃ w : Fin (min n h) → F, ∀ j : Fin n,
    ((l + j.val).choose i : F) = ∑ r, w r * pascal l n h r j
def PascalMinor (F : Type) [Field F] (l n h : ℕ) : Prop :=
  ∃ e : Fin (min n h) ↪ Fin n,
    ((pascal (R := F) l n h).submatrix id e).det ≠ 0
def poleMatrix {R : Type} [CommSemiring R] (s : Shape) (t : Offset s) (z : R) :
    Matrix (Pivot s t) (Column s t) R :=
  fun r u =>
    let j := columnJet u
    if r.1.val ≤ u.1.val ∧ j ≤ r.1.val then
      ((j.choose r.2.val : R) * ((u.1.val - j).choose (r.1.val - j) : R)) *
        z ^ (u.1.val - r.1.val)
    else 0
def input {F : Type} [Field F] (α : F) {s : Shape} {t : Offset s} (u : Column s t) :
    TrueSource F →ₗ[F] Seed F :=
  inputTaylorCoeff α (columnJet u) (u.1.val - columnJet u) (columnOrder u)
abbrev OneSeedFrac (F : Type) [Field F] := FractionRing (Polynomial F)
def oneResidue {F : Type} [Field F] (a b c : F) : OneSeedFrac F :=
  let z := algebraMap (Polynomial F) (OneSeedFrac F) Polynomial.X
  algebraMap F (OneSeedFrac F) a * z /
    (algebraMap F (OneSeedFrac F) b + algebraMap F (OneSeedFrac F) c * z)
def BoundedMinors {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι κ (OneSeedFrac F)) (D : ℕ) : Prop :=
  (∃ e : ι ↪ κ, (M.submatrix id e).det ≠ 0) ∧
  ∃ scale : OneSeedFrac F, scale ≠ 0 ∧
    ∀ e : ι ↪ κ, ∃ g : (Polynomial F), g.natDegree ≤ D ∧
      algebraMap (Polynomial F) (OneSeedFrac F) g = scale * (M.submatrix id e).det
end
end P1_7_1_1
end
section
set_option autoImplicit false
namespace P1_7_1_1
noncomputable section
open K1_14 (Shape shapeSum)
open K1_14_1_7 (Grade GradeSlot LocalRow)
open P1_7_1 (columnCount pivotCount poleRows groupedPoleMoment)
open scoped BigOperators
theorem jet_bounds (s : Shape) (t : Offset s) (q : Grade s) (i : ℕ)
    (hi : i < columnCount s.B s.J t.val q.val) :
    firstJet s t + i ≤ min q.val s.J ∧
      t.val + (firstJet s t + i) - s.J < s.B + s.J := by
  change i < min q.val (min s.J (s.B + 2*s.J - 1 - t.val)) + 1 -
    (s.J - t.val) at hi
  have hq : min q.val (min s.J (s.B + 2*s.J - 1 - t.val)) ≤ q.val := min_le_left ..
  have hj := (min_le_right q.val _).trans (min_le_left s.J (s.B + 2*s.J - 1 - t.val))
  have ht := (min_le_right q.val _).trans (min_le_right s.J (s.B + 2*s.J - 1 - t.val))
  have htl : t.val < s.B + 2*s.J := t.isLt
  unfold firstJet
  rw [le_min_iff]
  omega
private abbrev AllPivots (s : Shape) := Σ t : Offset s, Pivot s t
private abbrev AllLocalRows (s : Shape) := Σ q : Grade s, LocalRow s q.val
private def toLocal (s : Shape) (r : AllPivots s) : AllLocalRows s :=
  let t := r.1
  let q := r.2.1
  let i := r.2.2.val
  let j := firstJet s t + i
  let x := t.val + j - s.J
  have hi : i < min (columnCount s.B s.J t.val q.val) (outputLength s t q) := r.2.2.isLt
  have hj := (jet_bounds s t q i (hi.trans_le (min_le_left ..))).1
  have hrow : x < s.B + s.J - q.val := by
    have h := hi.trans_le (min_le_right _ _)
    have hjJ := hj.trans (min_le_right _ _)
    have hq := q.isLt
    dsimp [x, j, firstJet, outputLength] at *
    omega
  ⟨q, ⟨x, hrow⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩
private theorem toLocal_injective (s : Shape) : Function.Injective (toLocal s) := by
  rintro ⟨t, q, i⟩ ⟨t', q', i'⟩ h
  have hq : q = q' := congrArg Sigma.fst h
  have hx := congrArg (fun y : AllLocalRows s => y.2.1.val) h
  have hj := congrArg (fun y : AllLocalRows s => y.2.2.val) h
  change t.val + (firstJet s t + i.val) - s.J =
    t'.val + (firstJet s t' + i'.val) - s.J at hx
  change firstJet s t + i.val = firstJet s t' + i'.val at hj
  have ht : t = t' := by
    apply Fin.ext
    unfold firstJet at hx hj
    omega
  subst t'
  subst q'
  have hi : i = i' := Fin.ext (by omega)
  subst i'
  rfl
private theorem toLocal_surjective (s : Shape) : Function.Surjective (toLocal s) := by
  rintro ⟨q, x, j⟩
  have hq := q.isLt
  have hx := x.isLt
  have hj : j.val ≤ min q.val s.J := Nat.lt_succ_iff.mp j.isLt
  have hjq := hj.trans (min_le_left _ _)
  have hjJ := hj.trans (min_le_right _ _)
  let t : Offset s := ⟨x.val + s.J - j.val, by omega⟩
  have ht : t.val + j.val = x.val + s.J := by dsimp [t]; omega
  have hfirst : firstJet s t ≤ j.val := by unfold firstJet; omega
  let i := j.val - firstJet s t
  have hji : firstJet s t + i = j.val := by dsimp [i]; omega
  have hhigh : j.val ≤ s.B + 2*s.J - 1 - t.val := by omega
  have hcol : i < columnCount s.B s.J t.val q.val := by
    unfold columnCount
    change i < min q.val (min s.J (s.B + 2*s.J - 1 - t.val)) + 1 - firstJet s t
    have hmin := le_min hjq (le_min hjJ hhigh)
    omega
  have hrow : i < outputLength s t q := by
    unfold outputLength
    unfold firstJet at hji
    omega
  let r : AllPivots s := ⟨t, q, ⟨i, lt_min hcol hrow⟩⟩
  refine ⟨r, Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))⟩
  · change t.val + (firstJet s t + i) - s.J = x.val
    omega
  · exact hji
private theorem allPivots_card (s : Shape) :
    Fintype.card (AllPivots s) = poleRows s := by
  classical
  rw [Fintype.card_congr (Equiv.ofBijective _ ⟨toLocal_injective s, toLocal_surjective s⟩)]
  simp only [AllLocalRows, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    poleRows, shapeSum]
  rw [Fin.sum_univ_eq_sum_range (fun q => (s.B + s.J - q) * (min q s.J + 1)) (s.B+1)]
  apply Finset.sum_congr rfl
  intro q _
  simp [Nat.mul_comm]
def rowIndex (s : Shape) : Fin (poleRows s) ≃ AllPivots s :=
  (Fintype.equivFinOfCardEq (allPivots_card s)).symm
theorem rowIndex_sum (s : Shape) (d : ∀ t : Offset s, Pivot s t → ℕ)
    (hd : ∀ t, (∑ r, d t r) ≤ P1_7_1.offsetMoment s.B s.J t.val) :
    (∑ k, d (rowIndex s k).1 (rowIndex s k).2) ≤ groupedPoleMoment s.B s.J := by
  calc
    _ = ∑ k : AllPivots s, d k.1 k.2 :=
      Fintype.sum_equiv (rowIndex s) _ _ (fun _ => rfl)
    _ = ∑ t : Offset s, ∑ r, d t r := Fintype.sum_sigma _
    _ ≤ ∑ t : Offset s, P1_7_1.offsetMoment s.B s.J t.val :=
      Finset.sum_le_sum fun t _ => hd t
    _ = _ := Fin.sum_univ_eq_sum_range _ _
end
end P1_7_1_1
end
section
set_option autoImplicit false
namespace P1_7_1_1
noncomputable section
open Matrix
open scoped BigOperators Matrix
private def consecutive {R : Type} [Semiring R] (l m : ℕ) : Matrix (Fin m) (Fin m) R :=
  fun i j => ((l + j.val).choose i.val : R)
private theorem consecutive_det {R : Type} [CommRing R] (l m : ℕ) :
    (consecutive (R := R) l m).det = 1 := by
  let L : Matrix (Fin m) (Fin m) R := fun i k =>
    if k.val ≤ i.val then (l.choose (i.val - k.val) : R) else 0
  let U : Matrix (Fin m) (Fin m) R := fun k j => (j.val.choose k.val : R)
  have hLU : consecutive l m = L * U := by
    ext i j
    rw [Matrix.mul_apply]
    change ((l + j.val).choose i.val : R) =
      ∑ k : Fin m,
        (if k.val ≤ i.val then (l.choose (i.val - k.val) : R) else 0) *
          (j.val.choose k.val : R)
    rw [Nat.add_comm l j.val, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun k =>
        (if k ≤ i.val then (l.choose (i.val - k) : R) else 0) * (j.val.choose k : R)) m]
    calc
      _ = ∑ k ∈ Finset.range (i.val + 1),
          (if k ≤ i.val then (l.choose (i.val - k) : R) else 0) * (j.val.choose k : R) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), mul_comm]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
        intro k _ hk
        have hki : ¬ k ≤ i.val := fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp [hki]
  have hL : L.IsLowerTriangular := by
    intro i k hik
    change (if k.val ≤ i.val then (l.choose (i.val - k.val) : R) else 0) = 0
    exact ite_eq_right (not_le_of_gt (show i.val < k.val from hik))
  have hU : U.IsUpperTriangular := by
    intro i j hij
    change (j.val.choose i.val : R) = 0
    rw [Nat.choose_eq_zero_of_lt (show j.val < i.val from hij), Nat.cast_zero]
  rw [hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL, Matrix.det_of_isUpperTriangular hU]
  simp [L, U]
theorem pascal_minor (F : Type) [Field F] (l n h : ℕ) : PascalMinor F l n h := by
  let e : Fin (min n h) ↪ Fin n := Fin.castLEEmb (min_le_left n h)
  refine ⟨e, ?_⟩
  change (consecutive (R := F) l (min n h)).det ≠ 0
  rw [consecutive_det]
  exact one_ne_zero
theorem pascal_spans (F : Type) [Field F] (l n h : ℕ) : PascalSpans F l n h := by
  classical
  intro i hi
  unfold pascal
  by_cases hle : h ≤ n
  · rw [min_eq_right hle]
    let k : Fin h := ⟨i, hi⟩
    refine ⟨fun r => if r = k then 1 else 0, fun j => ?_⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [k]
    · intro r _ hne
      simp [hne]
  · rw [min_eq_left (le_of_not_ge hle)]
    let B := consecutive (R := F) l n
    have hB : B.det = 1 := consecutive_det l n
    let : Invertible B := B.invertibleOfIsUnitDet (hB.symm ▸ isUnit_one)
    let v : Fin n → F := fun j => ((l + j.val).choose i : F)
    refine ⟨v ᵥ* ⅟B, fun j => ?_⟩
    change v j = ((v ᵥ* ⅟B) ᵥ* B) j
    rw [Matrix.vecMul_vecMul, invOf_mul_self, Matrix.vecMul_one]
end
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1_7 (Grade)
open P1_7_1 (columnCount pivotCount largestGradeSum offsetMoment)
open scoped BigOperators Matrix Polynomial
private def minorGrade {s : Shape} {t : Offset s} (e : Pivot s t ↪ Column s t) : ℕ :=
  (∑ r, (e r).1.val) - ∑ r : Pivot s t, r.1.val
private theorem minorGrade_le {s : Shape} {t : Offset s} (e : Pivot s t ↪ Column s t) :
    minorGrade e ≤ offsetMoment s.B s.J t.val := by
  classical
  have hpivot : (∑ r : Pivot s t, r.1.val) =
      ∑ q ∈ Finset.range (s.B+1), q * pivotCount s.B s.J t.val q := by
    simp only [Pivot, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
    rw [Fin.sum_univ_eq_sum_range (fun q => pivotCount s.B s.J t.val q * q) (s.B+1)]
    simp only [Nat.mul_comm (pivotCount s.B s.J t.val _) _]
  unfold minorGrade offsetMoment
  rw [hpivot]
  apply Nat.sub_le_sub_right
  unfold largestGradeSum
  apply Finset.le_inf'
  intro k _
  have hexcess :
      (∑ r, ((e r).1.val - k)) ≤ ∑ u : Column s t, (u.1.val - k) := by
    calc
      _ = ∑ u ∈ Finset.univ.map e, (u.1.val - k) :=
        (Finset.sum_map (Finset.univ : Finset (Pivot s t)) e (fun u => u.1.val - k)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intros
        positivity)
  calc
    (∑ r, (e r).1.val) ≤ ∑ r, (k + ((e r).1.val - k)) :=
      Finset.sum_le_sum fun r _ => by omega
    _ ≤ Fintype.card (Pivot s t) * k + ∑ u : Column s t, (u.1.val - k) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact Nat.add_le_add_left hexcess _
    _ = _ := by
      simp only [Pivot, Column, Fintype.sum_sigma, Fintype.card_sigma, Fintype.card_fin,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      rw [Fin.sum_univ_eq_sum_range (fun q => pivotCount s.B s.J t.val q) (s.B+1),
        Fin.sum_univ_eq_sum_range (fun q => columnCount s.B s.J t.val q * (q-k)) (s.B+1)]
      simp only [Nat.mul_comm (columnCount s.B s.J t.val _) (_ - _)]
private theorem minor_power {R : Type} [CommRing R] {s : Shape} {t : Offset s}
    (e : Pivot s t ↪ Column s t) (z : R) :
    ((poleMatrix s t z).submatrix id e).det =
      ((poleMatrix s t (1 : R)).submatrix id e).det * z ^ minorGrade e := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.submatrix_apply, id_eq, mul_assoc]
  congr 1
  by_cases hgood : ∀ i, (σ i).1.val ≤ (e i).1.val
  · have he (i : Pivot s t) :
        poleMatrix s t z (σ i) (e i) = poleMatrix s t (1 : R) (σ i) (e i) *
          z ^ ((e i).1.val - (σ i).1.val) := by
      by_cases hj : columnJet (e i) ≤ (σ i).1.val <;> simp [poleMatrix, hgood i, hj]
    have hw : (∑ i, ((e i).1.val - (σ i).1.val)) = minorGrade e := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hgood i), minorGrade,
        Equiv.sum_comp σ (fun r : Pivot s t => r.1.val)]
    simp only [he, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  · push Not at hgood
    obtain ⟨i, hi⟩ := hgood
    have hz (v : R) : poleMatrix s t v (σ i) (e i) = 0 := by
      simp [poleMatrix, not_le_of_gt hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz z),
      Finset.prod_eq_zero (Finset.mem_univ i) (hz 1), zero_mul]
private theorem nonzero_minor {R : Type} [Field R] (s : Shape) (t : Offset s) (z : R) :
    ∃ e : Pivot s t ↪ Column s t, ((poleMatrix s t z).submatrix id e).det ≠ 0 := by
  classical
  have h (q : Grade s) := pascal_minor R (firstJet s t) (columnCount s.B s.J t.val q.val)
    (outputLength s t q)
  choose eq hEq using h
  let e : Pivot s t ↪ Column s t := ⟨fun r => ⟨r.1, eq r.1 r.2⟩, by
    rintro ⟨q, i⟩ ⟨q', j⟩ hh
    have hq : q = q' := congrArg Sigma.fst hh
    subst q'
    have heq : eq q i = eq q j := eq_of_heq ((Sigma.mk.inj_iff.mp hh).2)
    exact congrArg (Sigma.mk q) ((eq q).injective heq)⟩
  let A := (poleMatrix s t z).submatrix id e
  have htri : A.BlockTriangular (fun r => r.1) := by
    intro i j hij
    change poleMatrix s t z i (e j) = 0
    have hlt : (e j).1.val < i.1.val := hij
    simp [poleMatrix, not_le_of_gt hlt]
  refine ⟨e, ?_⟩
  change A.det ≠ 0
  rw [htri.det_fintype]
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  let f : Fin (pivotCount s.B s.J t.val q.val) ≃ {r : Pivot s t // r.1 = q} :=
    Equiv.ofBijective (fun j => ⟨⟨q, j⟩, rfl⟩) (by
      constructor
      · intro i j hh
        exact eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg Subtype.val hh)).2)
      · rintro ⟨⟨q', j⟩, hq⟩
        change q' = q at hq
        subst q'
        exact ⟨j, rfl⟩)
  rw [← Matrix.det_submatrix_equiv_self f]
  have hblock : ((A.toSquareBlock (fun r => r.1) q).submatrix f f) =
      (pascal (R := R) (firstJet s t) (columnCount s.B s.J t.val q.val)
        (outputLength s t q)).submatrix id (eq q) := by
    ext i j
    have hj := ((jet_bounds s t q (eq q j).val (eq q j).isLt).1).trans (min_le_left _ _)
    change poleMatrix s t z ⟨q, i⟩ ⟨q, eq q j⟩ =
      ((firstJet s t + (eq q j).val).choose i.val : R)
    simp [poleMatrix, columnJet, hj]
  rw [hblock]
  exact hEq q
set_option maxHeartbeats 600000 in
theorem bounded_pole_minors (F : Type) [Field F] (s : Shape) (t : Offset s) (a b c : F)
    (hb : b ≠ 0) :
    BoundedMinors (poleMatrix s t (oneResidue a b c)) (offsetMoment s.B s.J t.val) := by
  let δ := offsetMoment s.B s.J t.val
  let N : (Polynomial F) := C a * Polynomial.X
  let D : (Polynomial F) := C b + C c * Polynomial.X
  let f := algebraMap (Polynomial F) (OneSeedFrac F)
  have hc (u : F) : f (C u) = algebraMap F (OneSeedFrac F) u :=
    (IsScalarTower.algebraMap_apply F (Polynomial F) (OneSeedFrac F) u).symm
  have hD : D ≠ 0 := by
    intro hz
    apply hb
    simpa [D] using congrArg (fun p : (Polynomial F) => p.coeff 0) hz
  have hDf : f D ≠ 0 := by
    simpa only [f, map_zero] using (IsFractionRing.injective (Polynomial F) (OneSeedFrac F)).ne hD
  have hz : oneResidue a b c = f N / f D := by
    simp only [oneResidue, N, D, map_mul, map_add, hc]
    rfl
  have hNdeg : N.natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le (p := C a) (q := Polynomial.X)).trans (by simp)
  have hDdeg : D.natDegree ≤ 1 := by
    unfold D
    rw [Polynomial.natDegree_C_add]
    exact Polynomial.natDegree_mul_le.trans (by simp)
  refine ⟨nonzero_minor s t _, f D ^ δ, pow_ne_zero _ hDf, ?_⟩
  intro e
  let d := minorGrade e
  let m := ((poleMatrix s t (1 : F)).submatrix id e).det
  have hd : d ≤ δ := minorGrade_le e
  let g := C m * N ^ d * D ^ (δ-d)
  refine ⟨g, ?_, ?_⟩
  · have hNd : (N ^ d).natDegree ≤ d :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left d hNdeg)
    have hDd : (D ^ (δ-d)).natDegree ≤ δ-d :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (δ-d) hDdeg)
    have hg := Polynomial.natDegree_mul_le (p := C m * N ^ d) (q := D ^ (δ-d))
    have hm := Polynomial.natDegree_mul_le (p := C m) (q := N ^ d)
    rw [Polynomial.natDegree_C, zero_add] at hm
    change (C m * N ^ d * D ^ (δ-d)).natDegree ≤ δ
    omega
  · have hmapped : ((poleMatrix s t (1 : F)).submatrix id e).map (algebraMap F (OneSeedFrac F)) =
        (poleMatrix s t (1 : OneSeedFrac F)).submatrix id e := by
      ext i j
      simp only [Matrix.map_apply, Matrix.submatrix_apply, poleMatrix, apply_ite, map_zero,
        map_mul, map_natCast, map_pow, map_one]
      split_ifs <;> rfl
    have hm : f (C m) = ((poleMatrix s t (1 : OneSeedFrac F)).submatrix id e).det := by
      rw [hc]
      change (algebraMap F (OneSeedFrac F)) ((poleMatrix s t (1 : F)).submatrix id e).det = _
      rw [RingHom.map_det]
      exact congrArg Matrix.det hmapped
    have hpow : f D ^ δ * (f N / f D) ^ d = f N ^ d * f D ^ (δ-d) := by
      calc
        _ = f N ^ d * (f D ^ δ / f D ^ d) := by rw [div_pow]; ring
        _ = _ := by
          congr 1
          apply (div_eq_iff (pow_ne_zero _ hDf)).2
          rw [← pow_add, Nat.sub_add_cancel hd]
    rw [minor_power, hz]
    change f (C m * N ^ d * D ^ (δ-d)) =
      f D ^ δ * (((poleMatrix s t (1 : OneSeedFrac F)).submatrix id e).det * (f N / f D) ^ d)
    rw [map_mul, map_mul, map_pow, map_pow, hm, mul_left_comm (f D ^ δ), hpow]
    ac_rfl
end
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1 (otherBlock)
open K1_14_1_7 K1_14_1_7_2
open scoped BigOperators Matrix Polynomial
open K1_14_1_7_2 (taylor_seed_degree seedWeight_add window_sum)
private def seedMap (F : Type) [Field F] (side : Fin 2) : (Polynomial F) →+* SeedFrac F :=
  (algebraMap (Seed F) (SeedFrac F)).comp (Polynomial.toMvPolynomial side).toRingHom
private def fractionSeedMap (F : Type) [Field F] (side : Fin 2) :
    OneSeedFrac F →+* SeedFrac F :=
  IsFractionRing.lift (g := seedMap F side)
    ((IsFractionRing.injective (Seed F) (SeedFrac F)).comp
      (Polynomial.toMvPolynomial_injective side))
private theorem fractionSeedMap_polynomial {F : Type} [Field F] (side : Fin 2) (g : (Polynomial F)) :
    fractionSeedMap F side (algebraMap (Polynomial F) (OneSeedFrac F) g) =
      algebraMap (Seed F) (SeedFrac F) (g.toMvPolynomial side) := by
  rw [fractionSeedMap, IsFractionRing.lift_algebraMap]
  rfl
private theorem fractionSeedMap_scalar {F : Type} [Field F] (side : Fin 2) (a : F) :
    fractionSeedMap F side (algebraMap F (OneSeedFrac F) a) =
      algebraMap F (SeedFrac F) a := by
  rw [IsScalarTower.algebraMap_apply F (Polynomial F) (OneSeedFrac F), fractionSeedMap_polynomial]
  change algebraMap (Seed F) (SeedFrac F) ((Polynomial.C a).toMvPolynomial side) = _
  rw [Polynomial.toMvPolynomial_C]
  exact (IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F) a).symm
private theorem fractionSeedMap_residue {F : Type} [Field F] (side : Fin 2) (a b c : F) :
    fractionSeedMap F side (oneResidue a b c) = residue side a b c := by
  simp only [oneResidue, residue, map_div₀, map_add, map_mul, fractionSeedMap_scalar,
    fractionSeedMap_polynomial, Polynomial.toMvPolynomial_X]
def polynomialTest {F : Type} [Field F] {s : Shape} {t : Offset s}
    (α : F) (side : Fin 2) (v : Column s t → (Polynomial F)) : TrueSource F →ₗ[F] Seed F :=
  ∑ u, (v u).toMvPolynomial side • input α u
theorem polynomialTest_apply {F : Type} [Field F] {s : Shape} {t : Offset s}
    (α : F) (side : Fin 2) (v : Column s t → (Polynomial F)) (P : TrueSource F) :
    polynomialTest α side v P = ∑ u, (v u).toMvPolynomial side * input α u P := by
  simp only [polynomialTest, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
theorem side_degrees {F : Type} [Field F] (side : Fin 2) (p : (Polynomial F)) :
    (p.toMvPolynomial side).degreeOf (otherBlock side) ≤ 0 ∧
    (p.toMvPolynomial side).totalDegree ≤ p.natDegree := by
  classical
  have hsum : p.toMvPolynomial side =
      ∑ k ∈ p.support, MvPolynomial.C (p.coeff k) * MvPolynomial.X side ^ k := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X]
  have hne : otherBlock side ≠ side := by fin_cases side <;> decide
  rw [hsum]
  constructor
  · refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    simpa [MvPolynomial.degreeOf_X_of_ne hne] using
      MvPolynomial.degreeOf_pow_le (otherBlock side) (MvPolynomial.X (R := F) side) k
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro k hk
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((MvPolynomial.totalDegree_pow (MvPolynomial.X (R := F) side) k).trans
      (by simp)).trans (Polynomial.le_natDegree_of_mem_supp k hk)
theorem polynomialTest_window {F : Type} [Field F] {s : Shape} {t : Offset s}
    (α : F) (side : Fin 2) (v : Column s t → (Polynomial F)) {d : ℕ}
    (hd : ∀ u, (v u).natDegree ≤ d) {P : TrueSource F} (hP : Shaped s P) :
    SeedWindow s.U d side (polynomialTest α side v P) := by
  rw [polynomialTest_apply]
  apply window_sum
  intro u
  let f := (v u).toMvPolynomial side
  let g := input α u P
  have hf := side_degrees side (v u)
  have hg : g.totalDegree ≤ s.U := taylor_seed_degree s α P hP _ _ _
  have hother : (f * g).degreeOf (otherBlock side) ≤ s.U := by
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    exact (Nat.add_le_add hf.1 ((MvPolynomial.degreeOf_le_totalDegree g _).trans hg)).trans_eq
      (Nat.zero_add _)
  have htotal : (f * g).totalDegree ≤ s.U + d :=
    (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add (hf.2.trans (hd u)) hg).trans_eq (Nat.add_comm _ _))
  intro e he
  have hMem : e ∈ (f * g).support := MvPolynomial.mem_support_iff.mpr he
  refine ⟨(MvPolynomial.le_degreeOf_of_mem_support _ hMem).trans hother, ?_⟩
  rw [← seedWeight_add side e]
  exact (show K1_14_1.seedWeight e ≤ _ from MvPolynomial.le_totalDegree hMem).trans htotal
theorem polynomialTests_to_poleMatrix {F : Type} [Field F] {s : Shape} (t : Offset s)
    (α : F) (side : Fin 2) (a b c : F) (P : TrueSource F)
    (Q : Matrix (Pivot s t) (Column s t) (Polynomial F))
    (L : Matrix (Pivot s t) (Pivot s t) (OneSeedFrac F))
    (hL : poleMatrix s t (oneResidue a b c) = L * Q.map (algebraMap (Polynomial F) (OneSeedFrac F)))
    (hz : ∀ r, polynomialTest α side (Q r) P = 0) :
    poleMatrix s t (residue side a b c) *ᵥ
      (fun u => algebraMap (Seed F) (SeedFrac F) (input α u P)) = 0 := by
  let f := fractionSeedMap F side
  let V : Column s t → SeedFrac F := fun u => algebraMap (Seed F) (SeedFrac F) (input α u P)
  let Q' : Matrix (Pivot s t) (Column s t) (SeedFrac F) := Q.map (seedMap F side)
  have hM : (poleMatrix s t (oneResidue a b c)).map f = poleMatrix s t (residue side a b c) := by
    ext r u
    simp only [Matrix.map_apply, poleMatrix, f, apply_ite, map_zero, map_mul, map_natCast,
      map_pow, fractionSeedMap_residue]
    split_ifs <;> rfl
  have hQ : (Q.map (algebraMap (Polynomial F) (OneSeedFrac F))).map f = Q' := by
    ext r u
    exact fractionSeedMap_polynomial side (Q r u)
  have hV : Q' *ᵥ V = 0 := by
    funext r
    change (∑ u, algebraMap (Seed F) (SeedFrac F) ((Q r u).toMvPolynomial side) *
      algebraMap (Seed F) (SeedFrac F) (input α u P)) = 0
    have hh := congrArg (algebraMap (Seed F) (SeedFrac F)) (hz r)
    simpa only [polynomialTest_apply, map_sum, map_mul, map_zero] using hh
  change poleMatrix s t (residue side a b c) *ᵥ V = 0
  rw [← hM, hL, Matrix.map_mul, hQ, ← Matrix.mulVec_mulVec, hV, Matrix.mulVec_zero]
end
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount)
open scoped BigOperators Matrix Polynomial
def c1 : Prop :=
  ∀ (F : Type) [Field F] (s : Shape) (α : F) (z : SeedFrac F),
    (∀ (t : Offset s) (q : Grade s),
      PascalSpans (SeedFrac F) (firstJet s t) (columnCount s.B s.J t.val q.val)
        (outputLength s t q)) →
    ∀ P : TrueSource F, Shaped s P →
      (∀ t : Offset s, poleMatrix s t z *ᵥ
        (fun u => algebraMap (Seed F) (SeedFrac F) (input α u P)) = 0) →
      ∀ (q : Grade s) (k : GradeSlot s q.val),
        (Polynomial.X (R := SeedFrac F)) ^ (s.B+s.J) ∣
          zeroGrade s q.val (localSlots s α z P q) k
def c2 : Prop :=
  ∀ (F ι κ : Type) [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ (OneSeedFrac F)) (D : ℕ), BoundedMinors M D →
    ∃ (Q : Matrix ι κ (Polynomial F)) (L : Matrix ι ι (OneSeedFrac F)) (d : ι → ℕ),
      M = L * Q.map (algebraMap (Polynomial F) (OneSeedFrac F)) ∧
      (∀ r u, (Q r u).natDegree ≤ d r) ∧ (∑ r, d r) ≤ D
theorem of_children (hLocal : c1) (hBasis : c2) :
    P1_7_1.c1 := by
  classical
  intro F _ _ s _ H lift α side a b c hH _ hb hz
  have hRows (t : Offset s) :=
    hBasis F (Pivot s t) (Column s t) _ _ (bounded_pole_minors F s t a b c hb)
  choose Q L d hL hdeg hsum using hRows
  let tests (t : Offset s) (r : Pivot s t) := polynomialTest α side (Q t r)
  let e := rowIndex s
  refine ⟨fun k => d (e k).1 (e k).2, rowIndex_sum s d hsum,
    fun k => tests (e k).1 (e k).2, ?_, ?_⟩
  · intro k P hP
    exact polynomialTest_window α side _ (hdeg _ _) hP
  · intro P hP hzero
    have ht (t : Offset s) (r : Pivot s t) : tests t r P = 0 := by
      let testAt (k : Σ t : Offset s, Pivot s t) := tests k.1 k.2 P
      have hk : testAt (e (e.symm ⟨t, r⟩)) = 0 := hzero (e.symm ⟨t, r⟩)
      rw [e.apply_symm_apply] at hk
      exact hk
    let z := residue side a b c
    have hslots := hLocal F s α z
      (fun t q => pascal_spans (SeedFrac F) (firstJet s t)
        (columnCount s.B s.J t.val q.val) (outputLength s t q)) P hP
      (fun t => polynomialTests_to_poleMatrix t α side a b c P (Q t) (L t) (hL t) (ht t))
    have hd := K1_14_1_7_2_2.proof F s (localSlots s α z P) hslots
    rw [← K1_14_1_7_2_1.proof F s α z P hP] at hd
    exact transfer_dvd H lift α z (s.B+s.J) P hH hz
      (linear_pole_dvd α z (s.B+s.J) P hd)
end
end P1_7_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1_7 K1_14_1_7_2 P1_7_1_1
open P1_7_1 (columnCount pivotCount)
open scoped BigOperators Matrix Polynomial
open K1_14_1_7_1 (coeff_zeroGrade)
private abbrev JetIndex (s : Shape) (t : Offset s) (q : Grade s) :=
  Fin (columnCount s.B s.J t.val q.val)
private theorem sum_embedding {A D M : Type} [Fintype A] [Fintype D] [AddCommMonoid M]
    (e : A ↪ D) (f : D → M) (h : ∀ d, (∀ a, e a ≠ d) → f d = 0) :
    ∑ d, f d = ∑ a, f (e a) := by
  classical
  rw [← Finset.sum_map Finset.univ e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro d _ hd
  exact h d fun a ha => hd (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
private theorem column_index (s : Shape) (t : Offset s) (q : Grade s) (j : ℕ)
    (hj : j ≤ min q.val s.J) (hfirst : firstJet s t ≤ j)
    (hx : t.val + j - s.J < s.B + s.J) :
    j - firstJet s t < columnCount s.B s.J t.val q.val := by
  have ht := t.isLt
  have hhigh : j ≤ s.B + 2*s.J - 1 - t.val := by omega
  have hmin := le_min (hj.trans (min_le_left _ _))
    (le_min (hj.trans (min_le_right _ _)) hhigh)
  change j - firstJet s t < min q.val (min s.J (s.B + 2*s.J - 1 - t.val)) + 1 -
    firstJet s t
  omega
private theorem columnCount_le (s : Shape) (t : Offset s) {q q' : Grade s}
    (h : q.val ≤ q'.val) :
    columnCount s.B s.J t.val q.val ≤ columnCount s.B s.J t.val q'.val := by
  unfold columnCount
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (min_le_min_right _ h) 1) _
private def gradeShift (s : Shape) (q : Grade s) : Shift s q ↪ Grade s where
  toFun p := ⟨q.val + p.val, by
    have hq := q.isLt
    have hp := p.isLt
    omega⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def slotEmbedding (s : Shape) (t : Offset s) (q : Grade s) :
    JetIndex s t q ↪ GradeSlot s q.val where
  toFun a := ⟨firstJet s t + a.val,
    Nat.lt_succ_of_le (jet_bounds s t q a.val a.isLt).1⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def translatedCoeff {F : Type} [Field F] {s : Shape}
    (α : F) (z : SeedFrac F) (P : TrueSource F) (q : Grade s) (j x : ℕ) : SeedFrac F :=
  ∑ p : Shift s q,
    (((q.val - j + p.val).choose (q.val - j) : SeedFrac F) * z ^ p.val) *
      algebraMap (Seed F) (SeedFrac F) (inputTaylorCoeff α j (q.val - j + p.val) x P)
private theorem localSlots_coeff {F : Type} [Field F] (s : Shape)
    (α : F) (z : SeedFrac F) (P : TrueSource F) (q : Grade s) (j : GradeSlot s q.val)
    (x : ℕ) :
    (localSlots s α z P q j).coeff x = translatedCoeff α z P q j.val x := by
  simp only [localSlots, finsetSum_coeff, coeff_C_mul, coeff_map, inputOrdinate,
    translatedCoeff, inputTaylorCoeff_apply]
private theorem pivot_read {F : Type} [Field F] (s : Shape) (t : Offset s)
    (α : F) (z : SeedFrac F) (P : TrueSource F) (q : Grade s)
    (i : Fin (pivotCount s.B s.J t.val q.val)) :
    (poleMatrix s t z *ᵥ
        (fun u => algebraMap (Seed F) (SeedFrac F) (input α u P))) ⟨q, i⟩ =
      ∑ a : JetIndex s t q, ((firstJet s t + a.val).choose i.val : SeedFrac F) *
        translatedCoeff α z P q (firstJet s t + a.val)
          (t.val + (firstJet s t + a.val) - s.J) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  let f (q' : Grade s) (a : JetIndex s t q') :=
    poleMatrix s t z ⟨q, i⟩ ⟨q', a⟩ *
      algebraMap (Seed F) (SeedFrac F) (input α ⟨q', a⟩ P)
  change (∑ q', ∑ a, f q' a) = _
  rw [sum_embedding (gradeShift s q) (fun q' => ∑ a, f q' a)]
  · simp only [translatedCoeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    let q' := gradeShift s q p
    have hqq : q.val ≤ q'.val := Nat.le_add_right _ _
    let e : JetIndex s t q ↪ JetIndex s t q' :=
      Fin.castLEEmb (columnCount_le s t hqq)
    change (∑ a, f q' a) = _
    rw [sum_embedding e (f q')]
    · apply Finset.sum_congr rfl
      intro a _
      let j := firstJet s t + a.val
      have hj : j ≤ q.val := (jet_bounds s t q a.val a.isLt).1.trans (min_le_left _ _)
      have hp : q'.val - q.val = p.val := by
        change q.val + p.val - q.val = p.val
        omega
      have hOrd : q'.val - j = q.val - j + p.val := by
        change q.val + p.val - j = q.val - j + p.val
        omega
      change (if q.val ≤ q'.val ∧ j ≤ q.val then
        ((j.choose i.val : SeedFrac F) * ((q'.val - j).choose (q.val - j) : SeedFrac F)) *
          z ^ (q'.val - q.val) else 0) *
          algebraMap (Seed F) (SeedFrac F)
            (inputTaylorCoeff α j (q'.val - j) (t.val + j - s.J) P) = _
      rw [ite_eq_left ⟨hqq, hj⟩, hp, hOrd]
      simp only [j, mul_assoc]
    · intro a ha
      have hj : ¬ firstJet s t + a.val ≤ q.val := by
        intro hj
        have hb := jet_bounds s t q' a.val a.isLt
        have hi := column_index s t q (firstJet s t + a.val)
          (le_min hj (hb.1.trans (min_le_right _ _))) (Nat.le_add_right _ _) hb.2
        have ha' : a.val < columnCount s.B s.J t.val q.val := by omega
        exact ha ⟨a.val, ha'⟩ (Fin.ext rfl)
      simp [f, poleMatrix, columnJet, hj]
  · intro q' h
    have hl : ¬ q.val ≤ q'.val := by
      intro hqq
      have hq' := q'.isLt
      let p : Shift s q := ⟨q'.val - q.val, by omega⟩
      exact h p (Fin.ext (by change q.val + (q'.val - q.val) = q'.val; omega))
    apply Finset.sum_eq_zero
    intro a _
    have hz : poleMatrix s t z ⟨q, i⟩ ⟨q', a⟩ = 0 := by
      unfold poleMatrix
      exact ite_eq_right (fun h => hl h.1)
    simp only [f, hz, zero_mul]
private theorem coeff_read {F : Type} [Field F] (s : Shape) (t : Offset s)
    (α : F) (z : SeedFrac F) (P : TrueSource F) (q : Grade s)
    (k : GradeSlot s q.val) (l : ℕ) (hl : l < s.B + s.J)
    (ht : t.val + q.val + k.val = l + s.J) :
    (zeroGrade s q.val (localSlots s α z P q) k).coeff l =
      ∑ a : JetIndex s t q, ((firstJet s t + a.val).choose k.val : SeedFrac F) *
        translatedCoeff α z P q (firstJet s t + a.val)
          (t.val + (firstJet s t + a.val) - s.J) := by
  classical
  rw [coeff_zeroGrade, sum_embedding (slotEmbedding s t q)]
  · apply Finset.sum_congr rfl
    intro a _
    let j := firstJet s t + a.val
    have hj := (jet_bounds s t q a.val a.isLt).1.trans (min_le_left _ _)
    have hshift : q.val - j + k.val ≤ l := by
      have hfirst : s.J ≤ t.val + j := by
        dsimp [j, firstJet]
        omega
      omega
    have hx : l - (q.val - j + k.val) = t.val + j - s.J := by omega
    change (if k.val ≤ j ∧ q.val - j + k.val ≤ l then
      (j.choose k.val : SeedFrac F) * (localSlots s α z P q (slotEmbedding s t q a)).coeff
        (l - (q.val - j + k.val)) else 0) = _
    by_cases hk : k.val ≤ j
    · rw [ite_eq_left ⟨hk, hshift⟩, hx, localSlots_coeff]
      rfl
    · change _ = (j.choose k.val : SeedFrac F) *
        translatedCoeff α z P q j (t.val + j - s.J)
      rw [ite_eq_right (fun h => hk h.1), Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
        Nat.cast_zero, zero_mul]
  · intro j hj
    split_ifs with h
    · exfalso
      have hjmin : j.val ≤ min q.val s.J := Nat.lt_succ_iff.mp j.isLt
      have hjq := hjmin.trans (min_le_left _ _)
      have hshift := h.2
      have hfirst : firstJet s t ≤ j.val := by unfold firstJet; omega
      have hx : t.val + j.val - s.J < s.B + s.J := by omega
      let a : JetIndex s t q := ⟨j.val - firstJet s t, column_index s t q j.val hjmin hfirst hx⟩
      apply hj a
      apply Fin.ext
      change firstJet s t + (j.val - firstJet s t) = j.val
      omega
    · rfl
private theorem pascal_sum_zero {E : Type} [Field E] {a n h : ℕ}
    (hs : PascalSpans E a n h) (v : Fin n → E)
    (hv : ∀ r, (∑ j, pascal a n h r j * v j) = 0) (k : ℕ) (hk : k < h) :
    (∑ j : Fin n, ((a + j.val).choose k : E) * v j) = 0 := by
  obtain ⟨w, hw⟩ := hs k hk
  simp only [hw, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hv, mul_zero, Finset.sum_const_zero]
theorem proof : P1_7_1_1.c1 := by
  intro F _ s α z hs P _ hm q k
  apply Polynomial.X_pow_dvd_iff.mpr
  intro l hl
  by_cases ht : q.val + k.val ≤ l + s.J
  · let t : Offset s := ⟨l + s.J - (q.val + k.val), by omega⟩
    have ht' : t.val + q.val + k.val = l + s.J := by dsimp [t]; omega
    have hk : k.val < outputLength s t q := by unfold outputLength; omega
    rw [coeff_read s t α z P q k l hl ht']
    let v (j : JetIndex s t q) :=
      translatedCoeff α z P q (firstJet s t + j.val) (t.val + (firstJet s t + j.val) - s.J)
    apply pascal_sum_zero (hs t q) v _ k.val hk
    intro r
    have hr := congrFun (hm t) (⟨q, r⟩ : Pivot s t)
    rw [pivot_read] at hr
    exact hr
  · rw [coeff_zeroGrade]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≤ min q.val s.J := Nat.lt_succ_iff.mp j.isLt
    have hjq := hj.trans (min_le_left _ _)
    have hjJ := hj.trans (min_le_right _ _)
    have hn : ¬ q.val - j.val + k.val ≤ l := by omega
    simp [hn]
end
end P1_7_1_1_1
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_2
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "K" => P1_7_1_1.OneSeedFrac F
local notation "φ" => algebraMap (Polynomial F) K
private theorem clear_denominators (M : Matrix ι κ K) (e : ι ↪ κ)
    (he : (M.submatrix id e).det ≠ 0) :
    ∃ (A : Matrix ι κ (Polynomial F)) (b : K), b ≠ 0 ∧ A.map φ = b • M ∧
      (A.submatrix id e).det ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial F)) (fun p : ι × κ => M p.1 p.2)
  choose a ha using hb
  let A : Matrix ι κ (Polynomial F) := fun i j => a (i, j)
  have hmap : A.map φ = φ b • M := by
    apply Matrix.ext
    intro i j
    change φ (a (i, j)) = φ b * M i j
    simpa only [Algebra.smul_def] using ha (i, j)
  have hb0 : φ b ≠ 0 :=
    fun h => (nonZeroDivisors.ne_zero b.property)
      (IsFractionRing.injective (Polynomial F) K (h.trans (map_zero φ).symm))
  refine ⟨A, φ b, hb0, hmap, ?_⟩
  intro h
  have hdet : φ (A.submatrix id e).det = (φ b • M.submatrix id e).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (congrArg (fun B : Matrix ι κ K => B.submatrix id e) hmap)
  rw [h, map_zero, Matrix.det_smul] at hdet
  exact (mul_ne_zero (pow_ne_zero _ hb0) he) hdet.symm
theorem exists_split_rows (M : Matrix ι κ K)
    (hM : ∃ e : ι ↪ κ, (M.submatrix id e).det ≠ 0) :
    ∃ (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K),
      Q * T = 1 ∧ M = L * Q.map φ := by
  classical
  obtain ⟨e, he⟩ := hM
  obtain ⟨A, b, hb, hA, hminor⟩ := clear_denominators M e he
  let N := LinearMap.range A.vecMulLinear
  have hAi : Function.Injective A.vecMulLinear := by
    intro x y hxy
    apply Matrix.vecMul_injective_iff.mpr (Matrix.linearIndependent_rows_of_det_ne_zero hminor)
    exact funext fun j => congrFun hxy (e j)
  have hN : Module.finrank (Polynomial F) N = Fintype.card ι := by
    rw [LinearMap.finrank_range_of_inj hAi, Module.finrank_pi]
  obtain ⟨n, S⟩ := N.smithNormalForm (Pi.basisFun (Polynomial F) κ)
  let re : ι ≃ Fin n := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis S.bN, hN])
  let Q : Matrix ι κ (Polynomial F) := fun i => S.bM (S.f (re i))
  let T : Matrix κ ι (Polynomial F) := fun j i => S.bM.coord (S.f (re i)) (Pi.single j 1)
  have hQT : Q * T = 1 := by
    apply Matrix.ext
    intro i j
    have hsum : (∑ k : κ, Q i k • (Pi.single k 1 : κ → (Polynomial F))) = Q i := by
      funext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
    have hcoord := congrArg (S.bM.coord (S.f (re j))) hsum
    simp only [map_sum, map_smul, smul_eq_mul] at hcoord
    change (∑ k : κ, Q i k * S.bM.coord (S.f (re j)) (Pi.single k 1)) = _
    rw [hcoord]
    change S.bM.coord (S.f (re j)) (S.bM (S.f (re i))) = _
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
  have hrow (i : ι) : A i ∈ N := by
    refine ⟨Pi.single i 1, ?_⟩
    exact Matrix.single_one_vecMul i A
  let W : Matrix ι ι (Polynomial F) := fun i j => S.bN.repr ⟨A i, hrow i⟩ (re j) * S.a (re j)
  have hW : W * Q = A := by
    apply Matrix.ext
    intro i j
    have hsum := S.bN.sum_repr ⟨A i, hrow i⟩
    let l : N →ₗ[(Polynomial F)] (Polynomial F) := (LinearMap.proj j).comp N.subtype
    have hc := congrArg l hsum
    rw [Matrix.mul_apply, ← Equiv.sum_comp re.symm]
    simpa only [l, map_sum, map_smul, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.subtype_apply, W, Q, S.snf, Equiv.apply_symm_apply, ← mul_assoc,
      Pi.smul_apply, smul_eq_mul] using hc
  refine ⟨Q, T, b⁻¹ • W.map φ, hQT, ?_⟩
  have h := congrArg (fun B : Matrix ι κ (Polynomial F) => B.map φ) hW
  rw [Matrix.map_mul, hA] at h
  rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hb, one_smul]
end
end P1_7_1_1_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_2
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "K" => P1_7_1_1.OneSeedFrac F
local notation "φ" => algebraMap (Polynomial F) K
def leadingRows (Q : Matrix ι κ (Polynomial F)) (d : ι → ℕ) : Matrix ι κ F :=
  fun i j => (Q i j).coeff (d i)
omit [Fintype ι] in
private theorem no_zero_row {Q : Matrix ι κ (Polynomial F)} {T : Matrix κ ι (Polynomial F)}
    (h : Q * T = 1) (p : ι) : Q p ≠ 0 := by
  intro hp
  have hpp := congrFun (congrFun h p) p
  rw [Matrix.mul_apply, hp] at hpp
  simp at hpp
private theorem reduce_step (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (d : ι → ℕ)
    (hQT : Q * T = 1) (hdeg : ∀ r u, (Q r u).natDegree ≤ d r)
    (hbad : ¬ LinearIndependent F (leadingRows Q d).row) :
    ∃ (E : Matrix ι ι (Polynomial F)) (d' : ι → ℕ), IsUnit E.det ∧
      (∀ r u, ((E * Q) r u).natDegree ≤ d' r) ∧ (∑ r, d' r) < ∑ r, d r := by
  classical
  rw [Fintype.linearIndependent_iff] at hbad
  push Not at hbad
  obtain ⟨a, ha, i, hi⟩ := hbad
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image d hs
  have hap : a p ≠ 0 := (Finset.mem_filter.mp hp).2
  have hle (r : ι) (hr : a r ≠ 0) : d r ≤ d p :=
    hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  let c (r : ι) : (Polynomial F) := C (a r) * (Polynomial.X (R := F)) ^ (d p - d r)
  let E := (1 : Matrix ι ι (Polynomial F)).updateRow p c
  have hc : c p = C (a p) := by simp [c]
  have hE : IsUnit E.det := by
    have hrow : (∑ k, c k • (1 : Matrix ι ι (Polynomial F)) k) = c := by
      rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_one]
    change IsUnit ((1 : Matrix ι ι (Polynomial F)).updateRow p c).det
    rw [← hrow, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one, hc]
    exact (isUnit_iff_ne_zero.mpr hap).map C
  have hform : E * Q = Q.updateRow p (∑ r, c r • Q r) := by
    change (1 : Matrix ι ι (Polynomial F)).updateRow p c * Q = _
    rw [Matrix.updateRow_mul, Matrix.one_mul, Matrix.vecMul_eq_sum]
  have hbound (u : κ) : ((E * Q) p u).natDegree ≤ d p := by
    rw [hform, Matrix.updateRow_self, Finset.sum_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro r _
    by_cases hz : a r = 0
    · simp [c, hz]
    · have hr := hle r hz
      change ((C (a r) * (Polynomial.X (R := F)) ^ (d p - d r)) * Q r u).natDegree ≤ _
      rw [mul_assoc]
      have hm : ((Polynomial.X (R := F)) ^ (d p - d r) * Q r u).natDegree ≤
          (d p - d r) + d r :=
        Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow_le _) (hdeg r u)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hm.trans (by omega))
  have hcoeff (u : κ) : ((E * Q) p u).coeff (d p) = 0 := by
    rw [hform, Matrix.updateRow_self, Finset.sum_apply, Polynomial.finsetSum_coeff]
    have hA := congrFun ha u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hA
    rw [← hA]
    apply Finset.sum_congr rfl
    intro r _
    change ((C (a r) * (Polynomial.X (R := F)) ^ (d p - d r)) * Q r u).coeff (d p) =
      a r * (Q r u).coeff (d r)
    rw [mul_assoc, Polynomial.coeff_C_mul]
    by_cases hz : a r = 0
    · simp [hz]
    · congr 1
      have hr := hle r hz
      have heq : d r + (d p - d r) = d p := by omega
      exact (congrArg (((Polynomial.X (R := F)) ^ (d p - d r) * Q r u).coeff) heq.symm).trans
        (Polynomial.coeff_X_pow_mul _ _ _)
  have hpos : 0 < d p := by
    by_contra! hp0
    have heq : d p = 0 := Nat.eq_zero_of_le_zero hp0
    have hright : (E * Q) * (T * E⁻¹) = 1 := by
      rw [Matrix.mul_assoc E, ← Matrix.mul_assoc Q, hQT, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hE]
    apply no_zero_row hright p
    funext u
    have hdeg0 : ((E * Q) p u).natDegree ≤ 0 := heq ▸ hbound u
    have hz : ((E * Q) p u).coeff 0 = 0 := heq ▸ hcoeff u
    change ((E * Q) p u) = 0
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg0, hz, map_zero]
  let d' := Function.update d p (d p - 1)
  refine ⟨E, d', hE, ?_, ?_⟩
  · intro r u
    by_cases hr : r = p
    · subst r
      change ((E * Q) p u).natDegree ≤ Function.update d p (d p - 1) p
      rw [Function.update_self]
      exact Polynomial.natDegree_le_pred (hbound u) (hcoeff u)
    · rw [hform, Matrix.updateRow_ne hr]
      change (Q r u).natDegree ≤ Function.update d p (d p - 1) r
      rw [Function.update_of_ne hr]
      exact hdeg r u
  · apply Finset.sum_lt_sum
    · intro r _
      by_cases hr : r = p
      · simp [d', hr]
      · simp [d', Function.update_of_ne hr]
    · exact ⟨p, Finset.mem_univ p, by simpa [d'] using Nat.sub_lt hpos (by decide : 0 < 1)⟩
theorem exists_reduced_rows (M : Matrix ι κ K)
    (hM : ∃ (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K),
      Q * T = 1 ∧ M = L * Q.map φ) :
    ∃ (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K) (d : ι → ℕ),
      Q * T = 1 ∧ M = L * Q.map φ ∧
      (∀ r u, (Q r u).natDegree ≤ d r) ∧ LinearIndependent F (leadingRows Q d).row := by
  classical
  let P (n : ℕ) :=
    ∃ (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K) (d : ι → ℕ),
      Q * T = 1 ∧ M = L * Q.map φ ∧ (∀ r u, (Q r u).natDegree ≤ d r) ∧ (∑ r, d r) = n
  have hP : ∃ n, P n := by
    obtain ⟨Q, T, L, hQT, hL⟩ := hM
    let d (i : ι) := Finset.univ.sup (fun u : κ => (Q i u).natDegree)
    exact ⟨_, Q, T, L, d, hQT, hL, fun r u => Finset.le_sup (f := fun v : κ => (Q r v).natDegree) (Finset.mem_univ u), rfl⟩
  obtain ⟨Q, T, L, d, hQT, hL, hdeg, hn⟩ := Nat.find_spec hP
  refine ⟨Q, T, L, d, hQT, hL, hdeg, ?_⟩
  by_contra hbad
  obtain ⟨E, d', hE, hdeg', hlt⟩ := reduce_step Q T d hQT hdeg hbad
  let V := E⁻¹
  have hEV : E * V = 1 := Matrix.mul_nonsing_inv _ hE
  have hVE : V * E = 1 := Matrix.nonsing_inv_mul _ hE
  have hnew : P (∑ i, d' i) := by
    refine ⟨E * Q, T * V, L * V.map φ, d', ?_, ?_, hdeg', rfl⟩
    · rw [Matrix.mul_assoc E, ← Matrix.mul_assoc Q, hQT, Matrix.one_mul, hEV]
    · rw [Matrix.map_mul, Matrix.mul_assoc L, ← Matrix.mul_assoc (V.map φ),
        ← Matrix.map_mul, hVE, Matrix.map_one _ (map_zero φ) (map_one φ),
        Matrix.one_mul, hL]
  exact (not_lt_of_ge (Nat.find_min' hP hnew)) (hn ▸ hlt)
end
end P1_7_1_1_2
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1_2
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable {F ι κ : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "K" => P1_7_1_1.OneSeedFrac F
local notation "φ" => algebraMap (Polynomial F) K
omit [Fintype ι] in
private theorem coeff_weighted_prod {s : Finset ι} (p : ι → (Polynomial F)) (d : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h i (Finset.mem_insert_self _ _))]
    · exact congrArg ((p i).coeff (d i) * ·) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    · exact (Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem exists_full_minor (B : Matrix ι κ F) (hB : LinearIndependent F B.row) :
    ∃ e : ι ↪ κ, (B.submatrix id e).det ≠ 0 := by
  classical
  have hr : B.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hB]
  obtain ⟨α, a, ha, hspan, hli⟩ := exists_linearIndependent' F B.col
  let : Finite α := Finite.of_injective a ha
  let : Fintype α := Fintype.ofFinite α
  have hc : Fintype.card ι = Fintype.card α := by
    rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_cols, hr]
  let u := Fintype.equivOfCardEq hc
  let e : ι ↪ κ := u.toEmbedding.trans ⟨a, ha⟩
  have hli' : LinearIndependent F (B.submatrix id e).col := hli.comp u u.injective
  exact ⟨e, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hli')).ne_zero⟩
theorem exists_minor_of_degree_sum (Q : Matrix ι κ (Polynomial F)) (d : ι → ℕ)
    (hdeg : ∀ r u, (Q r u).natDegree ≤ d r)
    (hlead : LinearIndependent F (leadingRows Q d).row) :
    ∃ e : ι ↪ κ, (Q.submatrix id e).det ≠ 0 ∧ (∑ r, d r) ≤ (Q.submatrix id e).det.natDegree := by
  obtain ⟨e, he⟩ := exists_full_minor (leadingRows Q d) hlead
  have hcoeff :
      (Q.submatrix id e).det.coeff (∑ r, d r) = ((leadingRows Q d).submatrix id e).det := by
    rw [← Matrix.det_transpose (Q.submatrix id e), ← Matrix.det_transpose ((leadingRows Q d).submatrix id e),
      Matrix.det_apply', Matrix.det_apply', Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← map_intCast (C : F →+* (Polynomial F)), Polynomial.coeff_C_mul]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, leadingRows]
    rw [coeff_weighted_prod _ d (fun i _ => hdeg i (e (σ i)))]
  have hne : (Q.submatrix id e).det.coeff (∑ r, d r) ≠ 0 := hcoeff.trans_ne he
  exact ⟨e, fun hz => hne (by rw [hz, Polynomial.coeff_zero]), Polynomial.le_natDegree_of_ne_zero hne⟩
private theorem det_rectangular_mul {R : Type} [CommRing R]
    (Q : Matrix ι κ R) (T : Matrix κ ι R) :
    (Q * T).det = ∑ f : ι → κ, (∏ j, T (f j) j) * (Q.submatrix id f).det := by
  classical
  calc
    (Q * T).det = ∑ f : ι → κ, ∑ σ : Equiv.Perm ι,
        (↑↑(Equiv.Perm.sign σ) : R) * ∏ i, Q (σ i) (f i) * T (f i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
        Finset.mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Matrix.det_apply', Finset.mul_sum, Matrix.submatrix_apply, id_eq,
        Finset.prod_mul_distrib, mul_comm, mul_assoc]
private theorem scale_polynomial (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F))
    (hQT : Q * T = 1) (t : K)
    (h : ∀ f : ι → κ, ∃ g : (Polynomial F), φ g = t * φ (Q.submatrix id f).det) :
    ∃ g : (Polynomial F), φ g = t := by
  classical
  choose g hg using h
  refine ⟨∑ f : ι → κ, (∏ j, T (f j) j) * g f, ?_⟩
  have hh := det_rectangular_mul Q T
  rw [hQT, Matrix.det_one] at hh
  have he := congrArg φ hh
  simp only [map_one, map_sum, map_mul] at he
  simp only [map_sum, map_mul, hg]
  calc
    _ = t * ∑ f : ι → κ, φ (∏ j, T (f j) j) * φ (Q.submatrix id f).det := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => mul_left_comm _ _ _
    _ = t := by rw [← he, mul_one]
theorem minor_degree_le (M : Matrix ι κ K) (D : ℕ)
    (Q : Matrix ι κ (Polynomial F)) (T : Matrix κ ι (Polynomial F)) (L : Matrix ι ι K)
    (hQT : Q * T = 1) (hM : M = L * Q.map φ) (hb : P1_7_1_1.BoundedMinors M D)
    (e : ι ↪ κ) (he : (Q.submatrix id e).det ≠ 0) :
    (Q.submatrix id e).det.natDegree ≤ D := by
  classical
  obtain ⟨⟨e₀, he₀⟩, scale, hscale, hminors⟩ := hb
  have hdet (f : ι → κ) :
      (M.submatrix id f).det = L.det * φ (Q.submatrix id f).det := by
    rw [hM, Matrix.submatrix_mul _ _ id id f Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.det_mul, RingHom.map_det]
    rfl
  have hL : L.det ≠ 0 := by
    intro hz
    exact he₀ (by rw [hdet, hz, zero_mul])
  have hall (f : ι → κ) : ∃ g : (Polynomial F), φ g = (scale * L.det) * φ (Q.submatrix id f).det := by
    by_cases hf : Function.Injective f
    · let e' : ι ↪ κ := ⟨f, hf⟩
      obtain ⟨g, _, hg⟩ := hminors e'
      change φ g = scale * (M.submatrix id f).det at hg
      rw [hdet, ← mul_assoc] at hg
      exact ⟨g, hg⟩
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
      have hz : (Q.submatrix id f).det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun u => congrArg (Q u) hij)
      exact ⟨0, by rw [hz, map_zero, mul_zero]⟩
  obtain ⟨p, hp⟩ := scale_polynomial Q T hQT (scale * L.det) hall
  have hp0 : p ≠ 0 := by
    intro hz
    exact (mul_ne_zero hscale hL) (by rw [← hp, hz, map_zero])
  obtain ⟨g, hg, hge⟩ := hminors e
  have hmul : g = p * (Q.submatrix id e).det := by
    apply IsFractionRing.injective (Polynomial F) K
    rw [hge, hdet, map_mul, hp, mul_assoc]
  rw [hmul, Polynomial.natDegree_mul hp0 he] at hg
  exact (Nat.le_add_left _ _).trans hg
end
end P1_7_1_1_2
end
section
set_option autoImplicit false
namespace P1_7_1_1_2
open scoped BigOperators
theorem proof : P1_7_1_1.c2 := by
  intro F ι κ _ _ _ _ M D hM
  obtain ⟨Q, T, L, d, hQT, hL, hdeg, hlead⟩ :=
    exists_reduced_rows M (exists_split_rows M hM.1)
  obtain ⟨e, he, hd⟩ := exists_minor_of_degree_sum Q d hdeg hlead
  exact ⟨Q, L, d, hL, hdeg, hd.trans (minor_degree_le M D Q T L hQT hL hM e he)⟩
end P1_7_1_1_2
end
section
namespace P1_7_1_2
open Finset
open K1_14 (Shape shapeSum)
open P1_7_1 (nodeRows)
open scoped BigOperators
open K1_14_5 (shape_sum_flip)
private def atNode (m J q j : ℕ) : ℕ := m + min q J - (q + 2*j)
private def twiceGrade (k i : ℕ) : ℕ :=
  k*(k+1) + (6*k+2)*i + 8*i*i
def sixPerNode (k J : ℕ) : ℕ :=
  3*(J+1)*k*(k+1) + 3*(3*k+1)*J*(J+1) + 4*J*(J+1)*(2*J+1)
private theorem twice_descending (d : ℕ) :
    2 * (∑ i ∈ range d, (d-i)) = d*(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, mul_add, ih]
    ring
private theorem three_grade_sum (k J : ℕ) :
    3 * (∑ i ∈ range (J+1), twiceGrade k i) = sixPerNode k J := by
  induction J with
  | zero => simp [twiceGrade, sixPerNode, mul_assoc]
  | succ J ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold twiceGrade sixPerNode
    ring
private theorem twice_at_derivative {m B J j : ℕ} (hm : 2*J ≤ m)
    (hB : m+J ≤ B+1) (hj : j ≤ J) :
    2 * (∑ q ∈ Ico j (B+1), atNode m J q j) = twiceGrade (m-2*J) (J-j) := by
  let d := m - 2*j
  have hhead : (∑ q ∈ Ico j J, atNode m J q j) = (J-j)*d := by
    calc
      _ = ∑ _q ∈ Ico j J, d := by
        apply sum_congr rfl
        intro q hq
        unfold atNode
        rw [min_eq_left (mem_Ico.mp hq).2.le]
        dsimp [d]
        omega
      _ = _ := by simp [Nat.card_Ico]
  have htail : (∑ q ∈ Ico J (B+1), atNode m J q j) =
      ∑ i ∈ range d, (d-i) := by
    rw [sum_Ico_eq_sum_range]
    calc
      _ = ∑ i ∈ range (B+1-J), (d-i) := by
        apply sum_congr rfl
        intro i _
        unfold atNode
        rw [min_eq_right (by omega : J ≤ J+i)]
        dsimp [d]
        omega
      _ = _ := by
        symm
        apply sum_subset (range_mono (show d ≤ B+1-J by dsimp [d]; omega))
        intro i _ hi
        have hdi : d ≤ i := by simpa only [mem_range, not_lt] using hi
        exact Nat.sub_eq_zero_of_le hdi
  rw [← sum_Ico_consecutive (atNode m J · j) hj (show J ≤ B+1 by omega),
    hhead, htail, mul_add, twice_descending]
  have hd : d = (m-2*J) + 2*(J-j) := by dsimp [d]; omega
  rw [hd]
  unfold twiceGrade
  ring
theorem six_nodeRows (s : Shape) (hm : 2*s.J ≤ s.m) (hB : s.m+s.J ≤ s.B+1) :
    6 * nodeRows s = 262144 * sixPerNode (s.m-2*s.J) s.J := by
  change 6 * (262144 * shapeSum s (fun q j => atNode s.m s.J q j)) = _
  unfold shapeSum
  rw [shape_sum_flip]
  let f (j : ℕ) := ∑ q ∈ Ico j (s.B+1), atNode s.m s.J q j
  let k := s.m-2*s.J
  change 6 * (262144 * (∑ j ∈ range (s.J+1), f j)) = 262144 * sixPerNode k s.J
  calc
    _ = 262144 * (3 * (2 * ∑ j ∈ range (s.J+1), f j)) := by ring
    _ = 262144 * (3 * ∑ j ∈ range (s.J+1), twiceGrade k (s.J-j)) := by
      rw [mul_sum]
      refine congrArg (fun n : ℕ => 262144 * (3*n)) (sum_congr rfl fun j hj => ?_)
      exact twice_at_derivative hm hB (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = _ := by
      have hreflect : (∑ j ∈ range (s.J+1), twiceGrade k (s.J-j)) =
          ∑ j ∈ range (s.J+1), twiceGrade k j := by
        simpa only [Nat.add_sub_cancel] using sum_range_reflect (twiceGrade k) (s.J+1)
      rw [hreflect, three_grade_sum]
end P1_7_1_2
end
section
namespace P1_7_1_3
open P1 (HighBand)
open P1_7 (Bank terminal stages)
def ramp (a q : ℕ) : ℕ := q + 1 - a
def low (J t : ℕ) : ℕ := J - t
def high (B J t : ℕ) : ℕ := min J (B + 2*J - 1 - t)
def width (B J t : ℕ) : ℕ := high B J t + 1 - low J t
def edge (B J t : ℕ) : ℕ := B + 2*J - t
def peak (B J t : ℕ) : ℕ :=
  min (width B J t) ((edge B J t - low J t + 1) / 2)
def productSum6 (n a b : ℕ) : ℕ :=
  6*n*a*b + 3*(a+b)*n*(n-1) + n*(n-1)*(2*(n-1)+1)
def rampCount6 (N a : ℕ) : ℕ :=
  let n := N-a
  3*n*(n+1)
def rampWeight6 (N a : ℕ) : ℕ := productSum6 (N-a) a 1
def rampExcess6 (N k a : ℕ) : ℕ :=
  let s := max (k+1) a
  productSum6 (N-s) (s-k) (s+1-a)
def pivotVolume6 (B J t : ℕ) (stat : ℕ → ℕ) : ℕ :=
  let a := low J t
  let e := edge B J t
  let h := peak B J t
  stat a + stat (e+1) - (stat (a+h) + stat (e+1-h))
def columnVolume6 (B J t : ℕ) (stat : ℕ → ℕ) : ℕ :=
  let a := low J t
  stat a - stat (a + width B J t)
def pivotRank6 (B J t : ℕ) : ℕ := pivotVolume6 B J t (rampCount6 (B+1))
def pivotWeight6 (B J t : ℕ) : ℕ := pivotVolume6 B J t (rampWeight6 (B+1))
def excess6 (B J t k : ℕ) : ℕ := columnVolume6 B J t (rampExcess6 (B+1) k)
def triangularCut (omitted : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo+1 < hi then
      let mid := (lo+hi)/2
      if mid*(mid+1) ≤ 2*omitted then triangularCut omitted fuel mid hi
      else triangularCut omitted fuel lo mid
    else lo
def threshold (B J t : ℕ) : ℕ :=
  let R := pivotRank6 B J t / 6
  let w := width B J t
  let h := high B J t
  if R ≤ w * (B+1-h) then B - (R-1)/w else
    let omitted := columnVolume6 B J t (rampCount6 (B+1)) / 6 - R
    min B (low J t + triangularCut omitted 16 0 (w+1))
def offsetEstimate (B J t : ℕ) : ℕ :=
  let k := threshold B J t
  (pivotRank6 B J t * k + excess6 B J t k - pivotWeight6 B J t) / 6
def evaluate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => evaluate f n + f n
def blockEstimate (B J start length : ℕ) : ℕ :=
  evaluate (fun i => offsetEstimate B J (start+i)) length
def momentEstimate (B J : ℕ) : ℕ := blockEstimate B J J (B+J)
end P1_7_1_3
end
section
namespace P1_7_1_3
open Finset P1_7_1
private theorem product_sum (n a b : ℕ) :
    6 * (∑ i ∈ range n, (a+i)*(b+i)) = productSum6 n a b := by
  induction n with
  | zero => simp [productSum6]
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    cases n with
    | zero => simp [productSum6, Nat.mul_assoc]
    | succ m => simp only [productSum6, Nat.succ_sub_one]; ring
private theorem count_sum (n : ℕ) :
    6 * (∑ i ∈ range n, (i+1)) = 3*n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.mul_add, ih]; ring
theorem sum_after (f : ℕ → ℕ) (N s : ℕ) (hz : ∀ q < s, f q = 0) :
    (∑ q ∈ range N, f q) = ∑ i ∈ range (N-s), f (s+i) := by
  by_cases h : s ≤ N
  · conv_lhs => rw [← Nat.add_sub_of_le h, sum_range_add]
    rw [sum_eq_zero (fun q hq => hz q (mem_range.mp hq)), zero_add]
  · rw [Nat.sub_eq_zero_of_le (by omega : N ≤ s), sum_range_zero]
    exact sum_eq_zero fun q hq => hz q (by have := mem_range.mp hq; omega)
theorem ramp_count (N a : ℕ) :
    6 * (∑ q ∈ range N, ramp a q) = rampCount6 N a := by
  rw [sum_after (ramp a) N a (fun q hq => by unfold ramp; omega)]
  unfold rampCount6
  rw [← count_sum]
  congr 1
  exact sum_congr rfl fun i _ => by unfold ramp; omega
private theorem ramp_weight (N a : ℕ) :
    6 * (∑ q ∈ range N, q * ramp a q) = rampWeight6 N a := by
  rw [sum_after (fun q => q * ramp a q) N a
    (fun q hq => by rw [show ramp a q = 0 by unfold ramp; omega, mul_zero])]
  unfold rampWeight6
  rw [← product_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [show ramp a (a+i) = 1+i by unfold ramp; omega]
private theorem ramp_excess (N k a : ℕ) :
    6 * (∑ q ∈ range N, (q-k) * ramp a q) = rampExcess6 N k a := by
  let s := max (k+1) a
  have hs₁ : k+1 ≤ s := le_max_left _ _
  have hs₂ : a ≤ s := le_max_right _ _
  have hz (q : ℕ) (hq : q < s) : (q-k) * ramp a q = 0 := by
    by_cases h : q ≤ k
    · rw [Nat.sub_eq_zero_of_le h, zero_mul]
    · rw [show ramp a q = 0 by dsimp [s, ramp] at *; omega, mul_zero]
  rw [sum_after _ N s hz]
  change _ = productSum6 (N-s) (s-k) (s+1-a)
  rw [← product_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [show s+i-k = s-k+i by omega, show ramp a (s+i) = s+1-a+i by unfold ramp; omega]
private theorem column_row (B J t q : ℕ) :
    columnCount B J t q + ramp (low J t + width B J t) q = ramp (low J t) q := by
  unfold columnCount ramp width low high
  dsimp only
  omega
private theorem pivot_row (B J t q : ℕ) :
    pivotCount B J t q + ramp (low J t + peak B J t) q +
      ramp (edge B J t + 1 - peak B J t) q =
        ramp (low J t) q + ramp (edge B J t + 1) q := by
  have hc := column_row B J t q
  let a := low J t
  let e := edge B J t
  let w := width B J t
  let h := peak B J t
  change columnCount B J t q + ramp (a+w) q = ramp a q at hc
  have hae : a ≤ e := by dsimp [a, e, low, edge]; omega
  have hh : h = min w ((e-a+1)/2) := rfl
  have hp : pivotCount B J t q = min (columnCount B J t q) (e-q) := by
    unfold pivotCount
    rw [show B + 2*J - (t+q) = e-q by dsimp [e, edge]; omega]
  change pivotCount B J t q + ramp (a+h) q + ramp (e+1-h) q =
    ramp a q + ramp (e+1) q
  simp only [ramp] at hc ⊢
  by_cases hq : q < a+h
  · omega
  · by_cases hq' : q < e+1-h
    · omega
    · omega
private theorem pivot_volume (B J t : ℕ) (f stat : ℕ → ℕ)
    (hs : ∀ a, stat a = 6 * (∑ q ∈ range (B+1), f q * ramp a q)) :
    6 * (∑ q ∈ range (B+1), f q * pivotCount B J t q) = pivotVolume6 B J t stat := by
  unfold pivotVolume6
  simp only [hs]
  have heq :
      (∑ q ∈ range (B+1), (f q * pivotCount B J t q + f q * ramp (low J t + peak B J t) q +
        f q * ramp (edge B J t + 1 - peak B J t) q)) =
      ∑ q ∈ range (B+1), (f q * ramp (low J t) q + f q * ramp (edge B J t + 1) q) := by
    apply sum_congr rfl
    intro q _
    simp only [← Nat.mul_add, pivot_row]
  simp only [sum_add_distrib] at heq
  omega
theorem column_volume (B J t : ℕ) (f stat : ℕ → ℕ)
    (hs : ∀ a, stat a = 6 * (∑ q ∈ range (B+1), f q * ramp a q)) :
    6 * (∑ q ∈ range (B+1), f q * columnCount B J t q) = columnVolume6 B J t stat := by
  unfold columnVolume6
  simp only [hs]
  have heq :
      (∑ q ∈ range (B+1), (f q * columnCount B J t q + f q * ramp (low J t + width B J t) q)) =
      ∑ q ∈ range (B+1), f q * ramp (low J t) q := by
    apply sum_congr rfl
    intro q _
    rw [← Nat.mul_add, column_row]
  simp only [sum_add_distrib] at heq
  omega
theorem pivot_rank (B J t : ℕ) :
    6 * (∑ q ∈ range (B+1), pivotCount B J t q) = pivotRank6 B J t := by
  simpa only [one_mul, pivotRank6] using
    pivot_volume B J t (fun _ => 1) (rampCount6 (B+1))
      (fun a => by simpa only [one_mul] using (ramp_count (B+1) a).symm)
theorem pivot_weight (B J t : ℕ) :
    6 * (∑ q ∈ range (B+1), q * pivotCount B J t q) = pivotWeight6 B J t :=
  pivot_volume B J t id (rampWeight6 (B+1)) (fun a => (ramp_weight (B+1) a).symm)
theorem column_excess (B J t k : ℕ) :
    6 * (∑ q ∈ range (B+1), (q-k) * columnCount B J t q) = excess6 B J t k :=
  column_volume B J t (fun q => q-k) (rampExcess6 (B+1) k)
    (fun a => (ramp_excess (B+1) k a).symm)
private theorem threshold_le (B J t : ℕ) : threshold B J t ≤ B := by
  dsimp only [threshold]
  split
  · exact Nat.sub_le _ _
  · exact min_le_left _ _
theorem offset_bound (B J t : ℕ) : offsetMoment B J t ≤ offsetEstimate B J t := by
  let k := threshold B J t
  let R := ∑ q ∈ range (B+1), pivotCount B J t q
  let W := ∑ q ∈ range (B+1), q * pivotCount B J t q
  let E := ∑ q ∈ range (B+1), (q-k) * columnCount B J t q
  have hk : k ∈ range (B+1) := mem_range.mpr (Nat.lt_succ_of_le (threshold_le B J t))
  have htop : largestGradeSum B J t R ≤ R*k + E := by
    unfold largestGradeSum
    exact inf'_le _ hk
  change largestGradeSum B J t R - W ≤
    (pivotRank6 B J t * k + excess6 B J t k - pivotWeight6 B J t) / 6
  rw [← pivot_rank, ← pivot_weight, ← column_excess]
  change largestGradeSum B J t R - W ≤ (6*R*k + 6*E - 6*W) / 6
  rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.sub_le_sub_right htop W
theorem evaluate_eq (f : ℕ → ℕ) (n : ℕ) : evaluate f n = ∑ t ∈ range n, f t := by
  induction n with
  | zero => simp [evaluate]
  | succ n ih => rw [evaluate, sum_range_succ, ih]
private theorem offset_zero (B J t : ℕ) (ht : t < J) : offsetMoment B J t = 0 := by
  have hp (q : ℕ) (hq : q ∈ range (B+1)) : pivotCount B J t q = columnCount B J t q := by
    have hq' := mem_range.mp hq
    have hc : columnCount B J t q ≤ t+1 := by
      dsimp only [columnCount]
      omega
    exact min_eq_left (hc.trans (by omega))
  unfold offsetMoment
  dsimp only
  apply Nat.sub_eq_zero_of_le
  calc
    _ ≤ (∑ q ∈ range (B+1), pivotCount B J t q)*0 +
        ∑ q ∈ range (B+1), (q-0) * columnCount B J t q := by
      unfold largestGradeSum
      exact inf'_le _ (mem_range.mpr (Nat.zero_lt_succ B))
    _ = _ := by
      simp only [mul_zero, Nat.sub_zero, zero_add]
      exact sum_congr rfl fun q hq => congrArg (q * ·) (hp q hq).symm
theorem grouped_bound (B J : ℕ) : groupedPoleMoment B J ≤ momentEstimate B J := by
  rw [momentEstimate, blockEstimate, evaluate_eq, groupedPoleMoment,
    show B+2*J = J+(B+J) by omega, sum_range_add,
    sum_eq_zero (fun t ht => offset_zero B J t (mem_range.mp ht)), zero_add]
  exact sum_le_sum fun t _ => offset_bound B J (J+t)
theorem evaluate_append {f : ℕ → ℕ} {a b n x y z : ℕ}
    (ha : evaluate f a = x) (hb : evaluate (fun t => f (a+t)) b = y)
    (hn : a+b = n) (hz : x+y = z) : evaluate f n = z := by
  rw [← hn, ← hz]
  have h := sum_range_add f a b
  simp only [← evaluate_eq] at h
  exact h.trans (congrArg₂ (· + ·) ha hb)
theorem block_append {B J start next a b n x y z : ℕ}
    (ha : blockEstimate B J start a = x) (hb : blockEstimate B J next b = y)
    (hs : start+a = next) (hn : a+b = n) (hz : x+y = z) :
    blockEstimate B J start n = z := by
  unfold blockEstimate at *
  rw [← hs] at hb
  exact evaluate_append ha (by simpa only [Nat.add_assoc] using hb) hn hz
end P1_7_1_3
end
section
namespace P1_7_1_3_2
open P1_7_1_3 (blockEstimate block_append momentEstimate)
def CheckedBlocks (B J : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | start, (length, total) :: rest =>
    blockEstimate B J start length = total ∧ CheckedBlocks B J (start + length) rest
private theorem block_total {B J : ℕ} (blocks : List (ℕ × ℕ)) (start : ℕ)
    (checked : CheckedBlocks B J start blocks) :
    blockEstimate B J start (blocks.map Prod.fst).sum = (blocks.map Prod.snd).sum := by
  induction blocks generalizing start with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨length, total⟩ := head
    exact block_append checked.1 (ih _ checked.2) rfl rfl rfl
theorem moment_from_blocks {B J total : ℕ} (blocks : List (ℕ × ℕ))
    (checked : CheckedBlocks B J J blocks)
    (length_eq : (blocks.map Prod.fst).sum = B + J)
    (total_eq : (blocks.map Prod.snd).sum = total) :
    momentEstimate B J = total := by
  rw [momentEstimate, ← length_eq, ← total_eq]
  exact block_total blocks J checked
class ExactMoment (B J total : ℕ) : Prop where
  eq_moment : momentEstimate B J = total
end P1_7_1_3_2
end
section
namespace P1_7_1_3_2
set_option maxRecDepth 4096
scoped instance : ExactMoment 500 105 1700679003 where
  eq_moment := by
    refine moment_from_blocks
      [(128,144037782),(128,567478208),(128,637814720),(128,319210721),
      (93,32137572)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 501 105 1711611949 where
  eq_moment := by
    refine moment_from_blocks
      [(128,144393518),(128,569377728),(128,641450944),(128,323182467),
      (94,33207292)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 521 117 2110154682 where
  eq_moment := by
    refine moment_from_blocks
      [(128,152229145),(128,646266176),(128,776764736),(128,455019674),
      (126,79874951)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 523 117 2136298939 where
  eq_moment := by
    refine moment_from_blocks
      [(128,152944225),(128,650314048),(128,784679232),(128,464485709),
      (128,83875725)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 535 112 2221379895 where
  eq_moment := by
    refine moment_from_blocks
      [(128,157045140),(128,658437440),(128,804697408),(128,501243104),
      (128,99930187),(7,26616)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 546 113 2387645191 where
  eq_moment := by
    refine moment_from_blocks
      [(128,161023860),(128,683587776),(128,852621504),(128,560448099),
      (128,129579472),(19,384480)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 547 109 2335147916 where
  eq_moment := by
    refine moment_from_blocks
      [(128,161134435),(128,671528000),(128,832828480),(128,546827594),
      (128,122589587),(16,239820)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 552 116 2523691858 where
  eq_moment := by
    refine moment_from_blocks
      [(128,163284615),(128,705699072),(128,893558016),(128,605669194),
      (128,154329076),(28,1151885)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 572 120 2904427648 where
  eq_moment := by
    refine moment_from_blocks
      [(128,170524574),(128,759701888),(128,997597568),(128,735310082),
      (128,234301265),(52,6992271)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 577 129 3158702492 where
  eq_moment := by
    refine moment_from_blocks
      [(128,172350880),(128,798366400),(128,1074191040),(128,813443001),
      (128,286344633),(66,14006538)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 578 117 2944634929 where
  eq_moment := by
    refine moment_from_blocks
      [(128,172608925),(128,761630528),(128,1002327872),(128,752644119),
      (128,247118139),(55,8305346)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 578 129 3176332897 where
  eq_moment := by
    refine moment_from_blocks
      [(128,172708640),(128,800496320),(128,1078450880),(128,819433681),
      (128,290590600),(67,14652776)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 580 119 3017027973 where
  eq_moment := by
    refine moment_from_blocks
      [(128,173369590),(128,772688640),(128,1023363840),(128,775246907),
      (128,262158826),(59,10200170)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 591 124 3308696108 where
  eq_moment := by
    refine moment_from_blocks
      [(128,177354875),(128,812312000),(128,1101080000),(128,868637578),
      (128,328555618),(75,20756037)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 597 126 3460443224 where
  eq_moment := by
    refine moment_from_blocks
      [(128,179505610),(128,831445632),(128,1139399296),(128,916997523),
      (128,365008090),(83,28087073)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 598 125 3457603226 where
  eq_moment := by
    refine moment_from_blocks
      [(128,179861955),(128,830265408),(128,1136826432),(128,916910704),
      (128,365601387),(83,28137340)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 607 139 3938005884 where
  eq_moment := by
    refine moment_from_blocks
      [(128,183083680),(128,891468085),(128,1268686720),(128,1061576997),
      (128,475434639),(106,57755763)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 609 128 3734056387 where
  eq_moment := by
    refine moment_from_blocks
      [(128,183799200),(128,863305152),(128,1203584448),(128,1003805395),
      (128,434638067),(97,44924125)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
end P1_7_1_3_2
end
section
namespace P1_7_1_3_2
set_option maxRecDepth 4096
scoped instance : ExactMoment 612 121 3630535593 where
  eq_moment := by
    refine moment_from_blocks
      [(128,184845250),(128,845461952),(128,1166277056),(128,975711462),
      (128,418227357),(93,40012516)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 613 121 3649568203 where
  eq_moment := by
    refine moment_from_blocks
      [(128,185202954),(128,847523264),(128,1170337216),(128,981727130),
      (128,423442731),(94,41334908)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 617 127 3870016120 where
  eq_moment := by
    refine moment_from_blocks
      [(128,186661280),(128,876941312),(128,1230311424),(128,1047177034),
      (128,473263516),(104,55661554)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 621 139 4237643334 where
  eq_moment := by
    refine moment_from_blocks
      [(128,188092320),(128,922329405),(128,1331657600),(128,1154779018),
      (128,556283521),(120,84501470)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 634 132 4351456177 where
  eq_moment := by
    refine moment_from_blocks
      [(128,192743200),(128,929702719),(128,1339363200),(128,1191222484),
      (128,599015438),(126,99409136)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 662 139 5203785784 where
  eq_moment := by
    refine moment_from_blocks
      [(128,202760480),(128,1012708985),(128,1516072320),(128,1432350080),
      (128,830129570),(128,207552923),(33,2211426)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 662 149 5491466699 where
  eq_moment := by
    refine moment_from_blocks
      [(128,202760480),(128,1040567045),(128,1591483200),(128,1514068800),
      (128,893654100),(128,244219046),(43,4714028)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 665 139 5279846034 where
  eq_moment := by
    refine moment_from_blocks
      [(128,203833760),(128,1019322125),(128,1529566080),(128,1452725120),
      (128,852255965),(128,219295492),(36,2847492)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 674 140 5543427992 where
  eq_moment := by
    refine moment_from_blocks
      [(128,207053600),(128,1042265009),(128,1578062976),(128,1522619520),
      (128,926834473),(128,260764188),(46,5828226)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 675 140 5569859382 where
  eq_moment := by
    refine moment_from_blocks
      [(128,207411360),(128,1044476175),(128,1582584000),(128,1529450688),
      (128,934549636),(128,265178067),(47,6209456)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 686 138 5800691370 where
  eq_moment := by
    refine moment_from_blocks
      [(128,211346720),(128,1062371996),(128,1615682624),(128,1586076736),
      (128,1007022200),(128,307734158),(56,10456936)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 726 153 7540240839 where
  eq_moment := by
    refine moment_from_blocks
      [(128,225657120),(128,1196811466),(128,1928242624),(128,2015290816),
      (128,1469051275),(128,625151582),(111,80035956)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 734 165 8281195601 where
  eq_moment := by
    refine moment_from_blocks
      [(128,228519200),(128,1244003969),(128,2067127616),(128,2199035200),
      (128,1649353090),(128,762657762),(128,130493632),(3,5132)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 740 167 8580372579 where
  eq_moment := by
    refine moment_from_blocks
      [(128,230665760),(128,1262245730),(128,2113698048),(128,2266462464),
      (128,1726864884),(128,824321763),(128,155995520),(11,118410)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 776 163 9809476816 where
  eq_moment := by
    refine moment_from_blocks
      [(128,243545120),(128,1337858951),(128,2261641344),(128,2502125696),
      (128,2055573998),(128,1110845387),(128,292335874),(43,5550446)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 779 173 10401501082 where
  eq_moment := by
    refine moment_from_blocks
      [(128,244618400),(128,1366300947),(128,2364345408),(128,2642299968),
      (128,2192053949),(128,1223114534),(128,356838378),(56,11929498)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 781 178 10721014375 where
  eq_moment := by
    refine moment_from_blocks
      [(128,245333920),(128,1380003801),(128,2416574464),(128,2715713536),
      (128,2266117448),(128,1285945362),(128,394514228),(63,16811616)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 782 178 10765253509 where
  eq_moment := by
    refine moment_from_blocks
      [(128,245691680),(128,1382396018),(128,2421878592),(128,2723950400),
      (128,2277127269),(128,1296134164),(128,400457082),(64,17618304)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
end P1_7_1_3_2
end
section
namespace P1_7_1_3_2
set_option maxRecDepth 4096
scoped instance : ExactMoment 783 165 10192726271 where
  eq_moment := by
    refine moment_from_blocks
      [(128,246049440),(128,1358944053),(128,2314921792),(128,2580096832),
      (128,2149468958),(128,1194949591),(128,338612451),(52,9683154)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 784 164 10186247915 where
  eq_moment := by
    refine moment_from_blocks
      [(128,246407200),(128,1358949795),(128,2310908160),(128,2575837440),
      (128,2149048385),(128,1196318864),(128,339082164),(52,9695907)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 792 167 10673329627 where
  eq_moment := by
    refine moment_from_blocks
      [(128,249269280),(128,1384644162),(128,2378713344),(128,2674608384),
      (128,2266006484),(128,1302457939),(128,400572546),(63,17057488)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 808 165 11274483946 where
  eq_moment := by
    refine moment_from_blocks
      [(128,254993440),(128,1417586953),(128,2441347392),(128,2774516032),
      (128,2411430208),(128,1452816319),(128,490659052),(77,31134550)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 821 188 13132884772 where
  eq_moment := by
    refine moment_from_blocks
      [(128,259644320),(128,1491434191),(128,2714935104),(128,3170131776),
      (128,2832620376),(128,1824571448),(128,743401218),(113,96146339)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 822 188 13184443531 where
  eq_moment := by
    refine moment_from_blocks
      [(128,260002080),(128,1493853093),(128,2720414592),(128,3178707840),
      (128,2844287584),(128,1836656028),(128,751766439),(114,98755875)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 825 173 12507204741 where
  eq_moment := by
    refine moment_from_blocks
      [(128,261075360),(128,1475597499),(128,2604081216),(128,3013173312),
      (128,2692456512),(128,1721466865),(128,667497478),(102,71856499)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 828 189 13552061015 where
  eq_moment := by
    refine moment_from_blocks
      [(128,262148640),(128,1509721915),(128,2761675840),(128,3242628160),
      (128,2926662720),(128,1920285208),(128,810698549),(121,118239983)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 853 192 15095933357 where
  eq_moment := by
    refine moment_from_blocks
      [(128,271092640),(128,1574237488),(128,2925089472),(128,3497431744),
      (128,3260273344),(128,2274160185),(128,1071003387),(128,221846864),
      (21,798233)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 856 174 14142442253 where
  eq_moment := by
    refine moment_from_blocks
      [(128,272165920),(128,1551390955),(128,2775528000),(128,3277288000),
      (128,3045044800),(128,2111237198),(128,945222943),(128,164535408),
      (6,29029)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 882 186 16399828679 where
  eq_moment := by
    refine moment_from_blocks
      [(128,281467680),(128,1635894932),(128,3030381376),(128,3664589632),
      (128,3514463040),(128,2598697640),(128,1325282868),(128,342290592),
      (44,6760919)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 883 197 17210339526 where
  eq_moment := by
    refine moment_from_blocks
      [(128,281825440),(128,1653196253),(128,3135857472),(128,3828458304),
      (128,3690586944),(128,2749316070),(128,1446953881),(128,410568928),
      (56,13576234)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 912 194 18868434791 where
  eq_moment := by
    refine moment_from_blocks
      [(128,292200480),(128,1720155840),(128,3271220160),(128,4041186240),
      (128,3993263040),(128,3133663239),(128,1774996188),(128,599346999),
      (82,42402605)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 926 195 19894196946 where
  eq_moment := by
    refine moment_from_blocks
      [(128,297209120),(128,1755504711),(128,3358888064),(128,4179366016),
      (128,4177760384),(128,3356603776),(128,1974410087),(128,724289538),
      (97,70165250)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 958 195 22186492210 where
  eq_moment := by
    refine moment_from_blocks
      [(128,308657440),(128,1833375943),(128,3537916032),(128,4461154432),
      (128,4562309248),(128,3841387932),(128,2439290735),(128,1036067666),
      (128,166331824),(1,958)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 960 205 23224363038 where
  eq_moment := by
    refine moment_from_blocks
      [(128,309372960),(128,1849612615),(128,3645738560),(128,4639706688),
      (128,4769648192),(128,4035677606),(128,2602917483),(128,1155992984),
      (128,215455408),(13,240542)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 968 204 23761225895 where
  eq_moment := by
    refine moment_from_blocks
      [(128,312235040),(128,1868238645),(128,3682311680),(128,4696645120),
      (128,4851146240),(128,4145818989),(128,2716742287),(128,1237702419),
      (128,249594080),(20,791395)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
scoped instance : ExactMoment 996 207 26338011946 where
  eq_moment := by
    refine moment_from_blocks
      [(128,322252320),(128,1939676596),(128,3872068096),(128,5001777664),
      (128,5259072000),(128,4643951104),(128,3228690796),(128,1623238100),
      (128,435562624),(51,11722646)] ?_ rfl rfl
    exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), True.intro⟩
end P1_7_1_3_2
end
section
namespace P1_7_1_3_3
open P1_7_1_3 (blockEstimate block_append)
end P1_7_1_3_3
end
section
namespace P1_7_1_3_3
open P1_7_1_3 (blockEstimate momentEstimate)
set_option maxRecDepth 4000
end P1_7_1_3_3
end
section
namespace P1_7_1_3_3
open P1_7_1_3 (blockEstimate momentEstimate)
set_option maxRecDepth 4000
end P1_7_1_3_3
end
section
namespace P1_7_1_3_3
open P1_7_1_3 (blockEstimate momentEstimate)
set_option maxRecDepth 4000
end P1_7_1_3_3
end
section
namespace P1_7_1_3_3
open P1_7_1_3 (blockEstimate momentEstimate)
set_option maxRecDepth 4000
end P1_7_1_3_3
end
section
namespace P1_7_1_3_3
open P1_7_1_3 (blockEstimate momentEstimate)
set_option maxRecDepth 4000
end P1_7_1_3_3
end
section
namespace P1_7_1_3_5
open P1_7_1_3 (blockEstimate block_append momentEstimate)
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
end P1_7_1_3_5
end
section
namespace P1_7_1_3_5
open P1_7_1_3 (blockEstimate block_append momentEstimate)
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
end P1_7_1_3_5
end
section
namespace P1_7_1_3_5
open P1_7_1_3 (blockEstimate block_append momentEstimate)
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
end P1_7_1_3_5
end
section
namespace P1_7_1_3_6
open P1_7_1_3 (blockEstimate block_append)
end P1_7_1_3_6
end
section
namespace P1_7_1_3_6
open P1_7_1_3 (blockEstimate block_append momentEstimate)
set_option maxRecDepth 8000
end P1_7_1_3_6
end

end Merged_UpperBranch1

-- merged module KoalaRectPoleBalance
section Merged_KoalaRectPoleBalance

set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16

namespace KoalaRectPole
noncomputable section

open Polynomial
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open scoped BigOperators Polynomial
open K1_14_1_7_3 (deriv_eval_ne_zero other_eval_ne_zero constant_eval_ne_zero generic_den generic_centre)

/-- Each generic pole block can be indexed by its seed coordinate and one of `h` roots. -/
def Balanced {F : Type} [Field F] {h : ℕ} {H : (Polynomial F)} {lift : (Polynomial (SeedFrac F))}
    (G : SimplePoles h H lift) : Prop :=
  ∃ e : Fin (2*h) ≃ Fin 2 × Fin h, ∀ t, G.side t = (e t).1

private theorem balanced_simple_poles {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h)
    (lift : (Polynomial (SeedFrac GenericField)))
    (hcentre : ∀ i α, (genericBlock D i).eval α = 0 →
      ((D.constant i).map constGeneric).eval α ≠ 0 →
      lift.eval (algebraMap GenericField (SeedFrac GenericField) α) =
        residue i (-((D.offset i).map constGeneric).eval α)
          (((D.constant i).map constGeneric).eval α) (((D.slope i).map constGeneric).eval α)) :
    ∃ G : SimplePoles h ((movingProduct D).map genericPoint) lift, Balanced G := by
  classical
  let H := (movingProduct D).map genericPoint
  have hblocks : H = genericBlock D 0 * genericBlock D 1 := by
    simp only [H, movingProduct, Polynomial.map_mul]
  have hmonic (i : Fin 2) : (genericBlock D i).Monic := (movingBlock_degree hlo D i).monic.map _
  have hdegree (i : Fin 2) : (genericBlock D i).natDegree = h :=
    ((movingBlock_degree hlo D i).monic.natDegree_map _).trans (movingBlock_degree hlo D i).natDegree_eq
  have hsep (i : Fin 2) : (genericBlock D i).Separable := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed GenericField GenericField _ _).mpr
    intro α
    by_cases he : (genericBlock D i).eval α = 0
    · exact Or.inr (by simpa using deriv_eval_ne_zero hlo hhi D i he)
    · exact Or.inl (by simpa using he)
  let roots (i : Fin 2) := (genericBlock D i).roots.toFinset
  have hcard (i : Fin 2) : Fintype.card (roots i) = h := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots (hsep i)),
      ← (IsAlgClosed.splits (genericBlock D i)).natDegree_eq_card_roots, hdegree]
  let e (i : Fin 2) : Fin h ≃ ↥(roots i) := (Fintype.equivFinOfCardEq (hcard i)).symm
  let α (i : Fin 2) (k : Fin h) : GenericField := (e i k).val
  have hroot (i : Fin 2) (k : Fin h) : (genericBlock D i).eval (α i k) = 0 :=
    (mem_roots (hmonic i).ne_zero).mp (Multiset.mem_toFinset.mp (e i k).property)
  let index : Fin (2*h) ≃ Fin 2 × Fin h := finProdFinEquiv.symm
  let side (t : Fin (2*h)) := (index t).1
  let root (t : Fin (2*h)) := α (side t) (index t).2
  have hinj : Function.Injective root := by
    intro t u htu
    apply index.injective
    have hs : side t = side u := by
      by_contra hne
      have he : side u = otherBlock (side t) := by
        generalize side t = i at hne ⊢
        generalize side u = j at hne ⊢
        fin_cases i <;> fin_cases j <;> simp_all [otherBlock]
      have ht := other_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)
      change (genericBlock D (otherBlock (side t))).eval (root t) ≠ 0 at ht
      rw [htu, ← he] at ht
      exact ht (hroot (side u) (index u).2)
    refine Prod.ext hs ?_
    apply (e (side t)).injective
    apply Subtype.ext
    change α (side t) (index t).2 = α (side t) (index u).2
    exact htu.trans (by change α (side u) (index u).2 = _; rw [hs])
  have hprod (i : Fin 2) : genericBlock D i = ∏ k, (Polynomial.X - C (α i k)) := by
    rw [(e i).prod_comp (fun x => Polynomial.X - C x.val)]
    rw [Finset.prod_coe_sort (roots i) (fun x => Polynomial.X - C x)]
    have he : (roots i).val = (genericBlock D i).roots :=
      (Multiset.toFinset_val _).trans (nodup_roots (hsep i)).dedup
    simpa only [Finset.prod, he] using (IsAlgClosed.splits (genericBlock D i)).eq_prod_roots_of_monic (hmonic i)
  have hvan (t : Fin (2*h)) : H.eval (root t) = 0 := by
    have he := hroot (side t) (index t).2
    change (genericBlock D (side t)).eval (root t) = 0 at he
    rw [hblocks, eval_mul]
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (side t) with hz | hz
    · rw [hz] at he
      rw [he, zero_mul]
    · rw [hz] at he
      rw [he, mul_zero]
  have hsimple (t : Fin (2*h)) : H.derivative.eval (root t) ≠ 0 := by
    have he := hroot (side t) (index t).2
    change (genericBlock D (side t)).eval (root t) = 0 at he
    have hn := deriv_eval_ne_zero hlo hhi D (side t) he
    have ho := other_eval_ne_zero hlo D (side t) he
    rw [hblocks, derivative_mul, eval_add, eval_mul, eval_mul]
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (side t) with hz | hz
    · rw [hz] at he hn ho
      change (genericBlock D 1).eval (root t) ≠ 0 at ho
      rw [he, zero_mul, add_zero]
      exact mul_ne_zero hn ho
    · rw [hz] at he hn ho
      change (genericBlock D 0).eval (root t) ≠ 0 at ho
      rw [he, mul_zero, zero_add]
      exact mul_ne_zero ho hn
  have hfac : H = ∏ t, (Polynomial.X - C (root t)) := by
    have h2 : ∏ t, ((Polynomial.X : Polynomial GenericField) - C (root t)) =
        ∏ p : Fin 2 × Fin h, ((Polynomial.X : Polynomial GenericField) - C (α p.1 p.2)) :=
      Fintype.prod_equiv index _ _ (fun t => rfl)
    rw [h2, Fintype.prod_prod_type, Fin.prod_univ_two, hblocks, hprod 0, hprod 1]
    try rfl
  let G : SimplePoles h H lift := {
    root := root
    side := side
    a := fun t => -((D.offset (side t)).map constGeneric).eval (root t)
    b := fun t => ((D.constant (side t)).map constGeneric).eval (root t)
    c := fun t => ((D.slope (side t)).map constGeneric).eval (root t)
    distinct := hinj
    factorization := hfac
    vanishes := hvan
    simple := hsimple
    b_ne := fun t => constant_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)
    centre := fun t => hcentre _ _ (hroot (side t) (index t).2)
      (constant_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)) }
  exact ⟨G, index, fun _ => rfl⟩

theorem balanced_deformation {h : ℕ} (hh : 0 < h) (hp : h < K1.p)
    (D : PoleData h) (Crt : CRTLift D) :
    ∃ E : RegularDeformation D Crt, Balanced E.genericPoles := by
  let B : ∀ i, BlockLift D Crt i := blockLift hh D Crt
  let den := (B 0).den * (B 1).den
  let num := C (B 1).den * (B 0).num + C (B 0).den * (B 1).num
  have hden : specialSeed den ≠ 0 := by
    dsimp only [den]
    rw [map_mul]
    exact mul_ne_zero (B 0).specialDen (B 1).specialDen
  have hmonic : (movingProduct D).Monic :=
    (movingBlock_degree hh D 0).monic.mul (movingBlock_degree hh D 1).monic
  obtain ⟨G, hG⟩ := balanced_simple_poles hh hp D (liftAt genericPoint num den) (by
    intro i α hr hb
    dsimp only [num, den]
    rw [liftAt_add _ _ _ _ _ (generic_den (B 0).specialDen) (generic_den (B 1).specialDen)]
    simpa only [Fin.sum_univ_two] using generic_centre B i α hr hb)
  refine ⟨⟨movingProduct D, num, den, hmonic, ?_, hden, ?_, generic_den hden, G⟩, hG⟩
  · rw [movingProduct, Polynomial.map_mul, movingBlock_spec, movingBlock_spec, poleProduct]
  · dsimp only [num, den]
    rw [liftAt_add _ _ _ _ _ (B 0).specialDen (B 1).specialDen,
      (B 0).specialLift, (B 1).specialLift, crtPolynomial, Fin.sum_univ_two]


end
end KoalaRectPole

end Merged_KoalaRectPoleBalance

end Merged_KoalaRectPoleBalance

-- merged module KoalaRectCutoff
section Merged_KoalaRectCutoff

set_option Elab.async false

-- merged module KoalaRectPosition
section Merged_KoalaRectPosition

-- merged module KoalaRectSource
section Merged_KoalaRectSource

set_option Elab.async false

namespace KoalaRect
noncomputable section
open Polynomial K1_14 K1_14_1 K1_14_1_7
open K1 (I)
open scoped BigOperators
open K1_14_1 (centerCoeff centerCoeff_eval)

def rectShaped {F : Type} [Field F] (U : Fin 2 → ℕ) (P : TrueSource F) : Prop :=
  ∀ j i a e, sourceCoeff P j i a e ≠ 0 → ∀ z, e z ≤ U z

def seedSupport {F : Type} [Field F] (U : Fin 2 → ℕ) : Submodule F (TrueSource F) where
  carrier := {P | rectShaped U P}
  zero_mem' := by simp [rectShaped, sourceCoeff]
  add_mem' := by
    intro P Q hP hQ j i a e hne z
    by_contra hb
    have hP0 : sourceCoeff P j i a e = 0 := by
      by_contra hz
      exact hb (hP j i a e hz z)
    have hQ0 : sourceCoeff Q j i a e = 0 := by
      by_contra hz
      exact hb (hQ j i a e hz z)
    apply hne
    change ((((P + Q).coeff j).coeff i).coeff a).coeff e = 0
    simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_add]
    change sourceCoeff P j i a e + sourceCoeff Q j i a e = 0
    rw [hP0, hQ0, add_zero]
  smul_mem' := by
    intro c P hP j i a e hne z
    apply hP j i a e _ z
    intro hz
    apply hne
    simp [sourceCoeff, Polynomial.coeff_smul, show (((P.coeff j).coeff i).coeff a).coeff e = 0 from hz]

abbrev rectAmbient (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Submodule L Source :=
  ambient h s W ⊓ seedSupport U

abbrev rectContacted (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Submodule L Source :=
  contacted h word s W ⊓ seedSupport U

abbrev rectComplete {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Submodule L Source :=
  complete Crt word s W ⊓ seedSupport U

def rectEvaluated {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Submodule FX Jet :=
  Submodule.span FX (centerEval '' (rectComplete Crt word s W U : Set Source))

theorem rectEvaluated_le {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : rectEvaluated Crt word s W U ≤ evaluated Crt word s W :=
  Submodule.span_mono (Set.image_mono inf_le_left)

theorem rectEvaluated_axis {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s : Shape} {W : ℕ} {U : Fin 2 → ℕ} {P : Jet} (hP : P ∈ rectEvaluated Crt word s W U)
    (j i : ℕ) (z : Fin 2) : ((P.coeff j).coeff i).degreeOf z ≤ U z := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro e he
  by_contra hb
  have hsub : rectEvaluated Crt word s W U ≤ LinearMap.ker (centerCoeff j i e) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Q, hQ, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply centerCoeff_eval
    intro a
    by_contra hz
    exact hb (hQ.2 j i a e hz z)
  exact (MvPolynomial.mem_support_iff.mp he) (LinearMap.mem_ker.mp (hsub hP))

abbrev AxisIndex (U : Fin 2 → ℕ) := ∀ z : Fin 2, Fin (U z + 1)

def axisExponent {U : Fin 2 → ℕ} (e : AxisIndex U) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun z => (e z).val)

@[simp] theorem axisExponent_apply {U : Fin 2 → ℕ} (e : AxisIndex U) (z : Fin 2) :
    axisExponent e z = (e z).val := by simp [axisExponent]

def area (U : Fin 2 → ℕ) := (U 0 + 1) * (U 1 + 1)

theorem axis_card (U : Fin 2 → ℕ) : Fintype.card (AxisIndex U) = area U := by
  simp [AxisIndex, Fintype.card_pi, Fin.prod_univ_two, area]

theorem exists_axisIndex {U : Fin 2 → ℕ} (e : Fin 2 →₀ ℕ) (he : ∀ z, e z ≤ U z) :
    ∃ a : AxisIndex U, axisExponent a = e :=
  ⟨fun z => ⟨e z, Nat.lt_succ_of_le (he z)⟩, by ext z; simp⟩

theorem axisExponent_injective (U : Fin 2 → ℕ) : Function.Injective (axisExponent (U := U)) := by
  intro a b h
  funext z
  apply Fin.ext
  simpa using congrArg (fun e : Fin 2 →₀ ℕ => e z) h

open K1_14_1_5 (trueWidth lt_trueWidth_iff trueWidth_eq_add seedWeight_eq Exponents monomialAt coeffAt_monomialAt)

private abbrev RectIndex (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :=
  Σ q : Fin (s.B + 1), Σ j : Fin (min q.val s.J + 1),
    Fin (trueWidth h s W q.val j.val) × AxisIndex U

private def rectExponents {h : ℕ} {s : Shape} {W : ℕ} {U : Fin 2 → ℕ}
    (k : RectIndex h s W U) : Exponents :=
  (k.2.1.val, k.1.val - k.2.1.val, k.2.2.1.val, axisExponent k.2.2.2)

private theorem rectExponents_injective (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    Function.Injective (rectExponents (h := h) (s := s) (W := W) (U := U)) := by
  rintro ⟨q, j, a, b⟩ ⟨q', j', a', b'⟩ he
  obtain ⟨hj, hi, ha, hb⟩ : j.val = j'.val ∧ q.val - j.val = q'.val - j'.val ∧
      a.val = a'.val ∧ axisExponent b = axisExponent b' := by simpa [rectExponents] using he
  have hqj := (Nat.le_of_lt_succ j.isLt).trans (min_le_left _ _)
  have hq'j' := (Nat.le_of_lt_succ j'.isLt).trans (min_le_left _ _)
  have hq : q = q' := Fin.ext (by omega)
  subst q'
  have hje : j = j' := Fin.ext hj
  subst j'
  have hae : a = a' := Fin.ext ha
  subst a'
  have hbe := axisExponent_injective U hb
  subst b'
  rfl

private theorem rectExponents_exists {h : ℕ} {s : Shape} {W j i a : ℕ}
    {U : Fin 2 → ℕ} {e : Fin 2 →₀ ℕ} (hE : trueEligible h s W j i a e)
    (hU : ∀ z, e z ≤ U z) : ∃ k : RectIndex h s W U, rectExponents k = (j, i, a, e) := by
  obtain ⟨hq, hj, _, ha⟩ := hE
  obtain ⟨b, hb⟩ := exists_axisIndex e hU
  let q : Fin (s.B + 1) := ⟨i + j, by omega⟩
  let v : Fin (min q.val s.J + 1) := ⟨j, Nat.lt_succ_of_le (le_min (by dsimp [q]; omega) hj)⟩
  let x : Fin (trueWidth h s W q.val v.val) := ⟨a, (lt_trueWidth_iff h s W _ _ _).mpr ha⟩
  exact ⟨⟨q, v, x, b⟩, by simp [rectExponents, q, v, x, hb]⟩

private def rectMonomial {h : ℕ} {s : Shape} {W : ℕ} {U : Fin 2 → ℕ}
    (hbox : U 0 + U 1 ≤ s.U) (k : RectIndex h s W U) : rectAmbient h s W U := by
  refine ⟨monomialAt (rectExponents k), ?_, ?_⟩
  · intro j i a e he
    rw [coeffAt_monomialAt (rectExponents k) (j,i,a,e), ite_eq_right]
    intro hEq
    apply he
    change trueEligible h s W (j,i,a,e).1 (j,i,a,e).2.1 (j,i,a,e).2.2.1 (j,i,a,e).2.2.2
    rw [← hEq]
    rcases k with ⟨q, v, x, b⟩
    have hq := q.isLt
    have hv := v.isLt
    have hvq := min_le_left q.val s.J
    have hvJ := min_le_right q.val s.J
    have hvq' : q.val - v.val + v.val = q.val := by omega
    have hboxv := Nat.add_le_add (Nat.le_of_lt_succ (b 0).isLt) (Nat.le_of_lt_succ (b 1).isLt)
    simp only [rectExponents, trueEligible, hvq', seedWeight_eq, axisExponent_apply]
    exact ⟨by omega, by omega, hboxv.trans hbox, (lt_trueWidth_iff h s W _ _ _).mp x.isLt⟩
  · intro j i a e hz z
    change coeffAt _ j i a e ≠ 0 at hz
    rw [coeffAt_monomialAt (rectExponents k) (j,i,a,e)] at hz
    split_ifs at hz with he
    · change (j,i,a,e).2.2.2 z ≤ U z
      rw [← he]
      exact Nat.le_of_lt_succ (k.2.2.2 z).isLt
    · exact (hz rfl).elim

private def rectCoordinates (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    rectAmbient h s W U →ₗ[L] (RectIndex h s W U → L) where
  toFun P k := coeffAt P (rectExponents k).1 (rectExponents k).2.1
    (rectExponents k).2.2.1 (rectExponents k).2.2.2
  map_add' P Q := by funext k; simp [coeffAt]
  map_smul' c P := by funext k; simp [coeffAt, Polynomial.coeff_smul]

private def rectCoordinateEquiv (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ)
    (hbox : U 0 + U 1 ≤ s.U) : rectAmbient h s W U ≃ₗ[L] (RectIndex h s W U → L) := by
  classical
  refine LinearEquiv.ofBijective (rectCoordinates h s W U) ⟨?_, ?_⟩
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
    by_cases he : trueEligible h s W j i a e
    · by_cases hb : ∀ z, e z ≤ U z
      · obtain ⟨k, hk⟩ := rectExponents_exists he hb
        have hval := congrFun hPQ k
        change coeffAt P (rectExponents k).1 (rectExponents k).2.1 (rectExponents k).2.2.1
          (rectExponents k).2.2.2 = coeffAt Q (rectExponents k).1 (rectExponents k).2.1
            (rectExponents k).2.2.1 (rectExponents k).2.2.2 at hval
        simpa only [hk] using hval
      · have hzero (R : rectAmbient h s W U) : coeffAt R j i a e = 0 := by
          by_contra hne
          exact hb (R.property.2 j i a e hne)
        rw [hzero P, hzero Q]
    · exact (P.property.1 j i a e he).trans (Q.property.1 j i a e he).symm
  · intro f
    refine ⟨∑ k, f k • rectMonomial hbox k, ?_⟩
    funext d
    have hmono (k : RectIndex h s W U) : rectCoordinates h s W U (rectMonomial hbox k) d =
        if k = d then 1 else 0 := by
      change coeffAt (monomialAt (rectExponents k)) (rectExponents d).1 (rectExponents d).2.1
        (rectExponents d).2.2.1 (rectExponents d).2.2.2 = _
      simp only [coeffAt_monomialAt, (rectExponents_injective h s W U).eq_iff]
    rw [map_sum]
    simp [Finset.sum_apply, hmono, mul_ite]

theorem rectAmbient_finrank (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ)
    (hbox : U 0 + U 1 ≤ s.U) :
    Module.finrank L (rectAmbient h s W U) = area U * shapeSum s (trueWidth h s W) := by
  rw [(rectCoordinateEquiv h s W U hbox).finrank_eq, Module.finrank_pi]
  unfold RectIndex shapeSum
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, axis_card, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.mul_comm _ _

end
end KoalaRect

end Merged_KoalaRectSource

-- merged module KoalaRectCharge
section Merged_KoalaRectCharge

namespace KoalaRect
open K1_14 (Shape shapeSum)

def rectSlots (U d : Fin 2 → ℕ) (r : ℕ) : ℕ :=
  (U 0 + 1 - r*d 0) * (U 1 + 1 - r*d 1)

def rectGain (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ) : ℕ :=
  shapeSum s fun q j =>
    let g := (q-j)/E
    let x := s.m*A+j - q*(131071-h)
    let c := rectSlots U d
    (∑ a ∈ Finset.range g, (c a - c (a+1)) * (x - 2*h*(j+a))) +
      c g * (x - 2*h*(j+g))

def rectDebit (h nodes moment : ℕ) (U : Fin 2 → ℕ) : ℕ :=
  area U * nodes + h*(U 0+U 1+2)*moment

theorem rectSlots_zero (U d : Fin 2 → ℕ) : rectSlots U d 0 = area U := by
  simp [rectSlots, area]

theorem rectSlots_antitone (U d : Fin 2 → ℕ) : Antitone (rectSlots U d) :=
  fun _ _ h => Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)

end KoalaRect

end Merged_KoalaRectCharge

-- merged module KoalaRectPosition
section Merged_KoalaRectPosition

set_option Elab.async false

namespace KoalaRect
open Finset
open K1_14 (Shape shapeSum)
open K1_14_4 (gradeWidth)
open scoped BigOperators
open K1_14_4 (sum_slot_drops sum_interval power_threshold shapeSum_swap)

def rectPower (A h : ℕ) (s : Shape) (W : ℕ) : ℕ := 1 + (s.m*A-1-W)/(2*h)

def rectKept (U d : Fin 2 → ℕ) (g r : ℕ) : ℕ := if r ≤ g then rectSlots U d r else 0

def rectCapacity (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ) (W : ℕ) : ℕ :=
  shapeSum s fun q j =>
    if q*(131071-h) ≤ W+j then rectKept U d ((q-j)/E) (rectPower A h s W-j) else 0

def rectGrade (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ) (W j : ℕ) : ℕ :=
  let r := rectPower A h s W-j
  (gradeWidth (131071-h) s.B W j-r*E)*rectSlots U d r

private theorem rectGrade_sum (k B W j r E : ℕ) (U d : Fin 2 → ℕ) (hk : 0 < k) (he : 0 < E) :
    (gradeWidth k B W j-r*E)*rectSlots U d r =
      ∑ q ∈ Ico j (B+1), if q*k ≤ W+j then rectKept U d ((q-j)/E) r else 0 := by
  have hq (q : ℕ) : q*k ≤ W+j ↔ q < (W+j)/k + 1 := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hk]
  have hr (q : ℕ) : r ≤ (q-j)/E ↔ r*E ≤ q-j := Nat.le_div_iff_mul_le he
  have hI : (Ico j (B+1)).filter (fun q => q*k ≤ W+j ∧ r ≤ (q-j)/E) =
      Ico (j+r*E) (min (B+1) ((W+j)/k+1)) := by
    ext q
    simp only [mem_filter, mem_Ico, hq, hr, lt_min_iff]
    omega
  simp_rw [rectKept, ← ite_and]
  rw [← sum_filter, hI, sum_const, Nat.nsmul_eq_mul, Nat.card_Ico, gradeWidth, Nat.sub_sub]

theorem rectCapacity_eq (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ) (W : ℕ)
    (hk : 0 < 131071-h) (he : 0 < E) :
    (∑ j ∈ range (s.J+1), rectGrade A h s E U d W j) = rectCapacity A h s E U d W := by
  rw [rectCapacity, ← shapeSum_swap]
  exact sum_congr rfl fun j _ => rectGrade_sum _ _ _ _ _ _ _ _ hk he

private theorem rectPosition_sum (top step t j g : ℕ) (U d : Fin 2 → ℕ)
    (hj : j ≤ t) (hs : 0 < step) :
    (∑ W ∈ range top, if t ≤ W+j then rectKept U d g (1+(top-1-W)/step-j) else 0) +
    ((∑ a ∈ range g, (rectSlots U d a - rectSlots U d (a+1)) * (top+j-t-step*(j+a))) +
      rectSlots U d g * (top+j-t-step*(j+g))) =
    area U * (top+j-t) := by
  let C := rectKept U d g
  let L W := 1+(top-1-W)/step-j
  have hmono : Antitone C := by
    intro a b hab
    by_cases hb : b ≤ g
    · simpa only [C, rectKept, ite_eq_left hb, ite_eq_left (hab.trans hb)] using
        rectSlots_antitone U d hab
    · simp [C, rectKept, hb]
  have hmin (l : ℕ) : C (min (g+1) l) = C l := by
    by_cases hl : l ≤ g+1
    · rw [min_eq_right hl]
    · rw [min_eq_left (by omega)]
      simp [C, rectKept, show ¬ g+1 ≤ g by omega, show ¬ l ≤ g by omega]
  have hsplit :
      (∑ a ∈ range (g+1), (C a - C (a+1)) * (top+j-t-step*(j+a))) =
        (∑ a ∈ range g, (rectSlots U d a - rectSlots U d (a+1)) * (top+j-t-step*(j+a))) +
        rectSlots U d g * (top+j-t-step*(j+g)) := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro a ha
      simp [C, rectKept, (mem_range.mp ha).le, Nat.succ_le_of_lt (mem_range.mp ha)]
    · simp [C, rectKept, show ¬ g+1 ≤ g by omega]
  rw [← hsplit]
  change (∑ W ∈ range top, if t ≤ W+j then C (L W) else 0) + _ = _
  have hzero : C 0 = area U := by simp [C, rectKept, rectSlots_zero]
  rw [← hzero]
  simp_rw [← sum_interval top j t _ _ hj]
  rw [sum_comm (s := range (g+1)), ← sum_add_distrib]
  have hbase := sum_interval top j t 0 (C 0) hj
  rw [Nat.sub_zero] at hbase
  rw [← hbase]
  apply sum_congr rfl
  intro W hW
  have hWt := mem_range.mp hW
  by_cases h : t ≤ W+j
  · simp only [h, true_and, Nat.add_zero, hWt, ite_true]
    have hsum := sum_slot_drops C hmono (g+1) (L W)
    rw [hmin, add_comm] at hsum
    rw [← hsum]
    congr 1
    apply sum_congr rfl
    intro a _
    simp only [show a < L W ↔ W+step*(j+a) < top from power_threshold _ _ _ _ _ hWt hs]
  · simp [h]

theorem rectCapacity_total (A h : ℕ) (s : Shape) (E : ℕ) (U d : Fin 2 → ℕ)
    (hh : 0 < 2*h) (hk : 1 ≤ 131071-h) :
    (∑ W ∈ range (s.m*A), rectCapacity A h s E U d W) + rectGain A h s E U d =
      area U * shapeSum s (fun q j => s.m*A+j-q*(131071-h)) := by
  have hswap (F : ℕ → ℕ → ℕ → ℕ) :
      (∑ W ∈ range (s.m*A), shapeSum s (F W)) =
        shapeSum s (fun q j => ∑ W ∈ range (s.m*A), F W q j) := by
    unfold shapeSum
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
  simp only [rectCapacity, rectGain]
  rw [hswap]
  simp only [shapeSum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  have hjq : j ≤ q := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _)
  have hq : q ≤ q*(131071-h) := by simpa using Nat.mul_le_mul_left q hk
  exact rectPosition_sum (s.m*A) (2*h) (q*(131071-h)) j ((q-j)/E) U d (hjq.trans hq) hh

end KoalaRect

end Merged_KoalaRectPosition

end Merged_KoalaRectPosition

-- merged module KoalaRectCutoff
section Merged_KoalaRectCutoff

-- merged module KoalaRectQuotient
section Merged_KoalaRectQuotient

set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KoalaRect
noncomputable section

open Polynomial MvPolynomial
open K1_14 (FX Equation)
open Cardinal
open K1_14_4 (seedView seedView_coeff flatten)

/-- Degree in one seed coordinate with the ordinate kept in the coefficient ring. -/
def axisDegree (f : Equation) (z : Fin 2) : ℕ := (seedView f).degreeOf z

theorem axisDegree_le_iff (f : Equation) (z : Fin 2) (u : ℕ) :
    axisDegree f z ≤ u ↔ ∀ i : ℕ, (f.coeff i).degreeOf z ≤ u := by
  unfold axisDegree
  constructor
  · intro h i
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro d hd
    have hs : d ∈ (seedView f).support := by
      rw [MvPolynomial.mem_support_iff] at hd ⊢
      intro hz
      apply hd
      rw [← seedView_coeff, hz, Polynomial.coeff_zero]
    exact (MvPolynomial.degreeOf_le_iff.mp h) d hs
  · intro h
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro d hd
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
    apply (MvPolynomial.degreeOf_le_iff.mp (h i)) d
    rwa [MvPolynomial.mem_support_iff, ← seedView_coeff, ← Polynomial.mem_support_iff]

theorem axisDegree_mul {f g : Equation} (hf : f ≠ 0) (hg : g ≠ 0) (z : Fin 2) :
    axisDegree (f * g) z = axisDegree f z + axisDegree g z := by
  unfold axisDegree
  rw [map_mul, MvPolynomial.degreeOf_mul_eq (by simpa using hf) (by simpa using hg)]

theorem axisDegree_pow {f : Equation} (hf : f ≠ 0) (n : ℕ) (z : Fin 2) :
    axisDegree (f ^ n) z = n * axisDegree f z := by
  induction n with
  | zero => simp [axisDegree]
  | succ n ih => rw [pow_succ, axisDegree_mul (pow_ne_zero _ hf) hf, ih, Nat.succ_mul]

private abbrev QuotientSlots (a : ℕ) (u : Fin 2 → ℕ) := Fin a × (∀ z : Fin 2, Fin (u z))

private def quotientExponent {a : ℕ} {u : Fin 2 → ℕ} (k : QuotientSlots a u) :
    Option (Fin 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun z => z.elim k.1.val (fun i => (k.2 i).val))

private def quotientSupport (a : ℕ) (u : Fin 2 → ℕ) : Finset (Option (Fin 2) →₀ ℕ) :=
  Finset.univ.image (quotientExponent (a := a) (u := u))

private theorem flatten_mem_quotientSupport {q : Equation} {a : ℕ} {u : Fin 2 → ℕ}
    (hy : q.natDegree < a) (hu : ∀ z, axisDegree q z < u z) :
    flatten q ∈ restrictSupport FX (↑(quotientSupport a u) : Set (Option (Fin 2) →₀ ℕ)) := by
  apply (MvPolynomial.mem_restrictSupport_iff FX).mpr
  intro m hm
  have hc : ((seedView q).coeff m.some).coeff (m none) ≠ 0 := by
    change ((optionEquivRight FX (Fin 2) (flatten q)).coeff m.some).coeff (m none) ≠ 0
    rw [optionEquivRight_coeff_coeff, Finsupp.optionElim_some]
    exact MvPolynomial.mem_support_iff.mp hm
  have hs : m.some ∈ (seedView q).support :=
    MvPolynomial.mem_support_iff.mpr (fun hz => hc (by rw [hz, Polynomial.coeff_zero]))
  have hq : (q.coeff (m none)).coeff m.some ≠ 0 := by rwa [← seedView_coeff]
  have hmY : m none < a := (Polynomial.le_natDegree_of_ne_zero (fun hz => hq (by simp [hz]))).trans_lt hy
  have hmU (z : Fin 2) : m (some z) < u z :=
    (MvPolynomial.le_degreeOf_of_mem_support z hs).trans_lt (hu z)
  let k : QuotientSlots a u := ⟨⟨m none, hmY⟩, fun z => ⟨m (some z), hmU z⟩⟩
  change m ∈ quotientSupport a u
  refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
  ext z
  cases z <;> simp [quotientExponent, k]

/-- Dividing by `g` spends the ordinate degree and the two seed degrees independently. -/
theorem rank_rect_multiples_le (C : Submodule FX Equation) {g : Equation} (hg : g ≠ 0)
    {a yspent : ℕ} {U spent : Fin 2 → ℕ} (hyspent : yspent ≤ g.natDegree)
    (hspent : ∀ z, spent z ≤ axisDegree g z)
    (hC : ∀ c ∈ C, c ≠ 0 → c.natDegree < a ∧
      (∀ i z, (c.coeff i).degreeOf z ≤ U z) ∧ g ∣ c) :
    Module.rank FX C ≤ (↑((a - yspent) * (U 0 + 1 - spent 0) * (U 1 + 1 - spent 1)) : Cardinal) := by
  classical
  let u (z : Fin 2) := U z + 1 - spent z
  let S := quotientSupport (a - yspent) u
  let B := restrictSupport FX (↑S : Set (Option (Fin 2) →₀ ℕ))
  let _ : Module.Finite FX B := restrictSupport_finite S.finite_toSet
  let m : B →ₗ[FX] Equation :=
    (LinearMap.mulLeft FX g).comp (flatten.symm.toLinearMap.comp B.subtype)
  have hm : C ≤ LinearMap.range m := by
    intro c hc
    by_cases hn : c = 0
    · rw [hn]
      exact (LinearMap.range m).zero_mem
    · obtain ⟨hY, hU, q, rfl⟩ := hC c hc hn
      have hq : q ≠ 0 := right_ne_zero_of_mul hn
      have hqY : q.natDegree < a - yspent := by
        rw [Polynomial.natDegree_mul hg hq] at hY
        omega
      have hqU (z : Fin 2) : axisDegree q z < u z := by
        have hu := (axisDegree_le_iff (g * q) z (U z)).mpr (fun i => hU i z)
        rw [axisDegree_mul hg hq] at hu
        have hs := hspent z
        dsimp [u]
        omega
      refine ⟨⟨flatten q, flatten_mem_quotientSupport hqY hqU⟩, ?_⟩
      change g * flatten.symm (flatten q) = g * q
      rw [AlgEquiv.symm_apply_apply]
  have hB : Module.finrank FX B ≤ (a - yspent) * (U 0 + 1 - spent 0) * (U 1 + 1 - spent 1) := by
    rw [MvPolynomial.finrank_restrictSupport_finset]
    calc
      S.card ≤ Fintype.card (QuotientSlots (a - yspent) u) := by
        simpa only [S, quotientSupport, Finset.card_univ] using
          (Finset.card_image_le (s := (Finset.univ : Finset (QuotientSlots (a - yspent) u)))
            (f := quotientExponent))
      _ = _ := by
        simp only [QuotientSlots, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, u]
        rw [Nat.mul_assoc]
  calc
    _ ≤ Module.rank FX (LinearMap.range m) := Submodule.rank_mono hm
    _ ≤ Module.rank FX B := rank_range_le m
    _ ≤ _ := by rw [← Module.finrank_eq_rank]; exact_mod_cast hB


end
end KoalaRect

end Merged_KoalaRectQuotient

-- merged module KoalaRectCutoff
section Merged_KoalaRectCutoff

set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KoalaRect
noncomputable section
open Finset Polynomial
open K1_14 (FX Jet Equation Shape)
open K1_14_3 (RowCaps)
open K1_14_4 (gradeWidth)
open K1_14_4 (gradeMap mem_filtered finrank_le_grades)
open scoped BigOperators

/-- Grade capacity for an independently prescribed physical window and
residual contact order. These can both decrease after graph division. -/
theorem rectContact_finrank_le (step B J k E W : ℕ) (U d : Fin 2 → ℕ)
    (V : Submodule FX Jet) {f : Equation} (hf : f ≠ 0) (hE : E ≤ f.natDegree)
    (hk : 0 < step)
    (hrow : ∀ {P : Jet}, P ∈ V → P ≠ 0 →
      P.leadingCoeff.natDegree + P.natDegree ≤ B ∧ P.natDegree ≤ J)
    (haxis : ∀ P ∈ V, ∀ j i z, ((P.coeff j).coeff i).degreeOf z ≤ U z)
    (hlead : ∀ P ∈ V, P ≠ 0 →
      (P.leadingCoeff.natDegree + P.natDegree)*step ≤ W+P.natDegree)
    (hdvd : ∀ P ∈ V, P ≠ 0 → f ^ (k-P.natDegree) ∣ P.leadingCoeff)
    (hslots : ∀ r, rectSlots U (axisDegree f) r ≤ rectSlots U d r) :
    Module.finrank FX V ≤ ∑ j∈range (J+1),
      (gradeWidth step B W j-(k-j)*E)*rectSlots U d (k-j) := by
  refine finrank_le_grades (F := FX) (A := Equation) V (fun j=>(gradeWidth step B W j - (k-j)*E)*rectSlots U d (k-j))
    (J+1) ?_ ?_
  · intro j
    let r := k-j
    have hmul := rank_rect_multiples_le (gradeMap (F := FX) (A := Equation) V j).range
      (g := f^r) (pow_ne_zero r hf)
      (a := gradeWidth step B W j) (yspent := r*E)
      (U := U) (spent := fun z => r*axisDegree f z)
      (by rw [Polynomial.natDegree_pow]; exact Nat.mul_le_mul_left _ hE)
      (fun z => by rw [axisDegree_pow hf]) ?_
    · apply hmul.trans
      rw [Nat.mul_assoc]
      change (↑((gradeWidth step B W j-r*E)*rectSlots U (axisDegree f) r) : Cardinal) ≤
        ↑((gradeWidth step B W j-r*E)*rectSlots U d r)
      exact_mod_cast Nat.mul_le_mul_left (gradeWidth step B W j-r*E) (hslots r)
    · rintro c ⟨⟨P, hP⟩, rfl⟩ hc
      change P.coeff j ≠ 0 at hc
      obtain ⟨hpV, hd⟩ := mem_filtered.mp hP
      have hn : P ≠ 0 := by
        intro hz
        exact hc (by simp [hz])
      have hj : P.natDegree = j :=
        le_antisymm (Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hn).2 hd))
          (le_natDegree_of_ne_zero hc)
      obtain ⟨hB, _⟩ := hrow hpV hn
      have hwidth := hlead P hpV hn
      have hdiv := hdvd P hpV hn
      rw [hj] at hB hwidth hdiv
      change (P.coeff j).natDegree < _ ∧ (∀ i z, ((P.coeff j).coeff i).degreeOf z ≤ U z) ∧
        f^r ∣ P.coeff j
      refine ⟨?_, haxis P hpV j, ?_⟩
      · rw [← hj, coeff_natDegree, hj]
        have hle := (Nat.le_div_iff_mul_le hk).2 hwidth
        unfold gradeWidth
        omega
      · rwa [← hj, coeff_natDegree]
  · intro P hp
    by_cases hn : P = 0
    · simp [hn]
    · exact (natDegree_lt_iff_degree_lt hn).1 (Nat.lt_succ_of_le (hrow hp hn).2)

theorem rectCutoff_finrank_le (A h : ℕ) (s : Shape) (E W : ℕ) (U d : Fin 2 → ℕ)
    (V : Submodule FX Jet) {f : Equation} (hf : f ≠ 0) (hE : E ≤ f.natDegree)
    (hk : 0 < 131071-h) (he : 0 < E)
    (hsupport : ∀ P ∈ V, RowCaps P s)
    (haxis : ∀ P ∈ V, ∀ j i z, ((P.coeff j).coeff i).degreeOf z ≤ U z)
    (hlead : ∀ P ∈ V, P ≠ 0 →
      (P.leadingCoeff.natDegree + P.natDegree)*(131071-h) ≤ W+P.natDegree)
    (hdvd : ∀ P ∈ V, P ≠ 0 → f ^ (rectPower A h s W-P.natDegree) ∣ P.leadingCoeff)
    (hslots : ∀ r, rectSlots U (axisDegree f) r ≤ rectSlots U d r) :
    Module.finrank FX V ≤ rectCapacity A h s E U d W := by
  have hrow {P : Jet} (hP : P ∈ V) (hn : P ≠ 0) :
      P.leadingCoeff.natDegree + P.natDegree ≤ s.B ∧ P.natDegree ≤ s.J := by
    have hn' : (P.coeff P.natDegree).coeff P.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
    exact ⟨(hsupport P hP _ _ hn').1, (hsupport P hP _ _ hn').2.1⟩
  rw [← rectCapacity_eq _ _ _ _ _ _ _ hk he]
  exact rectContact_finrank_le _ _ _ _ _ _ U d V hf hE hk hrow haxis hlead hdvd hslots

end
end KoalaRect

end Merged_KoalaRectCutoff

end Merged_KoalaRectCutoff

end Merged_KoalaRectCutoff

-- merged module KoalaRectRank
section Merged_KoalaRectRank

set_option Elab.async false

-- merged module KoalaRectPhysical
section Merged_KoalaRectPhysical

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option autoImplicit false

namespace KoalaRect
noncomputable section
open Polynomial K1_14 K1_14_1 K1_14_1_6
open K1 (I)
open scoped BigOperators
open K1_14_1_6 (Low cut localGen high_gen mul_add_pow_mem mul_shift_pow_mem collect_adapted move_v shiftedY mem_of_monomials product_eq_monomial seed_scalar seedC sx sy sv physical_x physical_y physical_v physical_seed)

private abbrev RectGen (s : Shape) (U : Fin 2 → ℕ) :=
  (Σ q : Fin (s.B+1), Σ k : Fin (min q.val s.J+1),
    Fin (s.m + min q.val s.J - (q.val + 2*k.val))) × AxisIndex U

private theorem rectGen_card (s : Shape) (U : Fin 2 → ℕ) :
    Fintype.card (RectGen s U) = shapeSum s (fun q k => s.m + min q s.J - (q + 2*k)) * area U := by
  unfold RectGen
  rw [Fintype.card_prod, axis_card, shapeSum]
  congr 1
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range
    (fun q : ℕ => ∑ k : Fin (min q s.J+1), (s.m + min q s.J - (q + 2*k.val)))]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact Fin.sum_univ_eq_sum_range (fun k => s.m + min q s.J - (q + 2*k)) (min q s.J+1)

private def rectGenerators (s : Shape) (U : Fin 2 → ℕ) (i : RectGen s U) : Low s.m → L :=
  cut s (localGen i.1.1.val (min i.1.1.val s.J) i.1.2.1.val i.1.2.2.val (axisExponent i.2))

private def rectSpan (s : Shape) (U : Fin 2 → ℕ) : Submodule L (Low s.m → L) :=
  Submodule.span L (Set.range (rectGenerators s U))

private abbrev rectPreimage (s : Shape) (U : Fin 2 → ℕ) : Submodule L Source :=
  (rectSpan s U).comap (cut s)

private theorem rect_gen_mem (s : Shape) (U : Fin 2 → ℕ) (q k a : ℕ) (e : Fin 2 →₀ ℕ)
    (hq : q ≤ s.B) (hk : k ≤ min q s.J) (he : ∀ z, e z ≤ U z) :
    localGen q (min q s.J) k a e ∈ rectPreimage s U := by
  change cut s _ ∈ rectSpan s U
  have hd : min q s.J ≤ q := min_le_left _ _
  by_cases ha : a < s.m + min q s.J - (q+2*k)
  · obtain ⟨i, rfl⟩ := exists_axisIndex e he
    exact Submodule.subset_span
      ⟨(⟨⟨q, Nat.lt_succ_of_le hq⟩, ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨a, ha⟩⟩⟩, i), rfl⟩
  · rw [LinearMap.mem_ker.mp (high_gen s q (min q s.J) k a e (by omega))]
    exact (rectSpan s U).zero_mem

private theorem shifted_rect_mem (s : Shape) (U : Fin 2 → ℕ) (a b j : ℕ) (e : Fin 2 →₀ ℕ)
    (hq : b+j ≤ s.B) (hj : j ≤ s.J) (he : ∀ z, e z ≤ U z) :
    K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a * shiftedY^b * K1_14_1_6.sv^j ∈ rectPreimage s U := by
  let q := b+j
  let d := min q s.J
  have hd : d ≤ q := min_le_left _ _
  have hjd : j ≤ d := le_min (Nat.le_add_left _ _) hj
  let p := K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a * K1_14_1_6.sv^j * shiftedY^(q-d)
  have hpow : shiftedY^b = shiftedY^(q-d) * shiftedY^(d-j) := by
    rw [← pow_add, show q-d+(d-j) = b by dsimp only [q] at *; omega]
  have hexpand : p * (K1_14_1_6.sy + K1_14_1_6.sx*K1_14_1_6.sv)^(d-j) ∈ rectPreimage s U := by
    apply mul_add_pow_mem
    intro k hk
    have hV : d-k = j+(d-j-k) := by omega
    have hgen := rect_gen_mem s U q k (a+(d-j-k)) e hq (by omega) he
    change localGen q d k (a+(d-j-k)) e ∈ _ at hgen
    rw [localGen, hV] at hgen
    dsimp only [p]
    rw [collect_adapted]
    exact hgen
  dsimp only [p] at hexpand
  change (K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a * K1_14_1_6.sv^j * shiftedY^(q-d)) *
    shiftedY^(d-j) ∈ rectPreimage s U at hexpand
  rw [move_v (K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a), mul_assoc
    (K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sx^a), ← hpow] at hexpand
  exact hexpand

private theorem translated_rect_mem (s : Shape) (U : Fin 2 → ℕ) (x r : L) (a b j : ℕ)
    (e : Fin 2 →₀ ℕ) (hq : b+j ≤ s.B) (hj : j ≤ s.J) (he : ∀ z, e z ≤ U z) :
    K1_14_1_6.seedC (MvPolynomial.monomial e 1) * (K1_14_1_6.sx + algebraMap L Source x)^a *
      (shiftedY + algebraMap L Source r)^b * K1_14_1_6.sv^j ∈ rectPreimage s U := by
  let p := K1_14_1_6.seedC (MvPolynomial.monomial e 1) * K1_14_1_6.sv^j
  have h : (p * (shiftedY + algebraMap L Source r)^b) *
      (K1_14_1_6.sx + algebraMap L Source x)^a ∈ rectPreimage s U := by
    apply mul_shift_pow_mem
    intro t _
    have h' : (p * K1_14_1_6.sx^t) * (shiftedY + algebraMap L Source r)^b ∈ rectPreimage s U := by
      apply mul_shift_pow_mem
      intro k hk
      dsimp only [p]
      rw [move_v]
      exact shifted_rect_mem s U t k j e (by omega) hj he
    rw [mul_right_comm]
    exact h'
  rw [mul_right_comm p] at h
  dsimp only [p] at h
  rw [move_v] at h
  exact h

private theorem atPhysical_rect (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) (x r : L)
    (P : rectAmbient h s W U) : cut s (atPhysical x r P.val) ∈ rectSpan s U := by
  change P.val ∈ (rectPreimage s U).comap (atPhysical x r).toLinearMap
  apply mem_of_monomials
  intro j b a e hne
  have hel : trueEligible h s W j b a e := by
    by_contra hn
    exact hne (P.property.1 j b a e hn)
  obtain ⟨hq, hj, _, _⟩ := hel
  have he := P.property.2 j b a e hne
  change atPhysical x r _ ∈ rectPreimage s U
  rw [← product_eq_monomial, seed_scalar, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul]
  apply (rectPreimage s U).smul_mem
  simp only [map_mul, map_pow, K1_14_1_6.physical_x, K1_14_1_6.physical_y, K1_14_1_6.physical_v, K1_14_1_6.physical_seed]
  exact translated_rect_mem s U x r a b j e hq hj he

theorem rectPhysical_bound (h : ℕ) (word : I → L) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    Module.finrank L (rectAmbient h s W U) ≤
      area U * P1_7_1.nodeRows s + Module.finrank L (rectContacted h word s W U) := by
  classical
  by_cases hzero : Module.finrank L (rectAmbient h s W U) = 0
  · simp [hzero]
  let _ : Module.Finite L (rectAmbient h s W U) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hzero)
  let _ : Module.Finite L (rectSpan s U) := Module.Finite.span_of_finite L (Set.finite_range _)
  let f : rectAmbient h s W U →ₗ[L] (I → rectSpan s U) :=
    LinearMap.pi fun i => LinearMap.codRestrict (rectSpan s U)
      (((cut s).comp (atPhysical (nodeL i) (word i)).toLinearMap).domRestrict (rectAmbient h s W U))
      (atPhysical_rect h s W U (nodeL i) (word i))
  let g : LinearMap.ker f →ₗ[L] rectContacted h word s W U :=
    LinearMap.codRestrict _ ((rectAmbient h s W U).subtype.comp (LinearMap.ker f).subtype) (by
      intro P
      refine ⟨⟨P.val.property.1, ?_⟩, P.val.property.2⟩
      intro i a b j e hab
      have hz := LinearMap.mem_ker.mp P.property
      exact congrArg (fun t : I → rectSpan s U => (t i).val (Low.mk j b a e hab)) hz)
  have hg : Function.Injective g := by
    intro P Q hPQ
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun R : rectContacted h word s W U => R.val) hPQ
  have hle : rectContacted h word s W U ≤ rectAmbient h s W U :=
    fun _ hP => ⟨hP.1.1, hP.2⟩
  let _ : Module.Finite L (rectContacted h word s W U) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hk := LinearMap.finrank_le_finrank_of_injective hg
  have hn := f.finrank_range_add_finrank_ker
  have hspan : Module.finrank L (rectSpan s U) ≤ Fintype.card (RectGen s U) :=
    finrank_range_le_card (R := L) (rectGenerators s U)
  have htarget : Module.finrank L (I → rectSpan s U) ≤ area U * P1_7_1.nodeRows s := by
    rw [Module.finrank_pi_fintype]
    apply (Finset.sum_le_sum (fun (_ : I) _ => hspan)).trans_eq
    rw [rectGen_card, Finset.sum_const, Finset.card_univ, ProximityPrize.Benchmark.IRSProfile.card_index,
      smul_eq_mul, P1_7_1.nodeRows]
    ac_rfl
  have hr := (LinearMap.range f).finrank_le.trans htarget
  omega

end
end KoalaRect

end Merged_KoalaRectPhysical

-- merged module KoalaRectRank
section Merged_KoalaRectRank

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16

namespace KoalaRect
noncomputable section
open K1_14 K1_14_1 K1_14_1_8
open K1 (I)
open scoped BigOperators Polynomial
open K1_14_1_8 (Position boundaryMap sourceCoord boundaryDegree sourceCoord_degree jetCoords coords_center independent_at_fraction strict_of_ker completeFinite)
open K1_14_1_5 (trueWidth trueWidth_eq_add)
open P1_7_1 (zero_of_strict_cutoff)

private def rectInclusion {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : rectComplete Crt word s W U →ₗ[L] complete Crt word s W :=
  Submodule.inclusion inf_le_left

private instance rectCompleteFinite {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : Module.Finite L (rectComplete Crt word s W U) := by
  let _ : Module.Finite L (complete Crt word s W) := completeFinite Crt word s W
  exact Module.Finite.of_injective (rectInclusion Crt word s W U)
    (Submodule.inclusion_injective inf_le_left)

private def rectBoundary {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) : rectComplete Crt word s W U →ₗ[L] (Position → L) :=
  (boundaryMap Crt word s W).comp (rectInclusion Crt word s W U)

private theorem rectBoundary_rank {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    Module.finrank L (rectBoundary Crt word s W U).range ≤
      Module.finrank FX (rectEvaluated Crt word s W U) := by
  classical
  let R := rectEvaluated Crt word s W U
  have : Module.Finite FX R := by
    change Module.Finite FX (Submodule.span FX ((rectComplete Crt word s W U).map centerEval.toLinearMap : Set Jet))
    exact Module.Finite.of_fg ((Module.Finite.iff_fg.mp inferInstance).span (A := FX))
  let F := rectBoundary Crt word s W U
  let b := Module.finBasis L F.range
  have hex (k : Fin (Module.finrank L F.range)) :
      ∃ P : rectComplete Crt word s W U, F P = (b k : Position → L) := (b k).property
  choose P hP using hex
  have hli : LinearIndependent L (fun k t =>
      (sourceCoord (P k : Source) t).coeff (boundaryDegree h s W t)) := by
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
      (boundaryDegree h s W) (fun k => sourceCoord_degree (rectInclusion Crt word s W U (P k))) hli
  let u (k : Fin (Module.finrank L F.range)) : R :=
    ⟨centerEval (P k : Source), Submodule.subset_span ⟨_, (P k).property, rfl⟩⟩
  have hu : LinearIndependent FX u := LinearIndependent.of_comp R.subtype heval
  simpa [F, R] using hu.fintype_card_le_finrank

private theorem rectStrict {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : I → L}
    {s : Shape} {W : ℕ} {U : Fin 2 → ℕ} (P : (rectBoundary Crt word s W U).ker)
    {j i a : ℕ} {e : Fin 2 →₀ ℕ} (hn : coeffAt (P.1 : Source) j i a e ≠ 0) :
    a + (i+j)*(131071+h) < W+(s.B+s.J)*(2*h)+j := by
  let q : (boundaryMap Crt word s W).ker :=
    ⟨rectInclusion Crt word s W U P.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp P.property)⟩
  exact strict_of_ker q hn

theorem rectTelescope {h : ℕ} (hraw : h ≤ 131070) {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ) :
    Module.finrank L (rectComplete Crt word s W U) ≤
      ∑ t ∈ Finset.range (W+1), Module.finrank FX (rectEvaluated Crt word s t U) := by
  induction W with
  | zero =>
    let F := rectBoundary Crt word s 0 U
    have hker : F.ker = ⊥ := by
      apply bot_unique
      intro P hP
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply zero_of_strict_cutoff hraw Crt s (P : Source) P.property.1.2
      intro j i a e hn
      simpa only [zero_add] using rectStrict (⟨P, hP⟩ : F.ker) hn
    have hr := F.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero] at hr
    simpa [← hr, F] using rectBoundary_rank Crt word s 0 U
  | succ W ih =>
    rw [Finset.sum_range_succ]
    let F := rectBoundary Crt word s (W+1) U
    have hmem (P : F.ker) : (P.1 : Source) ∈ rectComplete Crt word s W U := by
      refine ⟨⟨⟨?_, P.1.property.1.1.2⟩, P.1.property.1.2⟩, P.1.property.2⟩
      intro j i a e hb
      by_contra hn
      have he : trueEligible h s (W+1) j i a e := by
        by_contra hh
        exact hn (P.1.property.1.1.1 j i a e hh)
      have hl := rectStrict P hn
      exact hb ⟨he.1, he.2.1, he.2.2.1, by omega⟩
    let f := ((rectComplete Crt word s (W+1) U).subtype.comp F.ker.subtype).codRestrict _ hmem
    have hfound : Function.Injective f := by
      intro P Q he
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : rectComplete Crt word s W U => (x : Source)) he
    have hker := LinearMap.finrank_le_finrank_of_injective hfound
    have hr := F.finrank_range_add_finrank_ker
    have ha := rectBoundary_rank Crt word s (W+1) U
    change Module.finrank L F.range ≤ _ at ha
    omega

theorem rectAmbient_volume (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ)
    (hraw : h ≤ 131071) (hbox : U 0 + U 1 ≤ s.U) (hw : rawWidthCond h s W) :
    Module.finrank L (rectAmbient h s W U) =
      area U * shapeSum s (fun q j => W+1+j - q*(131071-h)) +
        2*h*area U*P1_7_1.poleRows s := by
  rw [rectAmbient_finrank _ _ _ _ hbox]
  have hsum : shapeSum s (trueWidth h s W) =
      shapeSum s (fun q j => W+1+j - q*(131071-h)) + 2*h*P1_7_1.poleRows s := by
    unfold P1_7_1.poleRows shapeSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro j hj
    exact trueWidth_eq_add hraw hw (by simpa using hq) (by simpa using hj)
  rw [hsum]
  ring

end
end KoalaRect

end Merged_KoalaRectRank

end Merged_KoalaRectRank

-- merged module FrontCore82258Model
section Merged_FrontCore82258Model

set_option Elab.async false

-- merged module GoldBranch6N5
section Merged_GoldBranch6N5
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_6_5
noncomputable section
open P3 (K I)
open P3_6 (TrueWeightLE  taylorLength)
open K1_13 (Row indexDegree)
open K1_13_5 (NodeFamily lowBox liftedBox graphBox mixed3)
open scoped BigOperators Polynomial
def Whole (f : Row 3) : Prop :=
  f ∣ K1_13_5.compatibilityNumerator f (taylorLength - 3)
def mixedBudget : ℕ :=
  let a := liftedBox (taylorLength + 1)
  let b := liftedBox (taylorLength + 2)
  mixed3 lowBox a b + (taylorLength - 1) * mixed3 lowBox graphBox b +
    taylorLength * mixed3 lowBox graphBox a
def invariantBudget : ℕ :=
  lowBox.b * (1 + (2 * (taylorLength + 1) - 7) * (lowBox.b - 1))
structure ProperCover (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)) where
  isolated : Finset K
  multiple : NodeFamily w Γ s
  invariant : NodeFamily w Γ s
  cover : Γ ⊆ isolated ∪ multiple.labels ∪ invariant.labels
  mixed : isolated.card + 2 * multiple.totalCap ≤ mixedBudget
  fresh : invariant.totalCap ≤ invariantBudget
  components : multiple.n + invariant.n ≤ 2 * invariantBudget
end
end P3_6_5
end
section
namespace P3_6_5_1
noncomputable section
open K1_13 (Geom Row Shape atJet)
open K1_13_5 (RegularAt compatibilityNumerator graphBox liftedBox separant)
open K1_13_5_4 (GeometricX GeoRow genericCoeff genericRow graph graphPoint
  InLiftedBox RepresentsOnGraph jetPoint regularLocus extendedAtJet)
open P3_6 (taylorLength physicalDegree)
open P3_6_5 (Whole mixedBudget)
open Polynomial
open scoped BigOperators
abbrev Coefficients := Fin taylorLength → GeometricX
abbrev CoefficientIdeal := Ideal (GeoRow taylorLength)
abbrev CurveIndex (n : ℕ) := Fin n × Ideal (GeoRow 3)
def coefficientPoint (S : (Polynomial Geom)) : Coefficients :=
  fun j => algebraMap Geom GeometricX (S.coeff j)
def oldCut (f : Row 3) : Row 3 := compatibilityNumerator f (taylorLength - 3)
def oldNext (f : Row 3) : Row 3 := compatibilityNumerator f (taylorLength - 2)
open K1_13_5_4_1 (compatibility_degree)
def oldCutIdeal (f : Row 3) : Ideal (GeoRow 3) :=
  Ideal.span {genericRow f, genericRow (oldCut f)}
def properComponents {n : ℕ} (f : Fin n → Row 3) : Finset (CurveIndex n) := by
  classical
  exact Finset.univ.biUnion fun i =>
    if Whole (f i) then ∅ else
      ((oldCutIdeal (f i)).retainedMinimalPrimes (genericRow (separant (f i)))).image
        (fun P => (i, P))
def componentLength (f : Row 3) (P : Ideal (GeoRow 3)) : ℕ∞ := by
  classical
  exact if hp : P.IsPrime then
    letI := hp
    let A := Localization.AtPrime P
    Module.length A (A ⧸ (oldCutIdeal f).map (algebraMap (GeoRow 3) A))
  else 0
def nextCutLocus (f : Row 3) (P : Ideal (GeoRow 3)) : Set (Fin 3 → GeometricX) :=
  {y | y ∈ regularLocus f P ∧ MvPolynomial.eval y (genericRow (oldNext f)) = 0}
def reconstruct (f : Row 3) (numerator : Fin taylorLength → GeoRow 4)
    (y : Fin 3 → GeometricX) : Coefficients :=
  fun i => MvPolynomial.eval (graphPoint f y) (numerator i) /
    MvPolynomial.eval y (genericRow (separant f)) ^ (taylorLength - 4)
structure LiftedChart (f : Row 3) where
  cut : GeoRow 4
  next : GeoRow 4
  numerator : Fin taylorLength → GeoRow 4
  graph_box : InLiftedBox (graph f) graphBox 1
  cut_box : InLiftedBox cut (liftedBox (taylorLength + 1)) (taylorLength - 1)
  next_box : InLiftedBox next (liftedBox (taylorLength + 2)) taylorLength
  coefficient_box : ∀ i, InLiftedBox (numerator i) (liftedBox taylorLength) (taylorLength - 2)
  cut_represents : RepresentsOnGraph f (oldCut f) cut
  next_represents : RepresentsOnGraph f (oldNext f) next
  actual : ∀ S : (Polynomial Geom), S.natDegree ≤ physicalDegree → RegularAt 2 f S →
    atJet (oldCut f) S = 0 ∧ atJet (oldNext f) S = 0 ∧
      reconstruct f numerator (jetPoint S) = coefficientPoint S
structure MixedSections {n : ℕ} (f : Fin n → Row 3) (T : ∀ i, LiftedChart (f i)) where
  length : CurveIndex n → ℕ
  degree : CurveIndex n → ℕ
  length_eq : ∀ a ∈ properComponents f, (length a : ℕ∞) = componentLength (f a.1) a.2
  length_pos : ∀ a ∈ properComponents f, 0 < length a
  total : (∑ a ∈ properComponents f, length a * degree a) ≤ mixedBudget
  points : ∀ a ∈ properComponents f, genericRow (oldNext (f a.1)) ∉ a.2 →
    (nextCutLocus (f a.1) a.2).Finite ∧ (nextCutLocus (f a.1) a.2).ncard ≤ degree a
  curves : ∀ a ∈ properComponents f, 2 ≤ length a →
    ∃ Q : CoefficientIdeal, Q.IsPrime ∧ (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ 1 ∧
      0 < degree a ∧ MvPolynomial.affineDegree Q ≤ (degree a : ℚ) ∧
      ∀ y ∈ regularLocus (f a.1) a.2,
        reconstruct (f a.1) (T a.1).numerator y ∈ MvPolynomial.zeroLocus GeometricX Q
end
end P3_6_5_1
end
section
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
namespace P3_6_5
noncomputable section
open P3 (I K node)
open K1_13_5 (NodeCapacity NodeFamily)
open Polynomial ProximityPrize.Benchmark
open scoped BigOperators
end
end P3_6_5
end
section
namespace P3_6_5_1
noncomputable section
open P3_6 (physicalDegree taylorLength)
open K1_13 (Geom Row atJet indexDegree)
open K1_13_5 (RegularAt separant graphBox liftedBox)
open K1_13_5_4 (GeometricX GeoRow InLiftedBox RepresentsOnGraph graph genericCoeff genericRow jetPoint)
open K1_13_5_4_1 (liftRaw liftSep graphRaw thirdVelocityNumerator thirdNumerator
  padJet jetNumerator centre partialFlow_lift generic_graph eval_genericRow graphPoint_of_actual)
open K1_13_7_1 (weight_const_mul_le weight_X_le)
open MvPolynomial
open Polynomial (hasseDeriv)
open scoped BigOperators Polynomial
open K1_13_5_4_1_1 (mul_bound partialFlow_bound liftSep_eq liftedStep_bound generic_bound totalWeight indexWeight topWeight heightWeight lift_weight fits fits_lifted)
open K1_13_5_4_1_2 (represents)
open K1_13_5_4_1 (atJet_padJet taylor_coefficients_aux genericCoeff_ne_zero third_atJet_zero actual_zero_of_represents)
local notation "W" => weightedTotalDegree
end
end P3_6_5_1
end
section
namespace P3_6_5
noncomputable section
open P3 (K)
open P3_6 ( taylorLength )
open K1_13 (Row Geom embed extend atJet)
open K1_13_5 (FirstRow RegularAt NodeFamily mixed3 lowBox graphBox liftedBox)
open Polynomial
open scoped BigOperators
end
end P3_6_5
end
section
set_option autoImplicit false
namespace P3_6_5_1_1
noncomputable section
open K1_13 (Row)
open K1_13_5 (graphBox liftedBox separant)
open K1_13_5_4 (InLiftedBox GeoRow GeometricX genericRow)
open K1_13_5_4_2 (JetPoint ExponentSpace boxExponents graphLocus graphCurve capBody mixedVolume4)
open P3_6 (taylorLength)
open P3_6_5 (Whole)
open P3_6_5_1 (oldCutIdeal)
open MvPolynomial
def factorCurves (f : Row 3) : Finset (Ideal (GeoRow 3)) := by
  classical
  exact if Whole f then ∅ else
    (oldCutIdeal f).retainedMinimalPrimes (genericRow (separant f))
abbrev lastBox := liftedBox (taylorLength + 2)
abbrev lastExponents := boxExponents lastBox taylorLength
abbrev lastMap := monomialMap GeometricX lastExponents
def sectionIdeal (f : Row 3) (P : Ideal (GeoRow 3)) :
    Ideal (MvPolynomial lastExponents GeometricX) :=
  (graphCurve f P).comap lastMap
def sectionDegree (f : Row 3) (P : Ideal (GeoRow 3)) : ℚ :=
  affineDegree (sectionIdeal f P)
structure GenericSection (f : Row 3) where
  polynomial : GeoRow 4
  support : InLiftedBox polynomial lastBox taylorLength
  points : Ideal (GeoRow 3) → Finset JetPoint
  card_eq : ∀ P ∈ factorCurves f, ((points P).card : ℚ) = sectionDegree f P
  proper : ∀ P ∈ factorCurves f, polynomial ∉ graphCurve f P
  roots : ∀ P ∈ factorCurves f, ∀ y ∈ points P,
    y ∈ graphLocus f P ∧ eval y polynomial = 0
  off_other_curves : ∀ P ∈ factorCurves f, ∀ P' ∈ factorCurves f, P ≠ P' →
    ∀ y ∈ points P, y ∉ graphLocus f P'
end
end P3_6_5_1_1
end
section
set_option autoImplicit false
namespace P3_6_5_1_1
noncomputable section
open K1_13 (Row Geom Shape)
open K1_13_5 (separant)
open K1_13_5_4 (GeometricX GeoRow genericCoeff genericCoeff_injective genericRow
  liftRow regularLocus graphPoint)
open K1_13_5_4_2 (boxExponents graphCurve eval_represents_iff)
open P3_6 (taylorLength)
open P3_6_5 (Whole)
open P3_6_5_1 (oldCut oldCutIdeal properComponents CurveIndex componentLength nextCutLocus
  oldNext LiftedChart)
open MvPolynomial RingTheory.Sequence
open scoped BigOperators Polynomial
open K1_13_5_4_2_1 (quotient_regular_iff graph_dimension)
open K1_13_5_4_2 (graphPoint_injective)
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end P3_6_5_1_1
end
section
set_option autoImplicit false
namespace P3_6_5_1_1_2
noncomputable section
open K1_13 (Row)
open K1_13_5 (lowerTangent)
open K1_13_5_4 (GeoRow GeometricX genericRow liftRow graph graphIdeal)
open P3_6_5_1 (LiftedChart oldCutIdeal)
open K1_13_5_4_2_3 (OpenRing onOpen onOpen_kills onOpen_isUnit onOpen_hom_ext
  openLift openLift_onOpen sep liftedSep)
open MvPolynomial
open K1_13_5_4_2_3 (three_isUnit graph_coord_unique represents_vanish)
def threeCut (f : Row 3) (T : LiftedChart f) : Ideal (GeoRow 4) :=
  graphIdeal f ⊔ Ideal.span {T.cut}
abbrev OldOpen (f : Row 3) := OpenRing (oldCutIdeal f) (sep f)
abbrev GraphOpen (f : Row 3) (T : LiftedChart f) := OpenRing (threeCut f T) (liftedSep f)
abbrev oldMap (f : Row 3) := onOpen (oldCutIdeal f) (sep f)
abbrev graphMap (f : Row 3) (T : LiftedChart f) := onOpen (threeCut f T) (liftedSep f)
private def newJet (f : Row 3) : OldOpen f :=
  -oldMap f (genericRow (lowerTangent f)) *
    ↑(((three_isUnit ((oldMap f).comp C)).mul (onOpen_isUnit (oldCutIdeal f) (sep f))).unit⁻¹)
private theorem newJet_eq (f : Row 3) :
    oldMap f (genericRow (lowerTangent f)) + 3 * newJet f * oldMap f (sep f) = 0 := by
  let a := oldMap f (genericRow (lowerTangent f))
  let s := oldMap f (sep f)
  let u := ((three_isUnit ((oldMap f).comp C)).mul (onOpen_isUnit (oldCutIdeal f) (sep f))).unit
  have hu : (u : OldOpen f) = 3 * s := IsUnit.unit_spec _
  change a + 3 * (-a * (↑u⁻¹ : OldOpen f)) * s = 0
  calc
    _ = a + -a * ((↑u⁻¹ : OldOpen f) * (u : OldOpen f)) := by rw [hu]; ring
    _ = 0 := by simp
private def substitute (f : Row 3) : GeoRow 4 →+* OldOpen f :=
  eval₂Hom ((oldMap f).comp C) (Fin.snoc (fun i => oldMap f (MvPolynomial.X i)) (newJet f))
@[simp] private theorem substitute_lift (f : Row 3) (p : GeoRow 3) :
    substitute f (liftRow p) = oldMap f p := by
  rw [substitute, liftRow, eval₂Hom_rename, Fin.snoc_comp_castSucc]
  have h : eval₂Hom ((oldMap f).comp C) (fun i : Fin 3 => oldMap f (MvPolynomial.X i)) = oldMap f := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  rw [h]
private theorem substitute_last (f : Row 3) :
    substitute f (MvPolynomial.X (Fin.last 3)) = newJet f := by
  rw [substitute, eval₂Hom_X']
  exact Fin.snoc_last _ _
private theorem substitute_graph (f : Row 3) : substitute f (graph f) = 0 := by
  rw [graph, map_add, map_mul, map_mul, map_ofNat, substitute_lift, substitute_lift,
    show (3 : Fin 4) = Fin.last 3 from rfl, substitute_last]
  exact newJet_eq f
private theorem substitute_kills (f : Row 3) (T : LiftedChart f) :
    threeCut f T ≤ RingHom.ker (substitute f) := by
  have hG : graphIdeal f ≤ RingHom.ker (substitute f) := by
    rw [graphIdeal, Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.mem_ker]
    refine ⟨?_, substitute_graph f⟩
    rw [substitute_lift]
    exact onOpen_kills (Ideal.subset_span (by simp))
  have hs : IsUnit (substitute f (liftedSep f)) := by
    rw [substitute_lift]
    exact onOpen_isUnit _ _
  refine sup_le hG ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ?_))
  apply (represents_vanish T.cut_represents _ hG hs).mpr
  rw [substitute_lift]
  exact onOpen_kills (Ideal.subset_span (by simp))
private def graphToOld (f : Row 3) (T : LiftedChart f) : GraphOpen f T →+* OldOpen f :=
  openLift _ _ (substitute f) (substitute_kills f T)
    (by rw [substitute_lift]; exact onOpen_isUnit _ _)
private theorem graphToOld_on (f : Row 3) (T : LiftedChart f) (b : GeoRow 4) :
    graphToOld f T (graphMap f T b) = substitute f b := by
  rw [graphToOld, openLift_onOpen]
private theorem oldToGraph_kills (f : Row 3) (T : LiftedChart f) :
    oldCutIdeal f ≤ RingHom.ker ((graphMap f T).comp (rename Fin.castSucc).toRingHom) := by
  let b := (graphMap f T).comp (rename Fin.castSucc).toRingHom
  have hG : graphIdeal f ≤ RingHom.ker (graphMap f T) := fun u hu =>
    RingHom.mem_ker.mpr (onOpen_kills (show u ∈ threeCut f T from Ideal.mem_sup_left hu))
  change oldCutIdeal f ≤ RingHom.ker b
  rw [oldCutIdeal, Ideal.span_insert, sup_le_iff]
  rw [Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
  refine ⟨hG (show liftRow (genericRow f) ∈ graphIdeal f from
    Ideal.subset_span (by simp)), RingHom.mem_ker.mpr ?_⟩
  exact (represents_vanish T.cut_represents _ hG (onOpen_isUnit _ _)).mp
    (onOpen_kills (show T.cut ∈ threeCut f T from
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
private def oldToGraph (f : Row 3) (T : LiftedChart f) : OldOpen f →+* GraphOpen f T :=
  openLift _ _ ((graphMap f T).comp (rename Fin.castSucc).toRingHom)
    (oldToGraph_kills f T) (onOpen_isUnit (threeCut f T) (liftedSep f))
@[simp] private theorem oldToGraph_on (f : Row 3) (T : LiftedChart f) (a : GeoRow 3) :
    oldToGraph f T (oldMap f a) = graphMap f T (liftRow a) :=
  openLift_onOpen _ _ ((graphMap f T).comp (rename Fin.castSucc).toRingHom)
    (oldToGraph_kills f T) (onOpen_isUnit (threeCut f T) (liftedSep f)) a
def graphEquiv (f : Row 3) (T : LiftedChart f) : OldOpen f ≃+* GraphOpen f T := by
  refine RingEquiv.ofRingHom (oldToGraph f T) (graphToOld f T) ?_ ?_
  · apply onOpen_hom_ext
    have hcomp : (graphToOld f T).comp (graphMap f T) = substitute f :=
      RingHom.ext (graphToOld_on f T)
    rw [RingHom.comp_assoc, RingHom.id_comp, hcomp]
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [substitute, liftRow]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hG : graphMap f T (graph f) = 0 :=
          onOpen_kills (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
        have he := DFunLike.congr_arg (oldToGraph f T) (newJet_eq f)
        rw [map_add, map_mul, map_mul, map_ofNat, map_zero, oldToGraph_on, oldToGraph_on] at he
        have h := graph_coord_unique f (graphMap f T) (onOpen_isUnit _ _) hG he
        rw [RingHom.comp_apply, substitute_last]
        exact h.symm
      · simp [substitute, liftRow]
  · apply onOpen_hom_ext
    apply RingHom.ext
    intro a
    simp [graphToOld_on]
@[simp] theorem graphEquiv_on (f : Row 3) (T : LiftedChart f) (a : GeoRow 3) :
    graphEquiv f T (oldMap f a) = graphMap f T (liftRow a) :=
  oldToGraph_on f T a
end
end P3_6_5_1_1_2
end
section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace P3_6_5_1_2
noncomputable section
open K1_13 (Row)
open K1_13_5 (compatibilityNumerator separant tangentNumerator)
open K1_13_5_4 (GeoRow genericRow genericCoeff genericCoeff_injective)
open K1_13_5_4_3 (TangentStable)
open K1_13_5_4_3_1 (tangentNumerator_add tangentNumerator_mul)
open P3_6 (taylorLength)
open P3_6_5 (Whole)
open P3_6_5_1 (oldCut oldNext oldCutIdeal componentLength )
open Polynomial
open K1_13_5_4_3_1 (flat_rowToGeo rowToGeo_eq tangent_self)
open K1_13_5_4_3_3 (generic_cut_regular)
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end P3_6_5_1_2
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace P3_6_5_2
noncomputable section
open K1_13 (Geom)
open K1_13_5_5 K1_13_5_5_2 K1_13_5_5_2_1
open P3_6 (physicalDegree)
open MvPolynomial
open scoped BigOperators Polynomial TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
open K1_13_5_5_2_1 (monic_chart_aux)
open K1_13_5_5_2_1 (commonFactor_monic trimmedValue_monic trimmedValue_dvd)
open P0_9_5_2 (eval_divisions)
end
end P3_6_5_2
end

end Merged_GoldBranch6N5

-- merged module UpperBranch7
section Merged_UpperBranch7
set_option Elab.async false
set_option autoImplicit true
section
namespace P1_7_7
noncomputable section
open Polynomial MvPolynomial
open P1 (I K node p)
open K1_14 (FX L seedEmbedding)
open K1_14_6 (Biform ClosedField rootPoint)
abbrev box (a b : ℕ) := restrictBidegree (Fin 2) FX a b
structure CRTChart (w : ℕ) where
  denominator : Biform
  numerator : (Polynomial Biform)
  degree_numerator : numerator.natDegree < 2 * w
  bound_denominator : denominator ∈ box 0 (2 * w)
  bound_numerator : ∀ j, numerator.coeff j ∈ box 0 (2 * w)
end
end P1_7_7
end
section
namespace P1_7_7
noncomputable section
open Polynomial Finset MvPolynomial ProximityPrize.Benchmark
open scoped BigOperators
open P1 (K I node agreement blockLength)
open K1_14 (FX)
open K1_14_6 (Biform ClosedField rootPoint)
open K1_14_6 (card_le_sum_cover)
open K1_14_6_2 (closedPoint eval_extend)
end
end P1_7_7
end
section
namespace P1_7_7
open P1 (HighBand agreement blockLength)
open P1_7 (degreeAt   quotientOrder   ceilRatio )
end P1_7_7
end
section
namespace P1_7_7
noncomputable section
open MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial
open P1 (K)
open P1_7 (regularRoot)
open K1_14 (Equation FX SeedBound atMark)
open K1_14_6 (ClosedField)
open K1_14_6_2 (closedPoint)
end
end P1_7_7
end
section
namespace P1_7_7
noncomputable section
open MvPolynomial
open K1_14_6 (ClosedField)
open scoped BigOperators
end
end P1_7_7
end
section
namespace P1_7_7
noncomputable section
open Polynomial MvPolynomial
open P1 (AnchorModel AnchoredFamily HighBand I K agreement node p)
open P1_7 (AdjacentChart GradeIndex  Reduced regularRoot grades )
open K1_14 (Equation FX L SeedBound seedEmbedding)
open scoped BigOperators
end
end P1_7_7
end
section
namespace P1_7_7_1
noncomputable section
open Polynomial Module K1_14_1
open K1_14 (L)
open scoped Polynomial BigOperators
open K1_14_1_1 (quotientBasis mulMatrix mulMatrix_entry mulMatrix_specialize mulMatrix_det_ne_zero eval_map_constants)
end
end P1_7_7_1
end
section
namespace P1_7_7_1
noncomputable section
open P1 (AnchorModel AnchoredFamily K p)
open P1_7 (AdjacentChart)
open K1_14 (L FX liftPoly seedEmbedding)
open K1_14_1 (PoleData CRTLift MarkResidues seedPair)
open K1_14_6 (Biform rootPoint)
open P1_7_7 (CRTChart box)
open MvPolynomial (mem_restrictBidegree mem_restrictBidegree_mono mul_mem_restrictBidegree)
open Polynomial
open scoped Polynomial BigOperators
end
end P1_7_7_1
end
section
set_option autoImplicit false
namespace P1_7_7_2
noncomputable section
open Polynomial
open scoped BigOperators
end
end P1_7_7_2
end
section
set_option autoImplicit false
namespace P1_7_7_2
noncomputable section
open P1 (K p)
open K1_14 (Equation FX SeedBound seedEmbedding atX liftPoly)
open K1_14_6 (Biform)
open K1_14_6_1 (flatten separant     cleared
  markEval eval_cleared derivativeAt)
open P1_7_7 (box)
open MvPolynomial
open scoped Polynomial
local notation "Y" => MvPolynomial.X (R := FX) (none : Option (Fin 2))
end
end P1_7_7_2
end
section
set_option autoImplicit false
namespace P1_7_7_2
noncomputable section
open P1 (I K node p)
open P1_7 (regularRoot)
open P1_7_7 (CRTChart box  )
open K1_14 (L FX seedEmbedding)
open K1_14_6 (Biform)
open K1_14_6_1 (flatten separant   markEval eval_flatten )
open Polynomial MvPolynomial ProximityPrize.Benchmark
open scoped BigOperators
end
end P1_7_7_2
end
section
namespace P1_7_7_3
noncomputable section
open MvPolynomial
open scoped BigOperators
end
end P1_7_7_3
end
section
namespace P1_7_7_3
noncomputable section
open MvPolynomial Filter
variable {k σ : Type*} [Field k]
end
end P1_7_7_3
end
section
namespace P1_7_7_3
noncomputable section
open MvPolynomial
open scoped BigOperators
end
end P1_7_7_3
end

end Merged_UpperBranch7

-- merged module GoldBranch7
section Merged_GoldBranch7
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_7
open P3 (HighBand)
abbrev Bank := P1_7.Bank
abbrev Stage := P1_7.Stage
abbrev Grade := P1_7.Grade
def terminal : HighBand → Bank
  | .h2274 => ⟨⟨6600,9172,1952,211000⟩,0x1e372113d00000,0xae27f29bc6cc⟩
  | .h2294 => ⟨⟨7550,10506,2218,234728⟩,0x2cfea55aa80000,0x129e297a45c0c⟩
  | .h7773 => ⟨⟨124,173,32,946⟩,0xc4fd80000,22832869⟩
def stages : HighBand → List Stage
  | .h2274 =>
    [⟨0, ⟨⟨76,105,23,862⟩,0x345100000,3635193⟩, ⟨⟨359,499,105,11883⟩,0x14006680000,0x64b8343e⟩⟩,
     ⟨1, ⟨⟨80,111,24,1024⟩,0x3c7300000,4477423⟩, ⟨⟨356,495,104,14432⟩,0x137d3580000,0x616d5567⟩⟩,
     ⟨2, ⟨⟨90,125,27,1032⟩,0x558480000,7136131⟩, ⟨⟨391,543,114,15483⟩,0x19c04900000,0x8cc85625⟩⟩,
     ⟨3, ⟨⟨99,137,30,1063⟩,0x722180000,10343855⟩, ⟨⟨429,596,126,16288⟩,0x222a41c0000,0xcd26d8f5⟩⟩,
     ⟨4, ⟨⟨106,147,32,1146⟩,0x8b45c0000,13594640⟩, ⟨⟨483,671,142,16629⟩,0x30bbe980000,0x14954ceae⟩⟩,
     ⟨5, ⟨⟨115,159,35,1187⟩,0xb24d00000,18685854⟩, ⟨⟨521,724,153,17608⟩,0x3d118e80000,0x1bd78704c⟩⟩,
     ⟨6, ⟨⟨114,158,34,1481⟩,0xab2c00000,17916156⟩, ⟨⟨585,813,172,18018⟩,0x56714d40000,0x2c405b86b⟩⟩,
     ⟨10, ⟨⟨142,197,43,1768⟩,0x14bde80000,43318982⟩, ⟨⟨666,926,195,23938⟩,0x7f04c380000,0x4a1c95ad2⟩⟩,
     ⟨16, ⟨⟨195,270,60,1985⟩,0x35dfb80000,0x921d91e⟩, ⟨⟨869,1208,255,30502⟩,0x11a29c000000,0xd6957b128⟩⟩,
     ⟨18, ⟨⟨236,327,73,1859⟩,0x5f7bb40000,0x139cbdb4⟩, ⟨⟨1028,1429,302,30599⟩,0x1d31d5640000,0x1a41f86f48⟩⟩,
     ⟨24, ⟨⟨234,324,73,2988⟩,0x5daf840000,0x130a6f27⟩, ⟨⟨1267,1761,373,36637⟩,0x36b2a6f80000,0x3c9863ad3c⟩⟩,
     ⟨32, ⟨⟨261,362,81,5153⟩,0x813b280000,0x1d6fb003⟩, ⟨⟨1466,2038,431,46668⟩,0x54997c200000,0x6c7e6759da⟩⟩,
     ⟨36, ⟨⟨250,347,75,47631⟩,0x6ece680000,0x18392b4c⟩, ⟨⟨1215,1689,356,84012⟩,0x3011c0200000,0x33175ef1d6⟩⟩,
     ⟨54, ⟨⟨444,615,137,5303⟩,0x274cf340000,0xf2191e37⟩, ⟨⟨2194,3050,645,71333⟩,0x11b429fac0000,0x21f78372cbf⟩⟩,
     ⟨81, ⟨⟨680,942,212,6492⟩,0x8dc48280000,0x538e63a35⟩, ⟨⟨3385,4705,995,96391⟩,0x40f5ebab00000,0xc029d47a706⟩⟩,
     ⟨135, ⟨⟨998,1383,310,11820⟩,0x1bdf3ba00000,0x181eba870b⟩, ⟨⟨5282,7341,1556,154211⟩,0xf7195a1840000,0x4741ba66013a⟩⟩]
  | .h2294 =>
    [⟨0, ⟨⟨73,101,22,878⟩,0x2e5640000,3108650⟩, ⟨⟨352,489,103,10763⟩,0x12dda700000,0x5cfd94a5⟩⟩,
     ⟨1, ⟨⟨78,108,24,1006⟩,0x392740000,4103823⟩, ⟨⟨345,480,101,13083⟩,0x11c61f80000,0x564a51c0⟩⟩,
     ⟨2, ⟨⟨86,119,26,1061⟩,0x4b3780000,5931589⟩, ⟨⟨385,535,112,13830⟩,0x188bf840000,0x84679137⟩⟩,
     ⟨3, ⟨⟨94,130,29,1105⟩,0x633bc0000,8531244⟩, ⟨⟨411,572,120,15084⟩,0x1dec1a80000,0xad1e0c80⟩⟩,
     ⟨4, ⟨⟨102,141,31,1166⟩,0x7cec00000,11621252⟩, ⟨⟨438,609,128,16326⟩,0x2436d340000,0xde912dc3⟩⟩,
     ⟨5, ⟨⟨108,150,33,1260⟩,0x948040000,14840297⟩, ⟨⟨522,726,153,15779⟩,0x3d548e40000,0x1c16ef1c7⟩⟩,
     ⟨6, ⟨⟨108,149,33,1589⟩,0x948040000,14526868⟩, ⟨⟨570,792,167,16543⟩,0x4fc3e700000,0x27c2e15db⟩⟩,
     ⟨10, ⟨⟨142,197,43,1679⟩,0x14bde80000,43318982⟩, ⟨⟨696,968,204,20721⟩,0x910a3980000,0x5884788a7⟩⟩,
     ⟨16, ⟨⟨163,226,50,3079⟩,0x1f8a780000,75401397⟩, ⟨⟨851,1183,249,27859⟩,0x108708880000,0xc4f2a7606⟩⟩,
     ⟨18, ⟨⟨221,306,68,1918⟩,0x4e346c0000,0xf032b8c⟩, ⟨⟨952,1324,279,29044⟩,0x17270e900000,0x1350bb1fb5⟩⟩,
     ⟨24, ⟨⟨212,294,65,3972⟩,0x44e9c40000,0xcc1a54f⟩, ⟨⟨1115,1550,329,35921⟩,0x255cff880000,0x2473d5ffe4⟩⟩,
     ⟨32, ⟨⟨261,362,82,4794⟩,0x826c0c0000,0x1db6eefa⟩, ⟨⟨1463,2034,430,42399⟩,0x54106e900000,0x6b9d823520⟩⟩,
     ⟨36, ⟨⟨246,341,75,46786⟩,0x6ae4280000,0x16e7d3b2⟩, ⟨⟨1220,1696,357,67968⟩,0x309db61c0000,0x33e3754396⟩⟩,
     ⟨42, ⟨⟨279,386,85,43857⟩,0x9b80980000,0x25892b87⟩, ⟨⟨1240,1725,359,125646⟩,0x32a0cb700000,0x370899d961⟩⟩,
     ⟨54, ⟨⟨534,740,167,4011⟩,0x44f1df00000,0x1ff6e1863⟩, ⟨⟨2252,3131,661,63840⟩,0x131ef423c0000,0x25ab1ba8825⟩⟩,
     ⟨81, ⟨⟨637,883,197,7007⟩,0x73e2ad80000,0x401d0f0c6⟩, ⟨⟨3474,4830,1019,88004⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
     ⟨100, ⟨⟨774,1072,239,8364⟩,0xcf60ca00000,0x8af950b98⟩, ⟨⟨4170,5798,1223,106403⟩,0x7934721300000,0x1ba1a89b2ba1⟩⟩,
     ⟨135, ⟨⟨1042,1443,329,10486⟩,0x201c60040000,0x1cf53a5560⟩, ⟨⟨5487,7630,1607,140227⟩,0x113c22e7a00000,0x52bdbe618ec3⟩⟩]
  | .h7773 =>
    [⟨0, ⟨⟨11,15,3,125⟩,55574528,2194⟩, ⟨⟨20,28,4,256⟩,0xdc00000,17031⟩⟩,
     ⟨2, ⟨⟨21,29,6,151⟩,0x13cc0000,24733⟩, ⟨⟨38,53,9,375⟩,0x5d840000,211909⟩⟩,
     ⟨5, ⟨⟨34,47,10,230⟩,0x4f100000,156979⟩, ⟨⟨64,89,15,587⟩,0x1a3600000,1564938⟩⟩,
     ⟨10, ⟨⟨54,75,16,378⟩,0x12f140000,957077⟩, ⟨⟨101,141,24,985⟩,0x64f3c0000,9562298⟩⟩]
end P3_7
end
section
namespace P3_7
open P3 (HighBand agreement p blockLength)
abbrev degreeAt := P1_7.degreeAt
abbrev quotientOrder := P1_7.quotientOrder
def gap (hi : ℕ) := agreement - degreeAt hi
def scale (hi : ℕ) := agreement * gap hi
def muNum (hi : ℕ) := agreement * (blockLength - degreeAt hi)
def lambdaNum (hi : ℕ) := blockLength * gap hi
abbrev ceilRatio := P1_7.ceilRatio
abbrev singularDegree := P1_7.singularDegree
abbrev singularFee := P1_7.singularFee
def persistentFee (lo hi e v : ℕ) : ℕ :=
  let t := lambdaNum hi * quotientOrder lo
  let a := muNum hi + 2 * t * (e - 1)
  let b := 2 * hi * muNum hi + 2 * t * v
  ceilRatio (e * b^2 + 2 * v * a * b) ((scale hi)^2) + e
def properFee (lo hi e v : ℕ) : ℕ :=
  let bc := quotientOrder lo + 1
  let ac := 1 + bc * (e - 1)
  let cc := bc * v + 2 * hi
  let bn := lambdaNum hi * quotientOrder lo
  let an := muNum hi + bn * (e - 1)
  let cn := bn * v + 2 * hi * muNum hi
  ceilRatio (e * cc * cn +
    v * (cn * ((2*e-2)*bc + ac) + cc * ((2*e-2)*bn + an)) +
    v^2 * ((ac - 2*bc) * bn + an * bc)) (scale hi)
def flatFee (hi v : ℕ) : ℕ := ceilRatio (P3.t * (p+1) * v) (gap hi)
def tangentFee (lo hi e v : ℕ) : ℕ := properFee lo hi e v + flatFee hi v + e
def wholePrice (lo hi e v : ℕ) : ℕ :=
  if v = 0 then e else singularFee e v +
    if e ≤ 2 then persistentFee lo hi e v else tangentFee lo hi e v
structure GradeOK (lo hi fullU cap e : ℕ) (g : Grade) : Prop where
  sub : g.slots ≤ fullU
  separant : singularDegree e g.seedCap < p
  flat : e * degreeAt hi + g.seedCap < p
  fee : wholePrice lo hi e g.seedCap ≤ cap
theorem grade_of_literals {lo hi fullU cap e v U D m price : ℕ}
    (hU : U ≤ fullU) (hD : singularDegree e v = D) (hDp : D < p)
    (hm : e * degreeAt hi + v = m) (hmp : m < p)
    (hprice : wholePrice lo hi e v = price) (hle : price ≤ cap) :
    GradeOK lo hi fullU cap e ⟨v,U⟩ :=
  ⟨hU, hD.le.trans_lt hDp, hm.le.trans_lt hmp, hprice.le.trans hle⟩
end P3_7
end
section
namespace P3_7
open P3 (K HighBand)
abbrev PrefixFees := P1_7.PrefixFees
def fees : HighBand → PrefixFees
  | .h2274 => ⟨0xc904390c91470f, 0x17d3980110, 0x2ff61282b53d4, 0x509cd82b45d562, 0x198fe0fe4a37, 0x77b6ff61e2a14⟩
  | .h2294 => ⟨0xb8a9a55071628c, 0x19d622fd92, 0x2e2cc452ad45f, 0x4de68be1bd94f6, 0x241721d0f19c, 0x94c0f66257b34⟩
  | .h7773 => ⟨0x25f3ecf8e7b30, 15469025, 0xe395400f361, 0x766d97f5fb4, 0x28950a2d5, 0x7d0bf001f82⟩
structure PrefixBooks (b : HighBand) where
  loss : Finset K
  point : Finset K
  lowSeed : Finset K
  lowJet : Finset K
  fixedODE : Finset K
  content : Finset K
  loss_le : loss.card ≤ (fees b).loss
  point_le : point.card ≤ (fees b).point
  lowSeed_le : lowSeed.card ≤ (fees b).lowSeed
  lowJet_le : lowJet.card ≤ (fees b).lowJet
  fixedODE_le : fixedODE.card ≤ (fees b).fixedODE
  content_le : content.card ≤ (fees b).content
noncomputable def PrefixBooks.union {b} (B : PrefixBooks b) : Finset K := by
  classical exact B.loss ∪ B.point ∪ B.lowSeed ∪ B.lowJet ∪ B.fixedODE ∪ B.content
end P3_7
end
section
namespace P3_7
noncomputable section
open Polynomial
open P3 (HighBand AnchorModel AnchoredFamily K p node twist agreement)
open K1_14 (L FX Seeds Equation Shape Jet Banks SeedBound liftPoly graphEval atX atMark
  jetAt triangle slots shapeSum)
open K1_14_3 (Surface Parent)
open scoped BigOperators
def fullCutoff (s : Shape) := s.m * agreement - 1
def buffered (h r : ℕ) (s : Shape) := fullCutoff s - 2*h*r
abbrev debit := P1_7.debit
structure BufferedPair (h : ℕ) (rows : Banks) (s : Stage) where
  free : Jet
  moving : Jet
  free_ne : free ≠ 0
  moving_ne : moving ≠ 0
  free_mem : free ∈ rows s.free.shape (buffered h s.reserve s.free.shape)
  moving_mem : moving ∈ rows s.moving.shape (buffered h s.reserve s.moving.shape)
  no_moving : K1_14_3.NoMovingCommon free moving
abbrev Pairs (b : HighBand) (h : ℕ) (rows : Banks) :=
  ∀ s ∈ stages b, BufferedPair h rows s
def BankPass (rows : Banks) (s : Shape) (q : Surface) : Prop :=
  ∀ P ∈ rows s (fullCutoff s), P ∈ q.asIdeal
def PairPass {h rows s} (pair : BufferedPair h rows s) (q : Surface) : Prop :=
  BankPass rows s.free.shape q ∧ BankPass rows s.moving.shape q ∧
    K1_14_3R.compatible pair.free pair.moving q
def MarkOn {u del} (M : AnchorModel u del) {Γ} (F : AnchoredFamily M Γ)
    (q : Surface) (γ : K) : Prop :=
  q.asIdeal ≤ RingHom.ker
    (eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
      (atX (F.scalar γ).derivative))
structure PrefixInventory (b : HighBand) {u del} (M : AnchorModel u del) {Γ}
    (F : AnchoredFamily M Γ) {rows : Banks} (pairs : Pairs b M.overhead.toNat rows) where
  books : PrefixBooks b
  parents : Finset Surface
  geometric : ∀ q ∈ parents, Parent q
  stage_pass : ∀ q ∈ parents, ∀ s (hs : s ∈ stages b), 0 < s.reserve →
    PairPass (pairs s hs) q
  terminal_pass : ∀ q ∈ parents, BankPass rows (terminal b).shape q
  covers : ∀ γ ∈ Γ, γ ∈ books.union ∨ ∃ q ∈ parents, MarkOn M F q γ
def curveUnit (hi g : ℕ) : ℚ :=
  let d := degreeAt hi
  (2*(g : ℚ)-1) * (1 + 2*((P3.blockLength : ℚ)/agreement)*d) +
    ((P3.blockLength - d : ℕ) : ℚ) / gap hi
def jointGain (h : ℕ) (s : Shape) (E v : ℕ) : ℕ :=
  shapeSum s fun q j =>
    let g := (q-j)/E
    let x := s.m*agreement+j - q*(131071-h)
    let c := fun a => slots s.U (a*v)
    (∑ a ∈ Finset.range g, (c a - c (a+1)) * (x - 2*h*(j+a))) +
      c g * (x - 2*h*(j+g))
end
end P3_7
end
section
namespace P3_7
open P3 (HighBand agreement p)
local notation "r!" x "," y "," z => grade_of_literals (D := x) (m := y) (price := z)
  (by decide) rfl (by decide) rfl (by decide) rfl (by decide)
private theorem guard {lo hi m B top edge : ℕ}
    (hl : 0 < lo) (hh : hi ≤ 33249) (ht : m*agreement = top) (hp : 0 < top)
    (hc : top < p) (hw : B*(131071-lo) = edge) (he : edge ≤ top) :
    0 < lo ∧ hi ≤ 33249 ∧ 0 < m*agreement ∧ m*agreement < p ∧ B*(131071-lo) ≤ m*agreement :=
  ⟨hl, hh, ht.symm ▸ hp, ht.symm ▸ hc, hw.le.trans (he.trans ht.ge)⟩
local notation "g!" t "," w => guard (top := t) (edge := w) (by decide) (by decide) rfl
  (by decide) (by decide) rfl (by decide)
end P3_7
end
section
namespace P3_7
noncomputable section
open P3 (K I node p agreement blockLength AnchorModel AnchoredFamily)
open K1_14_2_4 (taylorPower ordinateBound)
open P1_7_3 (persistentNodes hits_persistent section_bounds regular_chart persistent_taylor)
open Finset Polynomial ProximityPrize.Benchmark
end
end P3_7
end
section
namespace P3_7
noncomputable section
open Polynomial
open P3 (HighBand AnchorModel AnchoredFamily agreement p)
open K1_14 (Banks Jet Equation SeedBound)
open K1_14_3 (Surface Parent ProjectedProduct OrderAt)
open K1_14_4 (seedDegree seedDegree_le_iff)
end
end P3_7
end

end Merged_GoldBranch7

-- merged module HighCore82258Data
section Merged_HighCore82258Data

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace HighCore82258

abbrev agreement : ℕ := 179886
abbrev heightCap : ℕ := 33443
abbrev Bank := P1_7.Bank
abbrev Stage := P1_7.Stage
abbrev Grade := P1_7.Grade
abbrev debit := P1_7.debit

inductive Band where
  | h2367 | h2395 | h7773
  deriving DecidableEq

open K1_14 (Shape shapeSum triangle slots)
def start : Band → ℕ
  | .h2367 => 2414
  | .h2395 => 2536
  | .h7773 => 7773
def finish : Band → ℕ
  | .h2367 => 2535
  | .h2395 => 7772
  | .h7773 => 33443
def terminal : Band → Bank
  | .h2367 => ⟨⟨4500,6256,1323,315000⟩,0x98969fb680000,0x2586075c1890⟩
  | .h2395 => ⟨⟨7550,10506,2218,180000⟩,0x2cfea55aa80000,0x129e297a45c0c⟩
  | .h7773 => ⟨⟨124,173,32,900⟩,0xc4fd80000,0x15c66e5⟩
def grades : Band → List Grade
  | .h2367 => []
  | .h2395 => [⟨338,172349⟩, ⟨333,173304⟩, ⟨327,179574⟩, ⟨322,177387⟩, ⟨317,175478⟩, ⟨311,176977⟩, ⟨305,177384⟩, ⟨299,176903⟩, ⟨292,178309⟩, ⟨285,178543⟩, ⟨277,179864⟩, ⟨269,179838⟩, ⟨261,178760⟩, ⟨251,179370⟩, ⟨240,179648⟩, ⟨228,179554⟩, ⟨214,179916⟩, ⟨199,179883⟩, ⟨183,179596⟩, ⟨165,179633⟩, ⟨145,179890⟩, ⟨124,179925⟩, ⟨102,179808⟩, ⟨78,179897⟩, ⟨53,179864⟩, ⟨26,180000⟩]
  | .h7773 => [⟨26,821⟩, ⟨25,771⟩, ⟨23,796⟩, ⟨20,855⟩, ⟨16,879⟩, ⟨10,900⟩, ⟨3,899⟩]
def stages : Band → List Stage
  | .h2367 => [⟨0,⟨⟨76,105,23,876⟩,0x345100000,0x3777f9⟩,⟨⟨437,608,128,16460⟩,0x2407b5c0000,0xdd657d32⟩⟩,
    ⟨1,⟨⟨83,115,25,972⟩,0x439080000,0x4ed4ac⟩,⟨⟨436,606,128,19573⟩,0x23d8b880000,0xdb115372⟩⟩,
    ⟨2,⟨⟨92,127,28,1030⟩,0x5c3600000,0x75b415⟩,⟨⟨508,706,149,20147⟩,0x389233c0000,0x19280bd7d⟩⟩,
    ⟨3,⟨⟨99,137,30,1121⟩,0x722180000,0x9dd5af⟩,⟨⟨492,686,144,24446⟩,0x33533580000,0x1656b0db4⟩⟩,
    ⟨4,⟨⟨107,148,33,1188⟩,0x917680000,0xd8f2fa⟩,⟨⟨525,731,154,26591⟩,0x3e6d7fc0000,0x1cdc7da38⟩⟩,
    ⟨5,⟨⟨116,161,35,1260⟩,0xb5c380000,0x128bb48⟩,⟨⟨642,892,188,24982⟩,0x71d1af40000,0x3fe068fa5⟩⟩,
    ⟨7,⟨⟨126,175,39,1507⟩,0xec9f00000,0x1a458a5⟩,⟨⟨685,952,201,29660⟩,0x8a677880000,0x52f0bdb9b⟩⟩,
    ⟨10,⟨⟨142,197,43,1969⟩,0x14bde80000,0x294fec6⟩,⟨⟨865,1202,254,33015⟩,0x1166fe340000,0xd28832ce8⟩⟩,
    ⟨16,⟨⟨171,237,50,3693⟩,0x2316e80000,0x53b7f45⟩,⟨⟨1014,1412,298,46747⟩,0x1c0729180000,0x1901657cf3⟩⟩,
    ⟨10,⟨⟨178,247,55,1414⟩,0x2932d00000,0x66c8fdf⟩,⟨⟨792,1101,233,35460⟩,0xd623cb40000,0x947787094⟩⟩,
    ⟨20,⟨⟨250,347,78,2205⟩,0x721cb80000,0x18f6d6a4⟩,⟨⟨1302,1815,383,49376⟩,0x3b50b1000000,0x442ac5ba92⟩⟩,
    ⟨32,⟨⟨261,362,81,6745⟩,0x813b280000,0x1d6fb003⟩,⟨⟨1459,2035,429,91138⟩,0x536744d80000,0x6b96ecc888⟩⟩,
    ⟨31,⟨⟨345,478,108,2963⟩,0x12b1e340000,0x59a98629⟩,⟨⟨1604,2235,472,73350⟩,0x6edb04b80000,0x9cb2a062f8⟩⟩,
    ⟨44,⟨⟨376,522,118,5271⟩,0x183833c0000,0x7f6275d9⟩,⟨⟨2253,3142,664,91136⟩,0x1334cd7ac0000,0x263b0eab16b⟩⟩,
    ⟨73,⟨⟨599,831,188,7362⟩,0x617b2300000,0x32de21d13⟩,⟨⟨3486,4863,1027,139347⟩,0x4711f2a780000,0xdb0e8041cee⟩⟩,
    ⟨76,⟨⟨498,692,155,26786⟩,0x37c11c80000,0x185234383⟩,⟨⟨2760,3850,812,234277⟩,0x233f7cff80000,0x5601e71ab3f⟩⟩,
    ⟨103,⟨⟨809,1126,252,10214⟩,0xee4ed940000,0xa99a27482⟩,⟨⟨4774,6667,1405,189434⟩,0xb6532fbfc0000,0x304357eb723c⟩⟩]
  | .h2395 => [⟨0,⟨⟨73,101,22,686⟩,0x2e5640000,0x2f6f2a⟩,⟨⟨352,489,103,9578⟩,0x12dda700000,0x5cfd94a5⟩⟩,
    ⟨1,⟨⟨78,108,24,786⟩,0x392740000,0x3e9e8f⟩,⟨⟨345,480,101,11294⟩,0x11c61f80000,0x564a51c0⟩⟩,
    ⟨2,⟨⟨86,119,26,855⟩,0x4b3780000,0x5a8245⟩,⟨⟨385,535,112,12199⟩,0x188bf840000,0x84679137⟩⟩,
    ⟨3,⟨⟨94,130,29,913⟩,0x633bc0000,0x822d2c⟩,⟨⟨411,572,120,13413⟩,0x1dec1a80000,0xad1e0c80⟩⟩,
    ⟨4,⟨⟨102,141,31,983⟩,0x7cec00000,0xb15384⟩,⟨⟨438,609,128,14645⟩,0x2436d340000,0xde912dc3⟩⟩,
    ⟨5,⟨⟨108,150,33,1068⟩,0x948040000,0xe271e9⟩,⟨⟨522,726,153,14724⟩,0x3d548e40000,0x1c16ef1c7⟩⟩,
    ⟨6,⟨⟨108,149,33,1296⟩,0x948040000,0xdda994⟩,⟨⟨570,792,167,15613⟩,0x4fc3e700000,0x27c2e15db⟩⟩,
    ⟨10,⟨⟨142,197,43,1481⟩,0x14bde80000,0x294fec6⟩,⟨⟨696,968,204,19837⟩,0x910a3980000,0x5884788a7⟩⟩,
    ⟨16,⟨⟨163,226,50,2605⟩,0x1f8a780000,0x47e88b5⟩,⟨⟨851,1183,249,26947⟩,0x108708880000,0xc4f2a7606⟩⟩,
    ⟨18,⟨⟨221,306,68,1813⟩,0x4e346c0000,0xf032b8c⟩,⟨⟨952,1324,279,28359⟩,0x17270e900000,0x1350bb1fb5⟩⟩,
    ⟨24,⟨⟨212,294,65,3510⟩,0x44e9c40000,0xcc1a54f⟩,⟨⟨1115,1550,329,35496⟩,0x255cff880000,0x2473d5ffe4⟩⟩,
    ⟨32,⟨⟨261,362,82,4355⟩,0x826c0c0000,0x1db6eefa⟩,⟨⟨1463,2034,430,42333⟩,0x54106e900000,0x6b9d823520⟩⟩,
    ⟨36,⟨⟨246,341,75,22227⟩,0x6ae4280000,0x16e7d3b2⟩,⟨⟨1220,1696,357,66559⟩,0x309db61c0000,0x33e3754396⟩⟩,
    ⟨42,⟨⟨279,386,85,24816⟩,0x9b80980000,0x25892b87⟩,⟨⟨1240,1725,359,118401⟩,0x32a0cb700000,0x370899d961⟩⟩,
    ⟨54,⟨⟨534,740,167,3960⟩,0x44f1df00000,0x1ff6e1863⟩,⟨⟨2252,3131,661,64497⟩,0x131ef423c0000,0x25ab1ba8825⟩⟩,
    ⟨81,⟨⟨637,883,197,6921⟩,0x73e2ad80000,0x401d0f0c6⟩,⟨⟨3474,4830,1019,89437⟩,0x461aa92080000,0xd5013df2ef9⟩⟩,
    ⟨100,⟨⟨774,1072,239,8313⟩,0xcf60ca00000,0x8af950b98⟩,⟨⟨4170,5798,1223,108383⟩,0x7934721300000,0x1ba1a89b2ba1⟩⟩,
    ⟨135,⟨⟨1042,1443,329,10485⟩,0x201c60040000,0x1cf53a5560⟩,⟨⟨5487,7630,1607,143115⟩,0x113c22e7a00000,0x52bdbe618ec3⟩⟩]
  | .h7773 => [⟨0,⟨⟨11,15,3,134⟩,0x3500000,0x892⟩,⟨⟨20,28,4,277⟩,0xdc00000,0x4287⟩⟩,
    ⟨2,⟨⟨21,29,6,158⟩,0x13cc0000,0x609d⟩,⟨⟨38,53,9,400⟩,0x5d840000,0x33bc5⟩⟩,
    ⟨5,⟨⟨34,47,10,240⟩,0x4f100000,0x26533⟩,⟨⟨64,89,15,625⟩,0x1a3600000,0x17e10a⟩⟩,
    ⟨10,⟨⟨54,75,16,397⟩,0x12f140000,0xe9a95⟩,⟨⟨101,141,24,1052⟩,0x64f3c0000,0x91e8ba⟩⟩]
def fees : Band → P1_7.PrefixFees
  | .h2367 => ⟨0x17995391305d9d6,0x266971f131,0x38b9c7c36389b,0x1cf1,0xfb231c85bab,0x219848008770⟩
  | .h2395 => ⟨0x972cf6daf77844,0x111c043902,0x26c37cc20d2f5,0x36aeb2322a567a,0x14c52d2e35e9,0x13e3e8005030⟩
  | .h7773 => ⟨0x288871cb28934,0x1104ece,0xf529d0114e8,0x89c424f27e8,0x16e313bf1,0xcbe5000336⟩
def retainedCap : Band → ℕ
  | .h2367 => 0x233b95fa21d83e5
  | .h2395 => 0x271956e092a65d7
  | .h7773 => 0x13aee2ace4cdc

def subbank (b : Band) (g : Grade) : Bank :=
  let t := terminal b
  { t with shape := { t.shape with U := g.slots } }

abbrev GradeIndex (b : Band) := Fin (grades b).length

def Listed (b : Band) (t : Bank) : Prop :=
  t = terminal b ∨ (∃ s ∈ stages b, t = s.free ∨ t = s.moving) ∨
    ∃ i : GradeIndex b, t = subbank b ((grades b).get i)

abbrev Test (b : Band) := Option (GradeIndex b)

def tested (b : Band) : Test b → Bank
  | none => terminal b
  | some i => subbank b ((grades b).get i)

def threshold (b : Band) : Test b → ℕ
  | none => (grades b).length + 1
  | some i => i.val + 1


def jointGain (h : ℕ) (s : Shape) (E v : ℕ) : ℕ :=
  shapeSum s fun q j =>
    let g := (q-j)/E
    let x := s.m*agreement+j - q*(131071-h)
    let c := fun a => slots s.U (a*v)
    (∑ a ∈ Finset.range g, (c a - c (a+1)) * (x - 2*h*(j+a))) +
      c g * (x - 2*h*(j+g))

def cutoffCount (h r : ℕ) (s : Shape) : ℕ :=
  s.m * agreement - 2 * h * r

def rawWidth (h r : ℕ) (s : Shape) (q j : ℕ) : ℕ :=
  cutoffCount h r s + j - q * (131071 - h)


def gain (h r : ℕ) (s : Shape) (mode : ℕ) : ℕ :=
  triangle s.U * shapeSum s (fun q j => rawWidth h r s q j - mode * (2 * h * j))



end HighCore82258

end Merged_HighCore82258Data

-- merged module FrontCore82258Model
section Merged_FrontCore82258Model

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

set_option backward.isDefEq.respectTransparency false

namespace FrontCore82258

noncomputable section

open Polynomial
open P1 (K I node twist p)
open K1_14 (L FX Seeds Equation Shape Jet Banks SeedBound liftPoly graphEval atX atMark
  jetAt triangle slots shapeSum seedEmbedding)
open K1_14_1 (PoleData MarkResidues nodeL)
open P1_7 (Reduced singularDegree singularFee)
open scoped BigOperators Polynomial

abbrev AnchorModel (u : P1.Words) (D : Finset I) := P1.ModelAt HighCore82258.heightCap u D
abbrev AnchoredFamily {u D} (M : AnchorModel u D) (Γ : Finset K) :=
  P1.FamilyAt HighCore82258.agreement M Γ

def AdjacentChart {u del} (M : AnchorModel u del) {Γ} (F : AnchoredFamily M Γ)
    (H : (Polynomial L)) : Prop :=
  let σ := frobenius L p
  let H' := H.map σ
  H.Monic ∧ H.natDegree = M.overhead.toNat ∧ H ∣ liftPoly M.E ∧
  H'.Monic ∧ H'.natDegree = M.overhead.toNat ∧ H' ∣ liftPoly (M.E.map twist) ∧
  IsCoprime H H' ∧
  (∀ i, H.eval (algebraMap K L (node i)) ≠ 0 ∧ H'.eval (algebraMap K L (node i)) ≠ 0) ∧
  IsCoprime (liftPoly (M.Q * M.factor * M.A₀)) H ∧
  IsCoprime ((liftPoly (M.Q * M.factor * M.A₀)).map σ) H' ∧
  ∀ γ ∈ Γ,
    let z := algebraMap K L (M.label γ)
    let D := liftPoly (M.factor * M.amplitude γ)
    let S := liftPoly (F.scalar γ)
    IsCoprime D H ∧ IsCoprime (D.map σ) H' ∧
    H ∣ D * S + C z * liftPoly M.Q ∧
    H' ∣ D.map σ * S + C (z ^ p) * (liftPoly M.Q).map σ

end
end FrontCore82258

end Merged_FrontCore82258Model

end Merged_FrontCore82258Model

-- merged module HighCore82258Source
section Merged_HighCore82258Source

set_option Elab.async false

-- merged module GoldBranch7N1
section Merged_GoldBranch7N1
set_option Elab.async false
set_option autoImplicit true
section
namespace P3_7_1
open P1_7 (Bank)
open P1_7_1 (nodeRows groupedPoleMoment)
open P1_7_1_2 (six_nodeRows sixPerNode)
open P1_7_1_3 (momentEstimate grouped_bound)
open P1_7_1_3_2 (ExactMoment)
structure BankOK (t : Bank) : Prop where
  nodes : nodeRows t.shape = t.nodeRows
  moment : groupedPoleMoment t.shape.B t.shape.J ≤ t.poleMoment ∧ t.shape.B < K1.p
theorem checked (t : Bank) {m B J N M : ℕ}
    (hm : t.shape.m = m) (hB : t.shape.B = B) (hJ : t.shape.J = J)
    (hN : t.nodeRows = N) (hM : t.poleMoment = M)
    (hmJ : 2*J ≤ m) (hJB : m+J ≤ B+1)
    (hnode : 262144 * sixPerNode (m-2*J) J = 6*N)
    (hchar : B < K1.p) (hbound : momentEstimate B J = M) : BankOK t := by
  have h := six_nodeRows t.shape (by rw [hm, hJ]; exact hmJ) (by rw [hm, hJ, hB]; exact hJB)
  rw [hm, hJ, hnode, ← hN] at h
  refine ⟨by omega, ?_⟩
  rw [hB, hJ, hM]
  exact ⟨(grouped_bound _ _).trans hbound.le, hchar⟩
end P3_7_1
end
section
namespace P3_7_1
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
end P3_7_1
end
section
namespace P3_7_1
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
end P3_7_1
end
section
namespace P3_7_1
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
end P3_7_1
end
section
namespace P3_7_1
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
end P3_7_1
end
section
namespace P3_7_1
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
end P3_7_1
end
section
namespace P3_7_1
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
end P3_7_1
end
section
namespace P3_7_1
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
end P3_7_1
end
section
namespace P3_7_1
open P3 (HighBand)
open P3_7 (Bank Stage terminal stages  )
open scoped P1_7_1_3_2
local notation "b!" depth "," grade "," deriv "," nodes "," moment ";" h =>
  checked _ (m := depth) (B := grade) (J := deriv) (N := nodes) (M := moment)
    rfl rfl rfl rfl rfl (by decide) (by decide) rfl (by decide) h
end P3_7_1
end

end Merged_GoldBranch7N1

-- merged module HighCore82258Source
section Merged_HighCore82258Source

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16

namespace HighCore82258
noncomputable section

open Polynomial
open P1 (K I p node twist)
open FrontCore82258 (AnchorModel AnchoredFamily AdjacentChart)
open K1_14 (L FX Seeds Equation Shape Jet Banks SeedBound liftPoly graphEval atX atMark
  jetAt triangle slots shapeSum)
open K1_14_1
open P1_7_1 (groupedPoleMoment nodeRows telescope)
open scoped BigOperators Polynomial
open P1_7_1 (pole_bound)



def fullCutoff (s : Shape) := s.m * agreement - 1
def buffered (h r : ℕ) (s : Shape) := fullCutoff s - 2*h*r
def RankFloor (h : ℕ) (t : Bank) (rows : Banks) : Prop :=
  ∀ W < t.shape.m * agreement,
    (∀ q ≤ t.shape.B, ∀ j ≤ min q t.shape.J, q * (131071-h) ≤ W+1+j) →
    triangle t.shape.U * shapeSum t.shape (fun q j => W+1+j - q*(131071-h)) ≤
      debit h t + ∑ w ∈ Finset.range (W+1), Module.finrank FX (rows t.shape w)
structure Source (b : Band) {u del} (M : AnchorModel u del) {Γ}
    (F : AnchoredFamily M Γ) (rows : Banks) : Prop where
  nested : ∀ t, Listed b t → ∀ t', Listed b t' →
    t.shape.m = t'.shape.m → t.shape.B = t'.shape.B → t.shape.J = t'.shape.J →
    t.shape.U ≤ t'.shape.U → ∀ W W', W ≤ W' → rows t.shape W ≤ rows t'.shape W'
  necessary : ∀ t, Listed b t → ∀ W < t.shape.m * agreement, ∀ P ∈ rows t.shape W,
    ∀ γ ∈ Γ, jetAt P (M.label γ) (F.scalar γ) = 0
  shape : ∀ t, Listed b t → ∀ W, ∀ P ∈ rows t.shape W, K1_14_3.RowCaps P t.shape
  leading : ∀ t, Listed b t → K1_14_3.LeadingFilter M.overhead.toNat rows t.shape
  shift : ∀ t, Listed b t → K1_14_3.SeedShift M.overhead.toNat rows t.shape
  floor_bound : ∀ t, Listed b t → RankFloor M.overhead.toNat t rows
structure BufferedPair (h : ℕ) (rows : Banks) (s : Stage) where
  free : Jet
  moving : Jet
  free_ne : free ≠ 0
  moving_ne : moving ≠ 0
  free_mem : free ∈ rows s.free.shape (buffered h s.reserve s.free.shape)
  moving_mem : moving ∈ rows s.moving.shape (buffered h s.reserve s.moving.shape)
  no_moving : K1_14_3.NoMovingCommon free moving
abbrev Pairs (b : Band) (h : ℕ) (rows : Banks) :=
  ∀ s ∈ stages b, BufferedPair h rows s


def crtWord {u del} (M : AnchorModel u del) : I → L :=
  fun i => algebraMap K L (M.word i)

structure ChartSource (b : Band) {u del} (M : AnchorModel u del) {Γ}
    (F : AnchoredFamily M Γ) where
  poles : PoleData M.overhead.toNat
  crt : CRTLift poles
  node_avoids : ∀ i k, (poles.block i).eval (nodeL k) ≠ 0
  residues : ∀ γ ∈ Γ, MarkResidues poles (M.label γ) (F.scalar γ)
  source : Source b M F (evaluated crt (crtWord M))





end
end HighCore82258

end Merged_HighCore82258Source

end Merged_HighCore82258Source
