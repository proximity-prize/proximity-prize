import ProximityPrize.SubmissionLower.CP_FrontJoinCore
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.Benchmark.TargetLower
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.FrontBranch3
set_option Elab.async false

-- merge9 module CP_FrontJoinFive
section Merged_CP_FrontJoinFive

-- Source: ProximityPrize.SubmissionLower.ProfileFrontRankFive
section Z6969Source2224
set_option autoImplicit true
set_option Elab.async false

-- merged module R6960Front6969Direction
section Merged_R6960Front6969Direction
set_option Elab.async false
set_option autoImplicit true
section
namespace Checkpoint.FrontJoinDirection
noncomputable section
open Polynomial Checkpoint.FrontJoinCore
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
end Checkpoint.FrontJoinDirection
end
section
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
namespace Checkpoint.FrontJoinDirection
noncomputable section
open Polynomial Checkpoint.FrontJoinCore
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
end Checkpoint.FrontJoinDirection
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Checkpoint.FrontJoinDirection
noncomputable section
open Polynomial Checkpoint.FrontJoinCore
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
end Checkpoint.FrontJoinDirection
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Checkpoint.FrontJoinDirection
noncomputable section
open Polynomial Checkpoint.FrontJoinCore FrobeniusLocator ProximityPrize.Benchmark
open K1_12 (eval_unit_of_dvd invariant_multiple)
open K1_12 (coprime_factor_of_label)
variable {u : Words} {deleted : Finset I} {F : Direction u deleted} {η γ : K}
  {anchor : BadMark u η}
private def translated (O : Offset F anchor) (m : BadMark u γ) :=
  m.decoder - anchor.decoder - C (γ-η) * O.pencil
def numerator (O : Offset F anchor) (m : BadMark u γ) :=
  O.E * translated O m - C (γ-η) * O.Q
theorem E_nodes (O : Offset F anchor) (i : I) : O.E.eval (node i) ≠ 0 :=
  eval_unit_of_dvd (O.left.trans F.U_dvd) (F.den_nodes i)
private theorem translated_degree (O : Offset F anchor) (m : BadMark u γ) :
    (translated O m).degree < k := by
  unfold translated
  rw [C_mul']
  exact Principal.degree_sub_lt (Principal.degree_sub_lt m.degree anchor.degree)
    (Principal.degree_smul_lt _ O.pencil_degree)
theorem numerator_degree (O : Offset F anchor) (m : BadMark u γ) :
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
theorem hits (O : Offset F anchor) (W : (Polynomial K)) (hW : F.den = O.E * W)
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
theorem fixed_numerator (O : Offset F anchor) (W : (Polynomial K)) (hW : F.den = O.E * W)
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
      change 164847 ≤ 179720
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
end Checkpoint.FrontJoinDirection
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Checkpoint.FrontJoinDirection
noncomputable section
open Polynomial Checkpoint.FrontJoinCore FrobeniusLocator ProximityPrize.Benchmark
open K1_12 (eq_on_puncture natDegree_lt_of_degree_lt_pos eval_unit_of_dvd)
theorem offset_of_anchor {u deleted} (F : Direction u deleted) (H : CrossLift F)
    {η : K} (m : BadMark u η) (avoid : Disjoint m.support deleted) (reg : Regular F η) :
    Nonempty (Offset F m) := by
  classical
  let a := F.amp η
  let w (i : I) := u 0 i + η * u 1 i
  let r (j : Fin 2) := F.out 0 j + C (twist η) * F.out 1 j
  let out := r 0 + C η * r 1
  let d := k + F.U.natDegree + F.s
  have hheight := F.height
  change F.U.natDegree + F.s + deleted.card ≤ heightCap at hheight
  have hk : 0 < k := by
    change 0 < 131072
    decide
  have hagMargin : k + heightCap ≤ agreement := by
    change 164847 ≤ 179720
    decide
  have hdetMargin : k + 2 * heightCap ≤ blockLength := by
    change 198622 ≤ 262144
    decide
  have hpos : 0 < d := by dsimp only [d]; omega
  have hA1 : (F.A 1).natDegree ≤ F.s := le_max_right _ _
  have ha : a.natDegree = F.s := reg.degree_eq
  have ha' : (a.map twist).natDegree ≤ F.s := natDegree_map_le.trans ha.le
  have hr (j : Fin 2) : (r j).natDegree < d := by
    apply (natDegree_add_le _ _).trans_lt
    exact max_lt (natDegree_lt_of_degree_lt_pos hpos (F.out_degree 0 j))
      ((natDegree_C_mul_le _ _).trans_lt (natDegree_lt_of_degree_lt_pos hpos (F.out_degree 1 j)))
  have hout : out.natDegree < d := (natDegree_add_le _ _).trans_lt
    (max_lt (hr 0) ((natDegree_C_mul_le _ _).trans_lt (hr 1)))
  have hrn (j : Fin 2) (i : I) (hi : i ∉ deleted) : (r j).eval (node i) =
      F.U.eval (node i) * (a.map twist).eval (node i) * u j i -
      F.V.eval (node i) * (F.A j).eval (node i) * twist (w i) := by
    simp only [r, w, a, Direction.amp, eval_twist, eval_add, eval_mul, eval_C,
      F.nodes i hi, map_add, map_mul]
    ring
  have hspec (i : I) (hi : i ∉ deleted) : out.eval (node i) =
      F.U.eval (node i) * (a.map twist).eval (node i) * w i -
      F.V.eval (node i) * a.eval (node i) * twist (w i) := by
    simp only [out, eval_add, eval_mul, eval_C, hrn _ i hi, a, Direction.amp, w, eval_add,
      eval_mul, eval_C]
    ring
  have hp := natDegree_lt_of_degree_lt_pos hk m.degree
  have ident : F.U * a.map twist * m.decoder - F.V * a * m.decoder.map twist = out := by
    let left := F.U * a.map twist * m.decoder - F.V * a * m.decoder.map twist
    have hdeg : left.natDegree < d := by
      apply (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · apply natDegree_mul_le.trans_lt
        have h : (F.U * a.map twist).natDegree ≤ F.U.natDegree + (a.map twist).natDegree :=
          natDegree_mul_le
        dsimp only [d]; omega
      · apply natDegree_mul_le.trans_lt
        have h : (F.V * a).natDegree ≤ F.V.natDegree+a.natDegree := natDegree_mul_le
        have h' : (m.decoder.map twist).natDegree ≤ m.decoder.natDegree := natDegree_map_le
        have := F.degrees_eq
        dsimp only [d]; omega
    apply sub_eq_zero.mp
    by_contra hne
    have hc := Strata.root_nodes_card_le node IRSProfile.domain.injective (left-out) hne m.support
      (by intro i hi
          rw [eval_sub, hspec i (Finset.disjoint_left.mp avoid hi)]
          simp only [left, eval_sub, eval_mul, eval_twist, m.hits i hi, w, sub_self])
    have hd := natDegree_sub_le left out
    have hag : agreement ≤ m.support.card := m.agreement
    dsimp only [d] at hdeg hout
    omega
  have hG := natDegree_le_of_dvd H.left F.U_ne
  have hLd := natDegree_lt_of_degree_lt_pos (by omega : 0 < k + F.s + H.G.natDegree) H.degree_lt
  have determinant : H.G * (a * r 1 - F.A 1 * out) = F.U * a.map twist * H.L := by
    apply eq_on_puncture (deleted := deleted) (d := d + F.s + H.G.natDegree)
    · change d + F.s + H.G.natDegree + deleted.card ≤ blockLength
      dsimp only [d]
      omega
    · apply natDegree_mul_le.trans_lt
      have h1 := @natDegree_mul_le _ _ a (r 1)
      have h2 := @natDegree_mul_le _ _ (F.A 1) out
      have h3 := natDegree_sub_le (a * r 1) (F.A 1 * out)
      have := hr 1
      omega
    · apply natDegree_mul_le.trans_lt
      have h := @natDegree_mul_le _ _ F.U (a.map twist)
      dsimp only [d]; omega
    · intro i hi
      simp only [eval_mul, eval_sub, hrn 1 i hi, hspec i hi, H.nodes i hi, a, Direction.amp,
        eval_add, eval_mul, eval_C, w]
      ring
  have div : a ∣ H.L + H.G * F.A 1 * m.decoder := by
    have cop : IsCoprime a (F.U * a.map twist) :=
      reg.content_unit.mul_right reg.adjacent
    apply cop.dvd_of_dvd_mul_left
    refine ⟨H.G * (r 1 + F.A 1 * F.V * m.decoder.map twist), ?_⟩
    linear_combination H.G * F.A 1 * ident - determinant
  obtain ⟨J, hJ⟩ := div
  have hjd : J.natDegree < k + H.G.natDegree := by
    by_cases hj : J = 0
    · simp [hj]
    have h := natDegree_add_le H.L (H.G * F.A 1 * m.decoder)
    rw [hJ, natDegree_mul reg.amp_ne hj, ha] at h
    have h1 := @natDegree_mul_le _ _ H.G (F.A 1)
    have h2 := @natDegree_mul_le _ _ (H.G * F.A 1) m.decoder
    omega
  let f : RatFunc K := algebraMap (Polynomial K) (RatFunc K) J / algebraMap (Polynomial K) (RatFunc K) H.G
  have hfrac : f.num * H.G = J * f.denom := (RatFunc.num_mul_eq_mul_denom_iff H.monic.ne_zero).mpr rfl
  have hE : f.denom ∣ H.G := RatFunc.denom_div_dvd _ _
  let Q := f.num %ₘ f.denom
  let pencil := f.num /ₘ f.denom
  have division : Q + f.denom * pencil = f.num := modByMonic_add_div _ _
  have hn : f.num.natDegree < k + f.denom.natDegree := by
    by_cases hn : f.num = 0
    · simp [hn]
    have hj : J ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hfrac
      exact mul_ne_zero hn H.monic.ne_zero hfrac
    have h := congrArg natDegree hfrac
    rw [natDegree_mul hn H.monic.ne_zero, natDegree_mul hj f.denom_ne_zero] at h
    omega
  have hpencil : pencil.degree < k := by
    have hd : pencil.natDegree < k := by
      rw [show pencil.natDegree = f.num.natDegree - f.denom.natDegree from
        natDegree_divByMonic _ f.monic_denom]
      omega
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hd)
  let raw (i : I) := F.den.eval (node i) * (w i - m.decoder.eval (node i)) / a.eval (node i)
  have hUn (i : I) := eval_unit_of_dvd F.U_dvd (F.den_nodes i)
  have hfixed (i : I) (hi : i ∉ deleted) : twist (raw i) = raw i := by
    have h1 := congrArg (eval (node i)) ident
    simp only [eval_sub, eval_mul, eval_twist, hspec i hi] at h1
    have h2 := congrArg (eval (node i)) F.phase
    simp only [eval_mul, eval_twist] at h2
    have ha0 : a.eval (node i) ≠ 0 := reg.node_unit i hi
    have haσ : twist (a.eval (node i)) ≠ 0 := (map_ne_zero twist).mpr ha0
    simp only [raw, map_div₀, map_mul, map_sub]
    apply (div_eq_div_iff haσ ha0).mpr
    apply mul_left_cancel₀ (hUn i)
    linear_combination F.den.eval (node i) * h1 +
      a.eval (node i) * (twist (w i) - twist (m.decoder.eval (node i))) * h2
  refine ⟨{
    pencil := pencil
    pencil_degree := hpencil
    E := f.denom
    Q := Q
    E_monic := f.monic_denom
    left := hE.trans H.left
    right := (map_dvd (Polynomial.mapRingHom twist) hE).trans H.right
    proper := degree_modByMonic_lt _ f.monic_denom
    reduced := ?_
    raw := raw
    raw_fixed := hfixed
    first := ?_
    second := ?_ }⟩
  · obtain ⟨x, y, h⟩ := f.isCoprime_num_denom
    rw [← division] at h
    exact ⟨x, x * pencil + y, by linear_combination h⟩
  · intro i hi
    change w i - m.decoder.eval (node i) = a.eval (node i) * raw i / F.den.eval (node i)
    have ha0 : a.eval (node i) ≠ 0 := reg.node_unit i hi
    simp only [raw]
    field_simp [ha0, F.den_nodes i]
  · intro i hi
    have h1 := congrArg (eval (node i)) hJ
    simp only [eval_add, eval_mul, H.nodes i hi] at h1
    have h2 := congrArg (eval (node i)) hfrac
    simp only [eval_mul, ← division, eval_add, eval_mul] at h2
    have hEn := eval_unit_of_dvd ((hE.trans H.left).trans F.U_dvd) (F.den_nodes i)
    have hGn := eval_unit_of_dvd (H.left.trans F.U_dvd) (F.den_nodes i)
    have ha0 : a.eval (node i) ≠ 0 := reg.node_unit i hi
    change u 1 i - pencil.eval (node i) = Q.eval (node i) / f.denom.eval (node i) +
      (F.A 1).eval (node i) * raw i / F.den.eval (node i)
    simp only [raw]
    field_simp [F.den_nodes i, hEn, ha0]
    apply mul_left_cancel₀ hGn
    have h3 : a.eval (node i) = (F.A 0).eval (node i) + η * (F.A 1).eval (node i) := by
      simp only [a, Direction.amp, eval_add, eval_mul, eval_C]
    dsimp [w]
    linear_combination f.denom.eval (node i) * h1 - a.eval (node i) * h2 +
      f.denom.eval (node i) * H.G.eval (node i) * u 1 i * h3
end
end Checkpoint.FrontJoinDirection
end

end Merged_R6960Front6969Direction

-- merged module Front6969Rank5
section Merged_Front6969Rank5
set_option Elab.async false
set_option autoImplicit true
section
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Checkpoint.FrontJoinAnchor
noncomputable section
open Polynomial Checkpoint.FrontJoinCore FrobeniusLocator
open Checkpoint.FrontJoinDirection (Direction)
open P0_6 (column column_ne column_bound column_dvd firstColumn_normal threeU_fun tight_pair slice_bound relationOn_fun outputs nodes_of_columns)
private def leftCoeff {u T R D} (B : RankThree u T R D) (l : Fin 2) : (Polynomial K) :=
  B.a * (B.β l).map twist
private def rightCoeff {u T R D} (B : RankThree u T R D) (j : Fin 2) : (Polynomial K) :=
  -(B.b * B.α j)
private theorem left_eq {u T R D} (B : RankThree u T R D) :
    threeU B.a B.β = column p (leftCoeff B) := by
  rw [threeU_fun]
  exact (firstColumn_normal p B.a B.β).trans (congrArg (column p)
    (show (fun j => B.a * (B.β j).map twist) = leftCoeff B by rfl))
private theorem right_eq {u T R D} (B : RankThree u T R D) :
    threeV B.b B.α = column 1 (rightCoeff B) := by
  simp only [threeV, rightCoeff, column, liftX, seed, Polynomial.map_mul, Polynomial.map_neg, pow_one]
  ring
private theorem plane_of_rankThree {u : Words} {T : TwoActive u} {R : Relation T}
    {D : Reduction u T R} (B : RankThree u T R D) :
    Nonempty (K1_10.Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B)) := by
  let U := leftCoeff B
  let V := rightCoeff B
  have amp_ne (v : Fin 2 → (Polynomial K)) (hv : IsCoprime (v 0) (v 1)) : ∃ j, v j ≠ 0 := by
    by_contra! hz
    obtain ⟨a,b,hab⟩ := hv
    simp [hz] at hab
  obtain ⟨l,hl⟩ := amp_ne B.β B.β_primitive
  obtain ⟨j,hj⟩ := amp_ne B.α B.α_primitive
  have hU : ∃ l, U l ≠ 0 :=
    ⟨l, mul_ne_zero B.a_ne ((Polynomial.map_ne_zero_iff twist.injective).mpr hl)⟩
  have hV : ∃ j, V j ≠ 0 := ⟨j, neg_ne_zero.mpr (mul_ne_zero B.b_ne hj)⟩
  have hu : amplitudeDegree (U 0) (U 1) ≤ D.height := by
    unfold amplitudeDegree
    apply max_le
    all_goals
      apply natDegree_mul_le.trans
      apply le_trans _ B.first_degree
      apply Nat.add_le_add_left
      rw [natDegree_map_eq_of_injective twist.injective]
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hv : amplitudeDegree (V 0) (V 1) ≤ D.height := by
    unfold amplitudeDegree
    apply max_le
    all_goals
      simp only [V, rightCoeff, natDegree_neg]
      apply natDegree_mul_le.trans
      apply le_trans _ B.second_degree
      apply Nat.add_le_add_left
    · exact le_max_left _ _
    · exact le_max_right _ _
  let φ := algebraMap (Polynomial K) Frac
  have hinj : Function.Injective φ := IsFractionRing.injective (Polynomial K) Frac
  have hd (P : Bivar) : (extendSeed P).natDegree = P.natDegree := natDegree_map_eq_of_injective hinj _
  have hn {P : Bivar} (hp : P ≠ 0) : extendSeed P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hdir := B.same_direction
  rw [sameDirection, left_eq, right_eq] at hdir
  have he := congrArg (Polynomial.map φ) hdir
  simp only [Polynomial.map_mul] at he
  have hdom := max_le_max (column_bound p U) (column_bound 1 V)
  obtain ⟨htight,hcp⟩ := tight_pair (extendSeed D.U) (extendSeed D.V)
    (extendSeed (column p U)) (extendSeed (column 1 V))
    (hn D.U_ne) (hn D.V_ne) (hn (column_ne (by decide : p ≠ 0) hU)) D.coprime he
    (by simp only [hd, D.max_degree]; exact hdom.trans (max_le hu hv))
  simp only [hd, D.max_degree] at htight
  refine ⟨⟨outputs p B.output, hU, hV, ?_, ?_, ?_, ?_⟩⟩
  · exact le_antisymm (max_le hu hv) (htight ▸ hdom)
  · intro f hfU hfV
    have hunit := hcp.isUnit_of_dvd'
      ((mapRingHom φ).map_dvd (column_dvd p U f hfU))
      ((mapRingHom φ).map_dvd (column_dvd 1 V f hfV))
    apply isUnit_iff_degree_eq_zero.mpr
    change IsUnit ((f.map Polynomial.C).map φ) at hunit
    simpa only [degree_map_eq_of_injective hinj,
      degree_map_eq_of_injective Polynomial.C_injective] using isUnit_iff_degree_eq_zero.mp hunit
  · intro j l
    apply degree_le_natDegree.trans_lt
    have ht : B.output.natDegree < k + D.height := by
      by_cases hz : B.output = 0
      · simp [hz]
      · exact (natDegree_lt_iff_degree_lt hz).mpr B.output_degree
    exact_mod_cast (slice_bound B.output _).trans_lt ht
  · apply nodes_of_columns p (by decide) u (fixedNodes R) U V B.output
    have h := B.nodes
    rwa [relationOn_fun, left_eq, right_eq] at h
private theorem coprime_contents {u T R D} (B : RankThree u T R D)
    (P : K1_10.Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B)) :
    IsCoprime B.a B.b := by
  apply (gcd_isUnit_iff _ _).mp
  apply P.primitive
  · intro i
    exact (gcd_dvd_left B.a B.b).trans (dvd_mul_right _ _)
  · intro j
    rw [rightCoeff, dvd_neg]
    exact (gcd_dvd_right B.a B.b).trans (dvd_mul_right _ _)
private theorem plane_height {u T R D} (B : RankThree u T R D)
    (P : K1_10.Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B))
    (par : Parallel B) (hdeg : B.b.natDegree = B.a.natDegree) :
    D.height = B.a.natDegree + amplitudeDegree (B.α 0) (B.α 1) := by
  let s := amplitudeDegree (B.α 0) (B.α 1)
  have hA (i : Fin 2) : (B.α i).natDegree ≤ s := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hL (i : Fin 2) : (leftCoeff B i).natDegree ≤ B.a.natDegree + s := by
    change B.α = B.β at par
    unfold leftCoeff
    rw [← par]
    exact natDegree_mul_le_of_le le_rfl (natDegree_map_le.trans (hA i))
  have hR (j : Fin 2) : (rightCoeff B j).natDegree ≤ B.a.natDegree + s := by
    rw [rightCoeff, natDegree_neg, ← hdeg]
    exact natDegree_mul_le_of_le le_rfl (hA j)
  have hmax := max_le (max_le (hL 0) (hL 1)) (max_le (hR 0) (hR 1))
  exact le_antisymm (P.height_eq ▸ hmax) (hdeg ▸ B.second_degree)
private theorem plane_nodes {u T R D} (B : RankThree u T R D)
    (P : K1_10.Plane u (fixedNodes R) D.height (leftCoeff B) (rightCoeff B))
    (par : Parallel B) (x : I) (hx : x ∉ fixedNodes R) (i j : Fin 2) :
    (P.output j i).eval (node x) =
      B.a.eval (node x) * ((B.α i).map twist).eval (node x) * u j x -
      B.b.eval (node x) * (B.α j).eval (node x) * twist (u i x) := by
  change B.α = B.β at par
  simpa only [leftCoeff, rightCoeff, eval_mul, eval_neg, neg_mul,
    ← sub_eq_add_neg, ← par, twist, frobenius_def] using (P.nodes x hx j i).symm
theorem direction_of_rankThree {u T R D} (hu : FrontRemainder u)
    (B : RankThree u T R D) (par : Parallel B) (hnorm : UnitNorm B) :
    ∃ F : Direction u (fixedNodes R),
      F.U.natDegree + F.s + (fixedNodes R).card ≤ heightCap := by
  obtain ⟨P⟩ := plane_of_rankThree B
  change K1.sixNorm B.a = K1.sixNorm B.b at hnorm
  obtain ⟨den, hden, hphase, hnodes⟩ := K1_12_1.denominator B.b_ne hnorm
  have hden' : den.map twist ≠ 0 := (Polynomial.map_ne_zero_iff twist.injective).mpr hden
  have hdeg := congrArg (fun Q : (Polynomial K) => Q.natDegree) hphase
  change (B.a * den.map twist).natDegree = (B.b * den).natDegree at hdeg
  rw [natDegree_mul B.a_ne hden', natDegree_mul B.b_ne hden,
    natDegree_map_eq_of_injective twist.injective] at hdeg
  have hdeg' : B.b.natDegree = B.a.natDegree := by omega
  have hcop := coprime_contents B P
  have hheight := plane_height B P par hdeg'
  have hdvd : B.a ∣ den := hcop.dvd_of_dvd_mul_left
    (hphase ▸ dvd_mul_right B.a (den.map twist))
  have hheight' : B.a.natDegree + amplitudeDegree (B.α 0) (B.α 1) +
      (fixedNodes R).card ≤ heightCap := by
    rw [← hheight, D.height_eq]
    exact relation_height_le hu T
  refine ⟨{
    den := den
    U := B.a
    V := B.b
    A := B.α
    out := fun i j => P.output j i
    den_nodes := hnodes
    U_ne := B.a_ne
    V_ne := B.b_ne
    U_dvd := hdvd
    coprime := hcop
    phase := hphase
    degrees_eq := hdeg'
    primitive := B.α_primitive
    height := hheight'
    out_degree := by
      intro i j
      simpa only [hheight, ← Nat.add_assoc] using P.output_degree j i
    nodes := plane_nodes B P par
  }, hheight'⟩
end
end Checkpoint.FrontJoinAnchor
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Checkpoint.FrontJoinAnchor
noncomputable section
open Polynomial Checkpoint.FrontJoinCore FrobeniusLocator
open Checkpoint.FrontJoinDirection (Direction Regular Offset eval_twist)
open K1_12 (eval_unit_of_dvd invariant_multiple)
open K1_12 (coprime_factor_of_label)
open Checkpoint.FrontJoinDirection (E_nodes numerator numerator_degree fixed_numerator hits)
theorem normalize {u : Words} {deleted : Finset I} (F : Direction u deleted)
    (height : F.U.natDegree + F.s + deleted.card ≤ heightCap) (Γ : Finset K)
    (reg : ∀ γ ∈ Γ, Regular F γ) (original : ∀ g : Γ, BadMark u g.val)
    (avoid : ∀ g, Disjoint (original g).support deleted) (η ζ : Γ) (hne : ζ.val ≠ η.val)
    (O : Offset F (original η)) :
    ∃ M : AnchorModel u deleted, ∃ S : Γ → (Polynomial K),
      ∃ marks : ∀ g : Γ, AnchorMark M g.val (S g), ∀ g, (marks g).bad = original g := by
  classical
  let m (g : Γ) := original g
  obtain ⟨W,hW⟩ := O.left.trans F.U_dvd
  have hWn (i : I) : W.eval (node i) ≠ 0 :=
    eval_unit_of_dvd (hW ▸ dvd_mul_left W O.E) (F.den_nodes i)
  obtain ⟨L,c,hL,hLf,hLn,hsplit⟩ := invariant_multiple W hWn
  change L.map twist = L at hLf
  have hcn (i : I) : c.eval (node i) ≠ 0 :=
    eval_unit_of_dvd (hL ▸ dvd_mul_left c W) (hLn i)
  have hscalar (g : Γ) : ∃ S : (Polynomial K), S.map twist = S ∧
      numerator O (m g) = c * F.amp g.val * S := by
    obtain ⟨N, hN, hfix⟩ := fixed_numerator O W hW (m g) (avoid g) (reg g.val g.property)
    obtain ⟨S,hS,hNS⟩ := hsplit N hfix
    exact ⟨S,hS,by rw [hN,hNS]; ring⟩
  choose S hS ident using hscalar
  let word (i : I) := if i ∈ deleted then 0 else O.raw i / L.eval (node i)
  have hword (i : I) (hi : i ∉ deleted) : word i = O.raw i / L.eval (node i) := by simp [word, hi]
  have hden (i : I) : F.den.eval (node i) = O.E.eval (node i) * W.eval (node i) := by
    rw [hW, eval_mul]
  have hLval (i : I) : L.eval (node i) = W.eval (node i) * c.eval (node i) := by rw [hL, eval_mul]
  have hs : amplitudeDegree (F.amp η.val) (F.A 1) = F.s := by
    unfold amplitudeDegree
    rw [(reg η.val η.property).degree_eq]
    exact max_eq_left (le_max_right _ _)
  have hcop : IsCoprime O.E c := coprime_factor_of_label (sub_ne_zero.mpr hne) O.reduced (ident ζ)
  let M : AnchorModel u deleted := {
    shift := η.val
    pencil₀ := (m η).decoder
    pencil₁ := O.pencil
    pencil₀_degree := (m η).degree
    pencil₁_degree := O.pencil_degree
    E := O.E
    factor := c
    Q := O.Q
    A₀ := F.amp η.val
    A₁ := F.A 1
    word := word
    word_fixed := by
      intro i
      by_cases hi : i ∈ deleted
      · simp [word,hi]
      · rw [hword i hi, map_div₀, O.raw_fixed i hi, ← eval_twist L i, hLf]
    word_deleted := fun i hi => by simp [word, hi]
    E_monic := O.E_monic
    E_nodes := E_nodes O
    factor_nodes := fun i _ => hcn i
    coprime_factor := hcop
    offset_proper := O.proper
    offset_reduced := O.reduced
    adjacent_coprime := F.coprime.mono O.left O.right
    amplitudes_primitive := by
      obtain ⟨x,y,hxy⟩ := F.primitive
      exact ⟨x,y - x*C η.val,by unfold Direction.amp; linear_combination hxy⟩
    first_amplitude_unit := (reg η.val η.property).content_unit.of_isCoprime_of_dvd_right O.left
    height_bound := by
      rw [hs]
      have hd := natDegree_le_of_dvd O.left F.U_ne
      omega
    first_word := by
      intro i hi
      rw [O.first i hi, hword i hi]
      field_simp [F.den_nodes i, hLn i]
      rw [hden, hLval]
      ring
    second_word := by
      intro i hi
      rw [O.second i hi, hword i hi]
      field_simp [E_nodes O i, F.den_nodes i, hLn i]
      rw [hden, hLval]
      ring }
  have amp_eq (g : Γ) : P1.ModelAt.amplitude M g.val = F.amp g.val := by
    change F.amp η.val + C (g.val-η.val) * F.A 1 = F.amp g.val
    simp only [Direction.amp, map_sub]
    ring
  let marks (g : Γ) : AnchorMark M g.val (S g) := by
    have hreg := reg g.val g.property
    refine {
      bad := original g
      avoids_deleted := avoid g
      scalar_fixed := hS g
      scalar_degree := ?_
      scalar_hits := ?_
      pole_unit := ?_
      identity := ?_ }
    · by_cases hz : S g = 0
      · exact Or.inl hz
      right
      have hc : c ≠ 0 := fun h => hcn 0 (by rw [h, eval_zero])
      have hd := numerator_degree O (m g)
      rw [ident g, natDegree_mul (mul_ne_zero hc hreg.amp_ne) hz,
        natDegree_mul hc hreg.amp_ne, hreg.degree_eq] at hd
      change (S g).natDegree ≤ (k : ℤ) - 1 + (O.E.natDegree - c.natDegree -
        (amplitudeDegree (F.amp η.val) (F.A 1) : ℤ))
      rw [hs]
      omega
    · intro i hi
      have hits := hits O W hW (m g) (avoid g) i hi
      rw [ident g, eval_mul, eval_mul] at hits
      change (S g).eval (node i) = word i
      have hd := Finset.disjoint_left.mp (avoid g) hi
      rw [hword i hd, eq_div_iff (hLn i), hLval]
      apply mul_left_cancel₀ (hreg.node_unit i hd)
      linear_combination hits
    · rw [amp_eq g]
      exact hreg.content_unit.of_isCoprime_of_dvd_right O.left
    · rw [amp_eq g]
      exact ident g
  exact ⟨M, S, marks, fun g => rfl⟩
end
end Checkpoint.FrontJoinAnchor
end
section
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Checkpoint.FrontJoinAnchor
noncomputable section
open Polynomial Checkpoint.FrontJoinCore FrobeniusLocator
open Checkpoint.FrontJoinDirection (Regular excluded excluded_card_le cross_lift)
private theorem other_hits {u deleted} {M : AnchorModel u deleted} {γ δ : K} {S : (Polynomial K)}
    (m : AnchorMark M γ S) (n : AnchorMark M δ S) (i : I) (hi : i ∈ m.bad.support) :
    n.bad.decoder.eval (node i) = u 0 i + δ * u 1 i := by
  have hd := Finset.disjoint_left.mp m.avoids_deleted hi
  have h0 := M.first_word i hd
  have h1 := M.second_word i hd
  have h := congrArg (eval (node i)) n.identity
  simp only [P1.ModelAt.decoder, P1.ModelAt.amplitude, P1.ModelAt.label, eval_sub,
    eval_mul, eval_C, eval_add, m.scalar_hits i hi] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show M.E.eval (node i) * _ = 0 from ?_)).resolve_left (M.E_nodes i)
  linear_combination h - h0 - (δ - M.shift) * h1
private theorem same_scalar_label {u deleted} {M : AnchorModel u deleted} {γ δ : K} {S : (Polynomial K)}
    (m : AnchorMark M γ S) (n : AnchorMark M δ S) : γ = δ := by
  by_contra hne
  let V := (δ-γ)⁻¹ • (n.bad.decoder - m.bad.decoder)
  have hd : δ-γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hV : V.degree < k := Principal.degree_smul_lt _
    (Principal.degree_sub_lt n.bad.degree m.bad.degree)
  have hv (i : I) (hi : i ∈ m.bad.support) : V.eval (node i) = u 1 i := by
    simp only [V, eval_smul, eval_sub, smul_eq_mul, other_hits m n i hi, m.bad.hits i hi]
    field_simp [hd]
    ring
  apply m.bad.nonjoint
  refine ⟨⟨m.bad.decoder - γ • V, Principal.degree_sub_lt m.bad.degree
    (Principal.degree_smul_lt _ hV), ?_⟩, ⟨V, hV, hv⟩⟩
  intro i hi
  simp only [eval_sub, eval_smul, smul_eq_mul, m.bad.hits i hi, hv i hi]
  ring
theorem proof : Checkpoint.FrontJoinCore.c5 := by
  classical
  intro u hu T R D B _ par unit Γ bad normal
  by_cases hsmall : Γ.card ≤ anchorFee
  · exact Or.inl hsmall
  right
  obtain ⟨F, height⟩ := direction_of_rankThree hu B par unit
  let book := excluded F Γ
  have hbook : book ⊆ Γ := Finset.filter_subset _ _
  have hcard : book.card ≤ (p + 1) * F.s + F.U.natDegree + blockLength + 1 :=
    excluded_card_le F Γ
  have hbudget : book.card + 1 ≤ anchorFee := by
    have hprod := Nat.mul_le_mul_left p (show F.s ≤ heightCap by omega)
    rw [Nat.add_mul, one_mul] at hcard
    rw [← anchor_fee_exact]
    omega
  let Δ := Γ \ book
  have hbig : 1 < Δ.card := by
    have hpart := Finset.card_sdiff_add_card_eq_card hbook
    change Δ.card + book.card = Γ.card at hpart
    omega
  have regular (δ : K) (hd : δ ∈ Δ) : Regular F δ := by
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hd
    by_contra h
    exact hout (Finset.mem_filter.mpr ⟨hin, h⟩)
  let m (g : Δ) := Classical.choice (bad_mark u Γ bad g.val (Finset.mem_sdiff.mp g.property).1)
  have avoid (g : Δ) : Disjoint (m g).support (fixedNodes R) := by
    apply Finset.disjoint_left.mpr
    intro i hi hid
    exact (D.deleted_error g.val (normal g.val (Finset.mem_sdiff.mp g.property).1) (m g) i hid)
      ((m g).hits i hi)
  obtain ⟨η, hη, ζ, hζ, hne⟩ := Finset.one_lt_card.mp hbig
  let a : Δ := ⟨η, hη⟩
  let b : Δ := ⟨ζ, hζ⟩
  obtain ⟨lift⟩ := cross_lift F
  obtain ⟨O⟩ := Checkpoint.FrontJoinDirection.offset_of_anchor F lift (m a) (avoid a) (regular η hη)
  obtain ⟨M, S, marks, _⟩ := normalize F height Δ regular m avoid a b hne.symm O
  let scalar (γ : K) : (Polynomial K) := if h : γ ∈ Δ then S ⟨γ, h⟩ else 0
  have hmarked (γ : K) (hγ : γ ∈ Δ) : AnchorMark M γ (scalar γ) := by
    simpa only [scalar, dite_eq_left hγ] using marks ⟨γ, hγ⟩
  refine ⟨book, hbook, by omega, M, ⟨⟨scalar, hmarked, ?_⟩⟩⟩
  intro γ hγ δ hδ he
  exact same_scalar_label (hmarked γ hγ) (he ▸ hmarked δ hδ)
end
end Checkpoint.FrontJoinAnchor
end

end Merged_Front6969Rank5
end Z6969Source2224

end Merged_CP_FrontJoinFive

-- merge9 module CP_ProfileFacts
section Merged_CP_ProfileFacts

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
set_option Elab.async false

namespace Checkpoint.Profile
open ProximityPrize.Benchmark
open scoped NNReal

abbrev Rung := Fin 6
def agreement (i : Rung) : ℕ := ![179720,179711,179701,179691,179681,179672] i
def bits (i : Rung) : ℕ := 6971+i.val
abbrev den : ℕ := 1073741824
def num (i : Rung) : ℕ := (262145-agreement i)*4096-1
abbrev listCap : ℕ := 13665925000226259
abbrev fieldCap : ℕ := 274980728111395087
def heightCap (i : Rung) := 393215-2*agreement i
def rankFee (i : Rung) := agreement i-131072+2130706433*heightCap i
def anchorFee (i : Rung) := 2130706433*heightCap i+2*heightCap i+262146
def markCap (i : Rung) := fieldCap-listCap-rankFee i-anchorFee i

private def scaled (i : Rung) : ℕ := ![610929255668,607025621813,602717271031,598439261462,594191381101,590393875211] i
private theorem numeric (i : Rung) :
    0<num i ∧ num i<den ∧ Nat.Coprime (num i) den ∧
    (den-num i)^128*2^69*1000000000000 ≤ scaled i*den^128 ∧
    (scaled i)^100*2^(71+i.val) ≤ 1000000000000^100 := by
  fin_cases i <;> decide +kernel

theorem field_budget (i : Rung) :
    (markCap i+rankFee i+anchorFee i+listCap)*2^128 ≤ (2130706433:ℕ)^6 := by
  fin_cases i <;> decide +kernel

theorem admissible (i : Rung) : claimedRadius (num i) den ∈ Set.Ioo (0:ℝ≥0) IRSProfile.minRelativeDistance := by
  fin_cases i <;> constructor <;> norm_num [claimedRadius,IRSProfile.minRelativeDistance,num,den,agreement]

theorem threshold (i : Rung) {s : ℕ} (hits : (262144:ℝ)*(1-((claimedRadius (num i) den:ℝ≥0):ℝ))≤s) :
    agreement i≤s := by
  have strict : ((agreement i-1:ℕ):ℝ)<262144*(1-((claimedRadius (num i) den:ℝ≥0):ℝ)) := by
    fin_cases i <;> norm_num [claimedRadius,num,agreement,den]
  have := (show agreement i-1<s by exact_mod_cast strict.trans_le hits)
  omega

theorem score (i : Rung) :
    (1-claimedRadius (num i) den)^IRSProfile.repetitions≤claimedError (bits i) := by
  obtain ⟨_, hn, _, first, second⟩ := numeric i
  let x : ℝ≥0 := (1-claimedRadius (num i) den)^128
  have radius_le : claimedRadius (num i) den ≤ 1 := by
    unfold claimedRadius
    exact (div_le_one (by norm_num [den])).mpr (by exact_mod_cast hn.le)
  have diff : 1-claimedRadius (num i) den = ((den-num i:ℕ):ℝ≥0)/den := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub radius_le]
    fin_cases i <;> norm_num [claimedRadius,num,agreement,den]
  have upper : x*2^69 ≤ (scaled i:ℝ≥0)/1000000000000 := by
    dsimp only [x]
    rw [diff,div_pow,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast first
  have cross : x^100 * 2^(bits i) ≤ 1 := calc
    _ = (x*2^69)^100 * 2^(71+i.val) := by
      rw [mul_pow,mul_assoc,←pow_mul (2:ℝ≥0),←pow_add]
      rw [show bits i = 69*100+(71+i.val) by unfold bits; omega]
    _ ≤ ((scaled i:ℝ≥0)/1000000000000)^100 * 2^(71+i.val) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left' upper _) (by positivity)
    _ ≤ 1 := by
      rw [div_pow,div_mul_eq_mul_div,div_le_one (by positivity)]
      exact_mod_cast second
  unfold claimedError
  rw [← neg_div]
  change x ≤ (2:ℝ≥0)^(-((bits i:ℕ):ℝ)/100)
  apply (NNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<100)).mp
  rw [←NNReal.rpow_mul, div_mul_cancel₀ _ (by norm_num), NNReal.rpow_neg, NNReal.rpow_natCast]
  rw [show (100:ℝ)=((100:ℕ):ℝ) by norm_num, NNReal.rpow_natCast,←one_div]
  exact (le_div_iff₀ (by positivity)).mpr cross

#print axioms admissible
#print axioms score
#print axioms threshold
#print axioms field_budget
end Checkpoint.Profile

end Merged_CP_ProfileFacts

-- merge9 module CP_ListSupport
section Merged_CP_ListSupport

set_option Elab.async false

namespace Astra7
open MvPolynomial PolynomialDifferential
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4000
def displacementWeight (b n : ℕ) : Option (Fin n) → ℕ :=
  fun i => i.elim b (fun _ => 0)
variable {F : Type*}
section Semiring
variable [CommSemiring F]
theorem universalJet_offset (a b K j : ℕ) :
    SupportWeightOffset (Finsupp.weight (jetWeight a b K))
      (Finsupp.weight (displacementWeight b K)) (a + b*j)
      (universalTaylorJet (F := F) K j) := by
  classical
  apply SupportWeightOffset.sum
  intro l hl
  apply SupportWeightOffset.monomial
  have hj := (Finset.mem_filter.mp hl).2
  simp only [map_add, Finsupp.weight_single, smul_eq_mul,
    jetWeight, displacementWeight, Option.elim_some, Option.elim_none,
    mul_zero, zero_add, one_mul, add_zero]
  have hsub : l.val - j + j = l.val := Nat.sub_add_cancel hj
  nlinarith
theorem universalResidual_offset {r : ℕ} (a b K : ℕ) (center : F)
    (Q : DifferentialPolynomial F r) :
    SupportWeightOffset (Finsupp.weight (jetWeight a b K))
      (Finsupp.weight (displacementWeight b K))
      (Q.weightedTotalDegree (jetWeight a b (r+1)))
      (universalTaylorResidual K center Q) := by
  apply supportWeightOffset_aeval
  intro i
  cases i with
  | none =>
    apply SupportWeightOffset.add
    · exact SupportWeightOffset.C center
    · apply SupportWeightOffset.monomial
      simp [jetWeight, displacementWeight, Finsupp.weight_single]
  | some j => exact universalJet_offset a b K j.val
theorem residual_coeff_weight {r : ℕ} (a b K : ℕ) (center : F)
    (Q : DifferentialPolynomial F r) (h : ℕ) (m : Fin K →₀ ℕ)
    (hm : m ∈ ((optionEquivLeft F (Fin K)
      (universalTaylorResidual K center Q)).coeff h).support) :
    Finsupp.weight (coeffWeight a b K) m ≤
      b*h + Q.weightedTotalDegree (jetWeight a b (r+1)) := by
  have hb := universalResidual_offset a b K center Q (m.optionElim h)
    ((mem_support_coeff_optionEquivLeft F).mp hm)
  change Finsupp.weight (fun i : Option (Fin K) => i.elim 0 (coeffWeight a b K))
    (m.optionElim h) ≤
    Finsupp.weight (fun i : Option (Fin K) => i.elim b (fun _ => 0))
      (m.optionElim h) + _ at hb
  simp only [Finsupp.weight_optionElim, zero_mul, zero_add] at hb
  simpa [Finsupp.weight_apply, Nat.mul_comm] using hb
theorem initialSeparant_weight {r : ℕ} [Nontrivial F]
    (a b : ℕ) (center : F) (Q : DifferentialPolynomial F r) :
    (initialJetSeparant center Q).weightedTotalDegree (coeffWeight a b (r+1)) ≤
      Q.weightedTotalDegree (jetWeight a b (r+1)) - (a + b*r) := by
  apply le_trans (weightedTotalDegree_aeval_le_of_le
    (jetWeight a b (r+1)) (coeffWeight a b (r+1)) _ _ ?_)
  · simpa [initialJetSeparant, separant, jetWeight] using
      weightedTotalDegree_pderiv_le_sub (jetWeight a b (r+1))
        (some (Fin.last r)) Q
  · intro i
    cases i with
    | none => simp [jetWeight]
    | some j =>
        change (MvPolynomial.X j : MvPolynomial (Fin (r+1)) F).weightedTotalDegree
          (coeffWeight a b (r+1)) ≤ a+b*j.val
        rw [MvPolynomial.X, weightedTotalDegree_monomial _ _ 1 one_ne_zero]
        simp [Finsupp.weight_single, coeffWeight]
end Semiring
section Field
variable [Field F]
theorem rationalTaylor_weight {r : ℕ} (a b V : ℕ) (center : F)
    (Q : DifferentialPolynomial F r)
    (hV : a + b*r ≤ V)
    (hQ : Q.weightedTotalDegree (jetWeight a b (r+1)) ≤ V) (l : ℕ) :
    (rationalTaylorNumerator center Q l).weightedTotalDegree (coeffWeight a b (r+1)) ≤
      (2*(l-r)-1) * (V-(a+b*r)) + a + b*l := by
  have hs := (initialSeparant_weight a b center Q).trans
    (Nat.sub_le_sub_right hQ (a+b*r))
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rw [rationalTaylorNumerator]
    split_ifs with hl
    · have he : 2*(l-r)-1 = 0 := by omega
      rw [he, MvPolynomial.X, weightedTotalDegree_monomial _ _ 1 one_ne_zero]
      simp [Finsupp.weight_single, coeffWeight]
    · have hlr : r < l := by omega
      have hden : ∀ m ∈ ((optionEquivLeft F (Fin l)
          (universalTaylorResidual l center Q)).coeff (l-r)).support,
          Finsupp.weight (fun i : Fin l => 2*(i.val-r)-1) m ≤ 2*(l-r)-2 := by
        intro m hm
        exact denominator_weight_le_of_mem_universalTaylorResidual_coeff
          (r := r) (K := l) (h := l-r) (by omega) center Q m hm
      have hw : ∀ m ∈ ((optionEquivLeft F (Fin l)
          (universalTaylorResidual l center Q)).coeff (l-r)).support,
          (MvPolynomial.C (((optionEquivLeft F (Fin l)
            (universalTaylorResidual l center Q)).coeff (l-r)).coeff m) :
            MvPolynomial (Fin (r+1)) F).weightedTotalDegree (coeffWeight a b (r+1)) +
          Finsupp.weight (coeffWeight a b l) m ≤ b*(l-r)+V := by
        intro m hm
        simpa using (residual_coeff_weight a b l center Q (l-r) m hm).trans
          (Nat.add_le_add_left hQ _)
      have hd := weightedTotalDegree_clearedSubstitution_le_of_coeff MvPolynomial.C
        (initialJetSeparant center Q)
        (fun i : Fin l => rationalTaylorNumerator center Q i.val)
        (fun i => 2*(i.val-r)-1) (coeffWeight a b l) (coeffWeight a b (r+1))
        (2*(l-r)-2) (V-(a+b*r)) (b*(l-r)+V)
        ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff (l-r))
        hs (fun i => by simpa [coeffWeight, Nat.add_assoc] using ih i.val i.isLt) hden hw
      have hm := weightedTotalDegree_mul_le (coeffWeight a b (r+1))
        (-MvPolynomial.C ((l.choose r : F)⁻¹))
        (clearedSubstitution MvPolynomial.C (initialJetSeparant center Q)
          (fun i : Fin l => rationalTaylorNumerator center Q i.val)
          (fun i => 2*(i.val-r)-1) (2*(l-r)-2)
          ((optionEquivLeft F (Fin l) (universalTaylorResidual l center Q)).coeff (l-r)))
      have hc : (-MvPolynomial.C ((l.choose r : F)⁻¹) : MvPolynomial (Fin (r+1)) F).weightedTotalDegree
          (coeffWeight a b (r+1)) = 0 := by
        rw [← map_neg (MvPolynomial.C : F →+* MvPolynomial (Fin (r+1)) F)]
        exact weightedTotalDegree_C _ _
      rw [hc, zero_add] at hm
      apply hm.trans (hd.trans ?_)
      have he : 2*(l-r)-1 = (2*(l-r)-2)+1 := by omega
      have hsub := Nat.sub_add_cancel hV
      have hlsub : l-r+r=l := Nat.sub_add_cancel (Nat.le_of_lt hlr)
      rw [he]
      nlinarith
theorem commonTaylor_weight {r : ℕ} (a b V K τ : ℕ) (center : F)
    (Q : DifferentialPolynomial F r) (hτ : TaylorExponentSufficient r K τ)
    (hV : a+b*r ≤ V)
    (hQ : Q.weightedTotalDegree (jetWeight a b (r+1)) ≤ V) (l : Fin K) :
    (commonTaylorNumerator center Q τ l.val).weightedTotalDegree (coeffWeight a b (r+1)) ≤
      τ * (V-(a+b*r)) + a + b*l.val := by
  have hd := rationalTaylor_weight a b V center Q hV hQ l.val
  have hs := (initialSeparant_weight a b center Q).trans
    (Nat.sub_le_sub_right hQ (a+b*r))
  have hp := (weightedTotalDegree_pow_le (coeffWeight a b (r+1))
    (initialJetSeparant center Q) (τ-(2*(l.val-r)-1))).trans
      (Nat.mul_le_mul_left _ hs)
  have hm := weightedTotalDegree_mul_le (coeffWeight a b (r+1))
    (rationalTaylorNumerator center Q l.val)
    (initialJetSeparant center Q ^ (τ-(2*(l.val-r)-1)))
  have he := Nat.sub_add_cancel (hτ l)
  unfold commonTaylorNumerator
  nlinarith
end Field
end
end Astra7

namespace CJ0
noncomputable section
open Finset MvPolynomial
open scoped Polynomial BigOperators
open K1_14_6 (curve_degree_nat)
private theorem natDegree_bound {f : (Polynomial K)} (h : f.degree < k) : f.natDegree < k := by
  by_cases hz : f = 0
  · rw [hz, Polynomial.natDegree_zero]
    exact Nat.zero_lt_succ _
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).2 h
private theorem coeffPoint_injOn {A w} {Γ : Finset (Polynomial K)} (h : (Γ : Set (Polynomial K)) ⊆ close A w) :
    Set.InjOn coeffPoint (Γ : Set (Polynomial K)) := by
  intro f hf g hg heq
  apply Polynomial.ext
  intro j
  by_cases hj : j < k
  · exact embed.injective (congrFun heq ⟨j, hj⟩)
  · have hfj := (natDegree_bound (h hf).1).trans_le (Nat.le_of_not_gt hj)
    have hgj := (natDegree_bound (h hg).1).trans_le (Nat.le_of_not_gt hj)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hfj, Polynomial.coeff_eq_zero_of_natDegree_lt hgj]
private theorem zeroDim_count {A w} {Γ : Finset (Polynomial K)} (h : (Γ : Set (Polynomial K)) ⊆ close A w) (P : Ideal CoeffRing)
    (hdim : (affineHilbertPolynomial P).natDegree = 0)
    (hpoints : ∀ γ ∈ Γ, coeffPoint γ ∈ zeroLocus Geo P) :
    (Γ.card : ℚ) ≤ affineDegree P := by
  classical
  let A := Γ.image (coeffPoint)
  have hA : A.card = Γ.card := card_image_of_injOn (coeffPoint_injOn h)
  have hsub : (A : Set _) ⊆ zeroLocus Geo P := by
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hy
    exact hpoints γ hγ
  obtain ⟨hfinite, hdegree⟩ :=
    finite_zeroLocus_and_ncard_le_affineDegree (K := Geo) P hdim
  have hn := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset, hA] at hn
  exact (Nat.cast_le.mpr hn).trans hdegree
private theorem section_count {A w} {Γ : Finset (Polynomial K)} (h : (Γ : Set (Polynomial K)) ⊆ close A w) {P : Ideal CoeffRing}
    (hP : P.IsPrime) (hpoints : ∀ γ ∈ Γ, coeffPoint γ ∈ zeroLocus Geo P)
    (x a : K) (hmiss : ∃ γ ∈ Γ, γ.eval x ≠ a)
    {c : ℚ} (hc : 0 ≤ c)
    (bound : ∀ (V : Finset (Polynomial K)), V ⊆ Γ → ∀ (Q : Ideal CoeffRing), Q.IsPrime →
      (affineHilbertPolynomial Q).natDegree + 1 = (affineHilbertPolynomial P).natDegree →
      (∀ γ ∈ V, coeffPoint γ ∈ zeroLocus Geo Q) →
      (V.card : ℚ) ≤ c * affineDegree Q) :
    ((Γ.filter fun γ => γ.eval x = a).card : ℚ) ≤ c * affineDegree P := by
  classical
  let prime := hP
  let cut := valueCut x a
  let Ps := (P ⊔ Ideal.span {cut}).minimalPrimesFinset
  let U := Γ.filter fun γ => γ.eval x = a
  let part (Q : Ideal CoeffRing) := U.filter fun f => coeffPoint f ∈ zeroLocus Geo Q
  have hproper : cut ∉ P := by
    obtain ⟨γ, hγ, hv⟩ := hmiss
    intro hm
    exact hv ((valueCut_eval (h hγ).1 x a).mp (hpoints γ hγ _ hm))
  have hcover : U ⊆ Ps.biUnion part := by
    intro γ hγ
    obtain ⟨hγΓ, hv⟩ := mem_filter.mp hγ
    have hp : coeffPoint γ ∈ zeroLocus Geo (P ⊔ Ideal.span {cut}) :=
      mem_zeroLocus_sup_span_singleton_iff.mpr
        ⟨hpoints γ hγΓ, (valueCut_eval (h hγΓ).1 x a).mpr hv⟩
    obtain ⟨Q, hQ, hγQ⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ hp (by simp)
    exact mem_biUnion.mpr ⟨Q, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,
      mem_filter.mpr ⟨hγ, hγQ⟩⟩
  have hsum : U.card ≤ ∑ Q ∈ Ps, (part Q).card :=
    (card_le_card hcover).trans card_biUnion_le
  have hdeg : (∑ Q ∈ Ps, affineDegree Q) ≤ affineDegree P := by
    simpa only [Ps, Nat.cast_one, one_mul] using
      principalCut_sum_affineDegree_minimalPrimes_le hproper (valueCut_degree x a)
  change (U.card : ℚ) ≤ c * affineDegree P
  calc
    _ ≤ ∑ Q ∈ Ps, ((part Q).card : ℚ) := by exact_mod_cast hsum
    _ ≤ ∑ Q ∈ Ps, c * affineDegree Q := by
      apply sum_le_sum
      intro Q hQ
      have hmin := Ideal.mem_minimalPrimesFinset.mp hQ
      exact bound _ ((filter_subset _ _).trans (filter_subset _ _)) Q hmin.isPrime
        (principalCut_natDegree_affineHilbertPolynomial_add_one hproper hmin)
        (fun _ hγ => (mem_filter.mp hγ).2)
    _ ≤ c * affineDegree P := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hdeg hc
private theorem surface_capacity {A w} {T : Finset (Polynomial K)} (hT : (T : Set (Polynomial K)) ⊆ close A w)
    (hA : AgreementOK A) {P : Ideal CoeffRing} (hp : P.IsPrime)
    (hd : (affineHilbertPolynomial P).natDegree = 2)
    (hpoints : ∀ f ∈ T, coeffPoint f ∈ zeroLocus Geo P) :
    (gap A : ℚ)*T.card ≤ (errors A : ℚ)*(2*affineDegree P) + gap A := by
  classical
  let cost := 2*affineDegree P
  have hcost : 0 ≤ cost := mul_nonneg (by decide) (affineDegree_nonneg P)
  have hn := section_capacity hT hA ⌊cost⌋₊ fun i hi => by
    apply (Nat.le_floor_iff hcost).mpr
    apply section_count hT hp hpoints (node i) (w i) hi (c := 2) (by decide)
    exact fun _ hV _ hprime hdim hpts =>
      (curve_capacity (fun _ hf => hT (hV hf)) hA hprime (by omega) hpts).2
  have hq : (gap A : ℚ)*T.card ≤ (errors A : ℚ)*(⌊cost⌋₊ : ℚ) + gap A := by exact_mod_cast hn
  exact hq.trans (add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le hcost)
    (Nat.cast_nonneg (errors A))) le_rfl)
theorem family_capacity {A w r budget} {T : Finset (Polynomial K)} (hT : (T : Set (Polynomial K)) ⊆ close A w)
    (hA : AgreementOK A) (hr : r = 1 ∨ r = 2) (F : Family r) (hg : ImageDegrees F budget)
    (hcover : ∀ f ∈ T, ∃ i, coeffPoint f ∈ (F.chart i).imageSet) :
    (gap A : ℚ)*T.card ≤ (errors A : ℚ)*(r*budget : ℕ) + (gap A : ℚ)*F.count := by
  classical
  let part (i : Fin F.count) := T.filter fun f => coeffPoint f ∈ (F.chart i).imageSet
  have hc : T.card ≤ ∑ i, (part i).card := by
    apply (card_le_card (t := univ.biUnion part) ?_).trans card_biUnion_le
    intro f hf
    obtain ⟨i, hi⟩ := hcover f hf
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hf, hi⟩⟩
  have hone (i : Fin F.count) : (gap A : ℚ)*(part i).card ≤
      (errors A : ℚ)*r*affineDegree (F.chart i).ideal + gap A := by
    have hsub : (part i : Set (Polynomial K)) ⊆ close A w := fun _ hf => hT (mem_filter.mp hf).1
    have hp : ∀ f ∈ part i, coeffPoint f ∈ zeroLocus Geo (F.chart i).ideal :=
      fun _ hf => zeroLocus_vanishingIdeal_le _ (mem_filter.mp hf).2
    rcases hr with h | h
    · have hh := (curve_capacity hsub hA (hg.prime i) ((hg.dimension i).trans h) hp).1
      simpa only [h, Nat.cast_one, mul_one] using hh
    · have hh := surface_capacity hsub hA (hg.prime i) ((hg.dimension i).trans h) hp
      simpa only [h, Nat.cast_ofNat, mul_assoc] using hh
  have hq : (T.card : ℚ) ≤ ∑ i, ((part i).card : ℚ) := by exact_mod_cast hc
  calc
    _ ≤ (gap A : ℚ) * ∑ i, ((part i).card : ℚ) := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    _ = ∑ i, (gap A : ℚ) * (part i).card := mul_sum ..
    _ ≤ _ := sum_le_sum fun i _ => hone i
    _ = (errors A : ℚ)*r * (∑ i, affineDegree (F.chart i).ideal) + (gap A : ℚ)*F.count := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_comm (F.count : ℚ)]
    _ ≤ _ := by
      rw [Nat.cast_mul, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hg.total
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) le_rfl
end
end CJ0

namespace CJ0_3
noncomputable section
open CJ0 Polynomial PolynomialDifferential MvPolynomial
open scoped BigOperators
theorem readJet_eq {L : ℕ} (P : (Polynomial Geo)) (hp : P.degree < L) (j : ℕ) :
    (∑ i : Fin L, (i.val.choose j : Geo) * center^(i.val-j) * P.coeff i.val) =
      (hasseDeriv j P).eval center := by
  rw [hasseDeriv_apply, ← Polynomial.sum_fin
    (fun i c => monomial (i - j) ((i.choose j : Geo) * c)) (by simp) hp, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial]
  ring
private theorem weighted_map_eq {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (hφ : Function.Injective φ) (w : σ → ℕ) (P : MvPolynomial σ R) :
    (MvPolynomial.map φ P).weightedTotalDegree w = P.weightedTotalDegree w := by
  unfold weightedTotalDegree
  rw [support_map_of_injective P hφ]
theorem initial_weight (w : Fin 3 → ℕ) (G : Equation) :
    (initial G).weightedTotalDegree w = G.weightedTotalDegree (fun j => j.elim 0 w) := by
  rw [initial_eq_map, weighted_map_eq _ centerMap_injective, weightedTotalDegree_optionEquivRight]
theorem lifted_weight (w : Option (Fin 3) → ℕ) (G : Equation) :
    (lifted G).weightedTotalDegree w = G.weightedTotalDegree w :=
  weighted_map_eq embed embed.injective w G
theorem lifted_total (G : Equation) : jetTotalDegree (lifted G) = jetTotalDegree G :=
  lifted_weight jetDegreeWeight G
theorem lifted_top (G : Equation) :
    jetDegree (lifted G) (Fin.last 2) = jetDegree G (Fin.last 2) := by
  simpa only [jetDegree, weightedTotalDegree_piSingle] using
    lifted_weight (Pi.single (some (Fin.last 2)) 1) G
theorem orderTwo_of_dvd {s : Source} {G Q : Equation} (hQ : OrderTwo s Q) (h : G ∣ Q) :
    OrderTwo s G := by
  refine ⟨ne_zero_of_dvd_ne_zero hQ.1 h,
    (weightedTotalDegree_le_of_dvd jetDegreeWeight h hQ.1).trans hQ.2.1,
    (weightedTotalDegree_le_of_dvd CJ0.indexWeight h hQ.1).trans hQ.2.2.1, ?_⟩
  have htop := weightedTotalDegree_le_of_dvd (Pi.single (some (Fin.last 2)) 1) h hQ.1
  rw [weightedTotalDegree_piSingle, weightedTotalDegree_piSingle] at htop
  exact htop.trans hQ.2.2.2
theorem totalWeight_eq : (fun j : Option (Fin 3) => j.elim 0 (1 : Fin 3 → ℕ)) =
    jetDegreeWeight := by
  funext j
  cases j <;> rfl
private theorem topWeight_eq : (fun j : Option (Fin 3) =>
    j.elim 0 (Pi.single (Fin.last 2) 1)) = Pi.single (some (Fin.last 2)) (1 : ℕ) := by
  funext j
  cases j <;> simp [Pi.single_apply]
theorem factor_weights {s : Source} {Q : Equation} (hQ : OrderTwo s Q) (F : FactorFamily Q) :
    (∑ i, (F.equation i).totalDegree) ≤ s.B ∧
    (∑ i, (F.equation i).weightedTotalDegree Fin.val) ≤ s.J ∧
    (∑ i, (F.equation i).degreeOf (Fin.last 2)) ≤ s.C := by
  have hn := initial_ne_zero hQ.1
  have h (w : Fin 3 → ℕ) :
      (∑ i, (F.equation i).weightedTotalDegree w) ≤ (initial Q).weightedTotalDegree w :=
    sum_weightedTotalDegree_le_of_prod_dvd w Finset.univ F.equation hn F.product_dvd
  have ht := h (1 : Fin 3 → ℕ)
  have hi := h Fin.val
  have hc := h (Pi.single (Fin.last 2) 1)
  rw [initial_weight, totalWeight_eq] at ht
  rw [initial_weight] at hi
  rw [initial_weight, topWeight_eq, weightedTotalDegree_piSingle] at hc
  simp only [weightedTotalDegree_one] at ht
  simp only [weightedTotalDegree_piSingle] at hc
  exact ⟨ht.trans hQ.2.1, hi.trans hQ.2.2.1, hc.trans hQ.2.2.2⟩
theorem factor_count {Q : Equation} (F : FactorFamily Q) :
    F.count ≤ ∑ i, (F.equation i).totalDegree := by
  classical
  have h (i : Fin F.count) : 1 ≤ (F.equation i).totalDegree := by
    by_contra! hh
    have hdeg : (F.equation i).totalDegree = 0 := by omega
    have he := totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hz : (F.equation i).coeff 0 ≠ 0 := fun hz =>
      (F.irreducible i).ne_zero (he.trans (by rw [hz, map_zero]))
    exact (F.irreducible i).not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  calc
    F.count = ∑ _ : Fin F.count, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i
theorem degreeOf_top_of_index {P : InitialRing 2} {d : ℕ}
    (hP : P.weightedTotalDegree Fin.val ≤ d) : P.degreeOf (Fin.last 2) ≤ d / 2 := by
  classical
  apply degreeOf_le_iff.mpr
  intro m hm
  have hweight : 2 * m (Fin.last 2) ≤ Finsupp.weight Fin.val m := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    have hsum : m (Fin.last 2) • (Fin.last 2).val ≤ ∑ i, m i • Fin.val i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (m i • Fin.val i))
        (Finset.mem_univ (Fin.last 2))
    simpa only [Fin.val_last, smul_eq_mul, Nat.mul_comm 2] using hsum
  have h := hweight.trans ((le_weightedTotalDegree Fin.val hm).trans hP)
  omega
theorem coeffWeight_eq : Astra7.coeffWeight 0 1 (2 + 1) = Fin.val := by
  funext i
  simp [Astra7.coeffWeight]
end
end CJ0_3
section
namespace CJ0_3_2
noncomputable section
open CJ0 PolynomialDifferential MvPolynomial
open scoped BigOperators
set_option maxRecDepth 4000
private def coeffWeight {L : ℕ} (i : Fin L) : ℕ := i.val - 1
private def jetWeight (L : ℕ) : Option (Fin L) → ℕ :=
  fun i => i.elim 0 coeffWeight
private theorem jetWeight_initial :
    jetWeight 3 = Pi.single (some (Fin.last 2)) 1 := by
  funext i
  cases i with
  | none => simp [jetWeight]
  | some j => fin_cases j <;> decide
section Field
variable {F : Type*} [Field F]
private theorem universalJet_offset (L j : ℕ) :
    SupportWeightOffset (Finsupp.weight (jetWeight L))
      (Finsupp.weight (Astra7.displacementWeight 1 L)) (j - 1)
      (universalTaylorJet (F := F) L j) := by
  classical
  apply SupportWeightOffset.sum
  intro i hi
  apply SupportWeightOffset.monomial
  have hj := (Finset.mem_filter.mp hi).2
  simp only [map_add, Finsupp.weight_single, smul_eq_mul, jetWeight,
    Astra7.displacementWeight, coeffWeight, Option.elim_some, Option.elim_none,
    mul_zero, zero_add, one_mul, add_zero, mul_one]
  omega
private theorem residual_coeff_weight (L h : ℕ) (x : F) (Q : DifferentialPolynomial F 2)
    {c : ℕ} (hQ : Q.degreeOf (some (Fin.last 2)) ≤ c)
    {m : Fin L →₀ ℕ}
    (hm : m ∈ ((optionEquivLeft F (Fin L) (universalTaylorResidual L x Q)).coeff h).support) :
    Finsupp.weight coeffWeight m ≤ h + c := by
  have hres : SupportWeightOffset (Finsupp.weight (jetWeight L))
      (Finsupp.weight (Astra7.displacementWeight 1 L))
      (Q.weightedTotalDegree (jetWeight 3)) (universalTaylorResidual L x Q) := by
    apply supportWeightOffset_aeval
    intro i
    cases i with
    | none =>
      apply SupportWeightOffset.add
      · exact SupportWeightOffset.C x
      · apply SupportWeightOffset.monomial
        simp [jetWeight, Astra7.displacementWeight, Finsupp.weight_single]
    | some j => exact universalJet_offset L j.val
  have hw := hres (m.optionElim h) ((mem_support_coeff_optionEquivLeft F).mp hm)
  change Finsupp.weight (fun i : Option (Fin L) => i.elim 0 coeffWeight) (m.optionElim h) ≤
    Finsupp.weight (fun i : Option (Fin L) => i.elim 1 (fun _ => 0)) (m.optionElim h) +
      Q.weightedTotalDegree (jetWeight 3) at hw
  rw [Finsupp.weight_elim_one_zero, Finsupp.optionElim_apply_none,
    Finsupp.weight_optionElim, zero_mul, zero_add, jetWeight_initial,
    weightedTotalDegree_piSingle] at hw
  exact hw.trans (Nat.add_le_add_left hQ h)
private theorem initial_coord_bound (l : ℕ) (hl : l < 3) :
    (MvPolynomial.X (⟨l, hl⟩ : Fin 3) : MvPolynomial (Fin 3) F).degreeOf (Fin.last 2) ≤ l - 1 := by
  rw [degreeOf_X]
  split
  · rename_i he
    have he' := congrArg Fin.val he
    change 2 = l at he'
    omega
  · exact Nat.zero_le _
private theorem rationalTaylor_top (x : F) (Q : DifferentialPolynomial F 2) {c : ℕ}
    (hc : 0 < c) (hQ : Q.degreeOf (some (Fin.last 2)) ≤ c) (l : ℕ) :
    (rationalTaylorNumerator x Q l).degreeOf (Fin.last 2) ≤
      (2 * (l - 2) - 1) * (c - 1) + (l - 1) := by
  have hsep := (degreeOf_initialJetSeparant_le x Q).trans (Nat.sub_le_sub_right hQ 1)
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rw [rationalTaylorNumerator]
    split_ifs with hl
    · exact (initial_coord_bound (F := F) l hl).trans (Nat.le_add_left _ _)
    · let R := (optionEquivLeft F (Fin l) (universalTaylorResidual l x Q)).coeff (l - 2)
      have hden : ∀ m ∈ R.support,
          Finsupp.weight (fun i : Fin l => 2 * (i.val - 2) - 1) m ≤ 2 * (l - 2) - 2 :=
        fun m hm => denominator_weight_le_of_mem_universalTaylorResidual_coeff
          (r := 2) (K := l) (h := l - 2) (by omega) x Q m hm
      have hw : ∀ m ∈ R.support, Finsupp.weight coeffWeight m ≤ (l - 2) + c :=
        fun _ hm => residual_coeff_weight l (l - 2) x Q hQ hm
      have hd := degreeOf_clearedSubstitution (Fin.last 2) (initialJetSeparant x Q)
        (fun i : Fin l => rationalTaylorNumerator x Q i.val)
        (fun i => 2 * (i.val - 2) - 1) coeffWeight (2 * (l - 2) - 2) (c - 1)
        ((l - 2) + c) R hsep (fun i => ih i.val i.isLt) hden hw
      have hstep : 2 * (l - 2) - 1 = (2 * (l - 2) - 2) + 1 := by omega
      have hbudget : (l - 2) + c = (c - 1) + (l - 1) := by omega
      refine (degreeOf_mul_le _ _ _).trans ?_
      simp only [degreeOf_neg, degreeOf_C, zero_add]
      apply hd.trans
      rw [hstep, Nat.add_mul, one_mul, hbudget, Nat.add_assoc]
theorem commonTaylor_top (x : F) (Q : DifferentialPolynomial F 2) {c L τ : ℕ}
    (hc : 0 < c) (hQ : Q.degreeOf (some (Fin.last 2)) ≤ c) (hτ : TaylorExponentSufficient 2 L τ)
    (l : Fin L) :
    (commonTaylorNumerator x Q τ l.val).degreeOf (Fin.last 2) ≤ τ * (c - 1) + (l.val - 1) := by
  have hsep := (degreeOf_initialJetSeparant_le x Q).trans (Nat.sub_le_sub_right hQ 1)
  let d := 2 * (l.val - 2) - 1
  have he : τ - d + d = τ := Nat.sub_add_cancel (hτ l)
  unfold commonTaylorNumerator
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add (rationalTaylor_top x Q hc hQ l.val)
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left (τ - d) hsep))).trans
  change d * (c - 1) + (l.val - 1) + (τ - d) * (c - 1) ≤ _
  rw [Nat.add_right_comm, ← Nat.add_mul, Nat.add_comm d (τ - d), he]
end Field
end
end CJ0_3_2
end

namespace CJ0_4
noncomputable section
open CJ0 MvPolynomial
variable {r : ℕ}
private theorem eq_zero_of_openEval {T : Chart r} [(sourceIdeal T).IsPrime]
    (hD : T.denominator ∉ sourceIdeal T) {z : ChartOpen T}
    (hz : ∀ y (hy : y ∈ T.locus), openEval hy z = 0) : z = 0 := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj
    (Ideal.Quotient.mk (sourceIdeal T) T.denominator) z
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  change z * localize T T.denominator ^ m = localize T q at ha
  have hq : q ∈ sourceIdeal T := by
    have hmul : T.denominator * q ∈ sourceIdeal T := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Geo) (sourceIdeal T)]
      intro y hy
      change eval y (T.denominator * q) = 0
      by_cases hyD : eval y T.denominator = 0
      · rw [map_mul, hyD, zero_mul]
      · have hy' : y ∈ T.locus := ⟨hy _ (Ideal.subset_span (by simp)), hyD⟩
        have he := congrArg (openEval hy') ha
        rw [map_mul, map_pow, openEval_localize, openEval_localize, hz y hy', zero_mul] at he
        rw [map_mul, ← he, mul_zero]
    exact (‹(sourceIdeal T).IsPrime›.mem_or_mem hmul).resolve_left hD
  have hq0 : localize T q = 0 := by
    change algebraMap (InitialRing r ⧸ sourceIdeal T) (ChartOpen T)
      (Ideal.Quotient.mk (sourceIdeal T) q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
  rw [hq0] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit (S := ChartOpen T)
    (Ideal.Quotient.mk (sourceIdeal T) T.denominator)).pow m).mul_right_cancel
      (ha.trans (zero_mul _).symm)
private def jetForm (j : ℕ) : CoeffRing :=
  ∑ i : Fin k, C ((i.val.choose j : Geo) * center^(i.val-j)) * MvPolynomial.X i
private theorem eval_jetForm (y : Fin k → Geo) (j : ℕ) :
    eval y (jetForm j) = readJet y j := by
  simp [jetForm, readJet]
private theorem chartMap_recover (T : Chart r) (hT : ChartOK T) [(sourceIdeal T).IsPrime]
    (hD : T.denominator ∉ sourceIdeal T) :
    (chartMap T).comp (aeval fun j : Fin (r+1) => jetForm j.val) = localize T := by
  apply MvPolynomial.algHom_ext
  intro j
  change chartMap T (aeval (fun j : Fin (r+1) => jetForm j.val) (MvPolynomial.X j)) =
    localize T (MvPolynomial.X j)
  rw [aeval_X, ← sub_eq_zero]
  apply eq_zero_of_openEval hD
  intro y hy
  rw [map_sub, openEval_chartMap, openEval_localize, eval_jetForm, eval_X, hT.recover y hy j, sub_self]
theorem image_geometry (T : Chart r) (hT : ChartOK T) :
    T.ideal.IsPrime ∧ (affineHilbertPolynomial T.ideal).natDegree = r := by
  have hprime : (sourceIdeal T).IsPrime :=
    Ideal.span_singleton_prime hT.irreducible.ne_zero |>.mpr hT.irreducible.prime
  let := hprime
  have hD : T.denominator ∉ sourceIdeal T :=
    fun h => hT.nonvanishing (Ideal.mem_span_singleton.mp h)
  have hne : Ideal.Quotient.mk (sourceIdeal T) T.denominator ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hD
  let : IsDomain (ChartOpen T) := Localization.Away.isDomain hne
  have hreg := (IsRegular.of_ne_zero hne).1
  have hsource : (affineHilbertPolynomial (sourceIdeal T)).natDegree = r := by
    have h := natDegree_affineHilbertPolynomial_span_singleton_add_one
      hT.irreducible.ne_zero hprime.ne_top
    rw [Nat.card_fin] at h
    exact Nat.add_right_cancel h
  rw [imageIdeal_eq_ker T hD]
  refine ⟨RingHom.ker_isPrime _, Eq.trans (le_antisymm ?_ ?_) hsource⟩
  · let E := awayPresentationEquiv (sourceIdeal T) T.denominator
    exact (natDegree_affineHilbertPolynomial_le_of_injective
      (E.symm.toAlgHom.comp (Ideal.kerLiftAlg (chartMap T)))
      (E.symm.injective.comp (Ideal.kerLiftAlg_injective (chartMap T)))).trans
      (natDegree_affineHilbertPolynomial_awayPresentationIdeal_le (sourceIdeal T) T.denominator)
  · exact natDegree_affineHilbertPolynomial_le_of_away_range (sourceIdeal T) T.denominator hreg
      (chartMap T)
      (fun q => ⟨_, DFunLike.congr_fun (chartMap_recover T hT hD) q⟩) le_rfl
end
end CJ0_4

namespace Sol1.C40Primitives
open Polynomial PolynomialDifferential
theorem native_binomial_guard {E : Type*} [Field E] [CharP E 2130706433]
    (r : ℕ) (_hr : r ≤ 2) (i : ℕ) (hri : r < i) (hi : i < 131073) :
    (i.choose r : E) ≠ 0 := by
  have h := natCast_choose_ne_zero_of_ringChar (D := 131072) (s := r)
    (Or.inr (by rw [ringChar.eq E 2130706433]; norm_num)) (i - r)
    (by omega)
  simpa only [Nat.sub_add_cancel (Nat.le_of_lt hri)] using h
end Sol1.C40Primitives

namespace FrobeniusLocator.Strata
noncomputable section
open Polynomial Finset
variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
theorem bounded_locator_quotient (x : ι → F) (S : Finset ι) (P : (Polynomial F)) (t : ℕ)
    (hS : S.card≤t) (hP : P.natDegree≤t) (hdiv : locator x S∣P) :
    ∃ Q : (Polynomial F), Q.degree<(t-S.card+1 : ℕ) ∧ P=locator x S*Q := by
  obtain ⟨Q,hQ⟩ := hdiv
  refine ⟨Q,?_,hQ⟩
  by_cases hq : Q=0
  · simp [hq]
  have hd := natDegree_mul (locator_monic x S).ne_zero hq
  rw [← hQ,locator_natDegree] at hd
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (show Q.natDegree<t-S.card+1 by omega))
end
end FrobeniusLocator.Strata

end Merged_CP_ListSupport

-- merge9 module CP_ListGeometry
section Merged_CP_ListGeometry

set_option Elab.async false

-- merged module StructuralListDefs
section Merged_StructuralListDefs
set_option Elab.async false
namespace StructuralList
open CJ0
def exponent (length : ℕ) : ℕ := max (2 * length - 7) (length - 2)
def totalCap (s : Source) (length : ℕ) : ℕ :=
  1 + exponent length * (s.B - 1)
def indexCap (s : Source) (length : ℕ) : ℕ :=
  exponent length * (s.J - 2) + length - 1
def topCap (s : Source) (length : ℕ) : ℕ :=
  min (exponent length * (s.C - 1) + length - 2) (indexCap s length / 2)
def InBand (s : Source) (length : ℕ) (P : InitialRing 2) : Prop :=
  P.totalDegree ≤ totalCap s length ∧
    P.weightedTotalDegree Fin.val ≤ indexCap s length ∧
    P.degreeOf (Fin.last 2) ≤ topCap s length
structure ShortBand (s : Source) (length : ℕ) (T : Chart 2) : Prop where
  denominator : InBand s length T.denominator
  numerator : ∀ i, InBand s length (T.numerator i)
end StructuralList

end Merged_StructuralListDefs

-- merged module StructuralListArithmetic
section Merged_StructuralListArithmetic

set_option Elab.async false
set_option maxRecDepth 6000

namespace StructuralList

open CJ0

def shortLength (common : ℕ) : ℕ := max 3 (k - common)

def incidenceFactor (A common : ℕ) : ℚ := (n - common : ℕ) / (A - common : ℕ)

def baseFactor (A : ℕ) : ℚ := (n : ℚ) / A

def curveFactor (A : ℕ) : ℚ := (errors A : ℚ) / gap A

def volumeTotal (s : Source) (length : ℕ) : ℚ :=
  2 * topCap s length * ((indexCap s length : ℚ) - topCap s length)

def volumeIndex (s : Source) (length : ℕ) : ℚ :=
  topCap s length * (2 * totalCap s length - 2 * indexCap s length + topCap s length)

def volumeTop (s : Source) (length : ℕ) : ℚ :=
  ((indexCap s length : ℚ) - 2 * topCap s length) *
    (2 * totalCap s length - indexCap s length)

def surfacePrice (A : ℕ) (s : Source) : ℚ :=
  baseFactor A * (curveFactor A * R₂ s + (s.B : ℚ) * totalCap s k)

def totalPrice (A : ℕ) (s : Source) : ℚ :=
  surfacePrice A s + curveFactor A * R₁ s + s.B + (H s : ℚ) ^ 2

def tariff (A : ℕ) (s : Source) : ℕ := ⌈totalPrice A s⌉₊

theorem indexCap_le_totalCap (s : Source) (hs : ShapeOK s) (L : ℕ) (hL : 3 ≤ L) :
    indexCap s L ≤ totalCap s L := by
  have hj : 2 ≤ s.J := by have := hs.index_top; have := hs.top_pos; omega
  have hb := hs.total_index
  have ht : L - 2 ≤ exponent L := le_max_right _ _
  have ht' := Nat.mul_le_mul_left (exponent L) (show s.J - 2 + 1 ≤ s.B - 1 by omega)
  rw [Nat.mul_add, Nat.mul_one] at ht'
  unfold indexCap totalCap
  omega

theorem twice_topCap_le (s : Source) (L : ℕ) : 2 * topCap s L ≤ indexCap s L := by
  have he : topCap s L ≤ indexCap s L / 2 := min_le_right _ _
  omega

private theorem topCap_eq (s : Source) (L : ℕ) (hL : 3 ≤ L)
    (hJ : 2 * s.C + 1 ≤ s.J) (hc : 0 < s.C) :
    topCap s L = exponent L * (s.C - 1) + L - 2 := by
  have ht : L - 2 ≤ exponent L := le_max_right _ _
  have hb := Nat.mul_le_mul_left (exponent L)
    (show 2 * (s.C - 1) + 1 ≤ s.J - 2 by omega)
  rw [Nat.mul_add, Nat.mul_one, show exponent L * (2 * (s.C - 1)) =
    2 * (exponent L * (s.C - 1)) by ring] at hb
  have hc' : 2 * (exponent L * (s.C - 1) + L - 2) ≤ indexCap s L := by
    unfold indexCap
    omega
  unfold topCap
  exact min_eq_left (by omega)

theorem incidenceLength (A common : ℕ) (hA : k + 5 ≤ A) (hAn : A ≤ n)
    (hc : common ≤ N) :
    incidenceFactor A common * shortLength common ≤ baseFactor A * k := by
  have hk : common < k := Nat.lt_succ_of_le hc
  have hcn : common ≤ n := by unfold k n at *; omega
  have hca : common < A := hk.trans_le (by omega)
  have hAq : (0 : ℚ) < A := by positivity
  have hx : (0 : ℚ) < (A - common : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hca
  unfold incidenceFactor baseFactor
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hx hAq]
  rw [Nat.cast_sub hcn, Nat.cast_sub hca.le]
  by_cases hlong : 3 ≤ k - common
  · unfold shortLength
    rw [max_eq_right hlong, Nat.cast_sub hk.le]
    have hcq : (0 : ℚ) ≤ common := by positivity
    have hcK : (common : ℚ) ≤ k := Nat.cast_le.mpr hk.le
    have hbound : (n : ℚ) ≤ n + k - common := by linarith
    have hnq : (0 : ℚ) ≤ n := by positivity
    have hknq : (k : ℚ) ≤ A := by exact_mod_cast (show k ≤ A by omega)
    have h1 := mul_le_mul_of_nonneg_left hbound (show (0 : ℚ) ≤ A by positivity)
    have h2 := mul_le_mul_of_nonneg_right hknq hnq
    have hd : (n : ℚ) * k ≤ (A : ℚ) * (n + k - common) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hd hcq]
  · unfold shortLength
    rw [max_eq_left (by omega : k - common ≤ 3), Nat.cast_ofNat]
    have hd : 6 ≤ A - common := by unfold k N at *; omega
    have hdq : (6 : ℚ) ≤ (A - common : ℕ) := by exact_mod_cast hd
    rw [Nat.cast_sub hca.le] at hdq
    have hAnq : (A : ℚ) ≤ 2 * k := by exact_mod_cast hAn
    have hnq : (0 : ℚ) ≤ n := by positivity
    have hkq : (0 : ℚ) ≤ k := by positivity
    have h1 := mul_le_mul_of_nonneg_right hAnq (show (0 : ℚ) ≤ n * 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hdq (show (0 : ℚ) ≤ n * k by positivity)
    change ((n : ℚ) - common) * 3 * A ≤ (n : ℚ) * k * ((A : ℚ) - common)
    calc
      _ ≤ (n : ℚ) * 3 * A := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num)) (by positivity)
      _ = (A : ℚ) * (n * 3) := by ring
      _ ≤ (2 * k : ℚ) * (n * 3) := h1
      _ = (n : ℚ) * k * 6 := by ring
      _ ≤ _ := h2

private theorem affine_scaled {L K m b : ℚ} (hLK : L ≤ K) (hb : b ≤ 0) :
    K * (m * L + b) ≤ L * (m * K + b) := by
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hLK)]

private theorem cap_forms (s : Source) (hs : ShapeOK s) (L : ℕ) (hL : 3 ≤ L)
    (hJ : 2 * s.C + 1 ≤ s.J) :
    ((totalCap s L : ℚ) = 1 + ↑(exponent L) * ((s.B : ℚ) - 1)) ∧
    ((indexCap s L : ℚ) = ↑(exponent L) * ((s.J : ℚ) - 2) + L - 1) ∧
    ((topCap s L : ℚ) = ↑(exponent L) * ((s.C : ℚ) - 1) + L - 2) := by
  have hc := hs.top_pos
  have hj : 2 ≤ s.J := by omega
  have hb : 1 ≤ s.B := by have := hs.total_index; omega
  unfold totalCap indexCap
  rw [topCap_eq s L hL hJ hc]
  push_cast [Nat.cast_sub hb, Nat.cast_sub hj, Nat.cast_sub (Nat.one_le_of_lt hc),
    Nat.cast_sub (by omega : 1 ≤ exponent L * (s.J - 2) + L),
    Nat.cast_sub (by omega : 2 ≤ exponent L * (s.C - 1) + L)]
  simp

private theorem expo_big {L : ℕ} (hL : 5 ≤ L) :
    (exponent L : ℚ) = 2 * (L : ℚ) - 7 := by
  unfold exponent
  rw [max_eq_left (by omega : L - 2 ≤ 2 * L - 7), Nat.cast_sub (by omega)]
  push_cast
  rfl

theorem volumeScale (s : Source) (hs : ShapeOK s) (L : ℕ) (hL : 3 ≤ L) (hK : L ≤ k)
    (hJ : 2 * s.C + 1 ≤ s.J) :
    (k : ℚ) * totalCap s L ≤ (L : ℚ) * totalCap s k ∧
    (k : ℚ) * volumeTotal s L ≤ (L : ℚ) * volumeTotal s k ∧
    (k : ℚ) * volumeIndex s L ≤ (L : ℚ) * volumeIndex s k ∧
    (k : ℚ) * volumeTop s L ≤ (L : ℚ) * volumeTop s k := by
  obtain ⟨ha, hd, he⟩ := cap_forms s hs L hL hJ
  obtain ⟨hA, hD, hE⟩ := cap_forms s hs k (by decide) hJ
  have hLq : (3 : ℚ) ≤ L := by exact_mod_cast hL
  have hKq : (L : ℚ) ≤ k := by exact_mod_cast hK
  have hBq : (2 : ℚ) ≤ s.B := by
    exact_mod_cast (show 2 ≤ s.B by have := hs.total_index; have := hs.index_top; have := hs.top_pos; omega)
  have hCq : (1 : ℚ) ≤ s.C := by exact_mod_cast hs.top_pos
  have hBJq : (s.J : ℚ) ≤ s.B := by exact_mod_cast hs.total_index
  have hJCq : (2 : ℚ) * s.C + 1 ≤ s.J := by exact_mod_cast hJ
  have hcastK : (exponent k : ℚ) = 2*(k : ℚ)-7 := expo_big (by decide)
  have hto : exponent L + (k-L) ≤ exponent k := by
    unfold exponent
    change max (2*L-7) (L-2) + (131072-L) ≤ max (2*131072-7) (131072-2)
    change L ≤ 131072 at hK
    omega
  have htoQ := (show (↑(exponent L) : ℚ) + ↑(k-L) ≤ ↑(exponent k) by exact_mod_cast hto)
  rw [Nat.cast_sub hK] at htoQ
  have hmonoT : (exponent L : ℚ) ≤ exponent k := by linarith
  have hDminus : (indexCap s L : ℚ) - topCap s L ≤ (indexCap s k : ℚ) - topCap s k := by
    rw [hd, he, hD, hE]
    have hh := mul_le_mul_of_nonneg_right hmonoT
      (show (0 : ℚ) ≤ (s.J : ℚ)-s.C-1 by linarith)
    nlinarith only [hh]
  have hDif : 2*(totalCap s L : ℚ)-2*indexCap s L+topCap s L ≤
      2*(totalCap s k : ℚ)-2*indexCap s k+topCap s k := by
    rw [ha, hd, he, hA, hD, hE]
    let slope : ℚ := 2*(s.B : ℚ)-2*s.J+s.C+1
    have hnon : 0 ≤ slope-1 := by dsimp [slope]; linarith
    have hh := mul_le_mul_of_nonneg_right hmonoT hnon
    dsimp [slope] at hh
    nlinarith only [hh, htoQ]
  have hLow : (indexCap s L : ℚ)-2*topCap s L ≤
      (indexCap s k : ℚ)-2*topCap s k := by
    rw [hd, he, hD, hE]
    have hh := mul_le_mul_of_nonneg_right hmonoT
      (show (0 : ℚ) ≤ (s.J : ℚ)-2*s.C-1 by linarith)
    nlinarith only [hh, htoQ]
  have hlin : (k : ℚ) * totalCap s L ≤ (L : ℚ) * totalCap s k ∧
      (k : ℚ) * topCap s L ≤ (L : ℚ) * topCap s k ∧
      (k : ℚ) * (2*totalCap s L-indexCap s L : ℚ) ≤
        (L : ℚ) * (2*totalCap s k-indexCap s k : ℚ) := by
    rw [ha, hA, hd, hD, he, hE, hcastK]
    by_cases hbig : 5 ≤ L
    · rw [expo_big hbig]
      have h1 := affine_scaled (m := 2*((s.B : ℚ)-1)) hKq (show (1-7*((s.B : ℚ)-1)) ≤ 0 by
        have hb : (2 : ℚ) ≤ s.B := by exact_mod_cast
          (show 2 ≤ s.B by have := hs.index_top; have := hs.top_pos; have := hs.total_index; omega)
        linarith)
      have h2 := affine_scaled (m := 2*((s.C : ℚ)-1)+1) hKq (show (-2-7*((s.C : ℚ)-1)) ≤ 0 by linarith)
      have h3 := affine_scaled (m := 2*(2*(s.B : ℚ)-s.J)-1) hKq (show (3-7*(2*(s.B : ℚ)-s.J)) ≤ 0 by linarith)
      exact ⟨by nlinarith only [h1],
        by nlinarith only [h2],
        by nlinarith only [h3]⟩
    · have hcase : L = 3 ∨ L = 4 := by omega
      rcases hcase with rfl | rfl
      all_goals norm_num [exponent, k]; constructor
      all_goals try constructor
      all_goals nlinarith only [hBq, hCq, hBJq]
  refine ⟨hlin.1, ?_, ?_, ?_⟩
  · unfold volumeTotal
    have hkpos : (0 : ℚ) ≤ k := by positivity
    have hlpos : (0 : ℚ) ≤ L := by positivity
    have hnon : (0 : ℚ) ≤ (indexCap s L : ℚ)-topCap s L := by
      have hh := twice_topCap_le s L
      exact sub_nonneg.mpr (by exact_mod_cast (show topCap s L ≤ indexCap s L by omega))
    have hh := mul_le_mul hlin.2.1 hDminus hnon
      (show (0 : ℚ) ≤ (L : ℚ)*topCap s k by positivity)
    nlinarith only [hh]
  · unfold volumeIndex
    have hn : (0 : ℚ) ≤ 2*(totalCap s L : ℚ)-2*indexCap s L+topCap s L := by
      have hdQ : (indexCap s L : ℚ) ≤ totalCap s L := by exact_mod_cast indexCap_le_totalCap s hs L hL
      have heQ : (0 : ℚ) ≤ topCap s L := by positivity
      linarith
    have hh := mul_le_mul hlin.2.1 hDif hn
      (show (0 : ℚ) ≤ (L : ℚ)*topCap s k by positivity)
    simpa only [mul_assoc] using hh
  · unfold volumeTop
    have hn : (0 : ℚ) ≤ (indexCap s L : ℚ)-2*topCap s L := by
      exact sub_nonneg.mpr (by exact_mod_cast twice_topCap_le s L)
    have hkP : (0 : ℚ) ≤ 2*(totalCap s k : ℚ)-indexCap s k := by
      have hdQ : (indexCap s k : ℚ) ≤ totalCap s k := by exact_mod_cast indexCap_le_totalCap s hs k (by decide)
      have haQ : (0 : ℚ) ≤ totalCap s k := by positivity
      linarith
    have hh := mul_le_mul hlin.2.2 hLow hn
      (mul_nonneg (by positivity : (0 : ℚ) ≤ L) hkP)
    nlinarith only [hh]

end StructuralList

end Merged_StructuralListArithmetic

-- merged module StructuralListPrice
section Merged_StructuralListPrice

set_option Elab.async false
set_option maxRecDepth 6000

namespace StructuralList

open CJ0 CJ0_4 MvPolynomial
open scoped BigOperators
open CJ0_4 (chart_degree surfaceBound)

noncomputable section

def bandVolume (s : Source) (L b j c : ℕ) : ℚ :=
  volumeTotal s L * b + volumeIndex s L * j + volumeTop s L * c

def slicePrice (A : ℕ) (s : Source) (L b j c : ℕ) : ℚ :=
  curveFactor A * bandVolume s L b j c + (totalCap s L : ℚ) * b

theorem volume_nonneg (s : Source) (hs : ShapeOK s) (L : ℕ) (hL : 3 ≤ L) :
    0 ≤ volumeTotal s L ∧ 0 ≤ volumeIndex s L ∧ 0 ≤ volumeTop s L := by
  have hd : (indexCap s L : ℚ) ≤ totalCap s L := by exact_mod_cast indexCap_le_totalCap s hs L hL
  have he : 2 * (topCap s L : ℚ) ≤ indexCap s L := by exact_mod_cast twice_topCap_le s L
  have ha : 0 ≤ (totalCap s L : ℚ) := Nat.cast_nonneg _
  have ht : 0 ≤ (topCap s L : ℚ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · unfold volumeTotal
    exact mul_nonneg (by positivity) (by linarith)
  · unfold volumeIndex
    exact mul_nonneg ht (by linarith)
  · unfold volumeTop
    exact mul_nonneg (by linarith) (by linarith)

theorem volumeDegree (s : Source) (hs : ShapeOK s) (L : ℕ) (hL : 3 ≤ L)
    (T : Chart 2) (hT : ChartOK T) (hb : ShortBand s L T) :
    affineDegree T.ideal ≤ bandVolume s L T.equation.totalDegree
      (T.equation.weightedTotalDegree Fin.val) (T.equation.degreeOf (Fin.last 2)) := by
  simpa only [surfaceBound, bandVolume, volumeTotal, volumeIndex, volumeTop] using
    (chart_degree CJ0_4_1.proof CJ0_4_2.proof T hT (CJ0_4.image_geometry T hT).2
      (totalCap s L) (indexCap s L) (topCap s L) (indexCap_le_totalCap s hs L hL)
      (twice_topCap_le s L) (CJ0_4.mem_bandSpace.mpr hb.denominator)
      (fun i => CJ0_4.mem_bandSpace.mpr (hb.numerator i)))

theorem weighted_price (A common : ℕ) (s : Source) (hs : ShapeOK s)
    (hJ : 2 * s.C + 1 ≤ s.J) (hA : k + 5 ≤ A) (hAn : A ≤ n) (hc : common ≤ N)
    (b j c : ℕ) :
    incidenceFactor A common * slicePrice A s (shortLength common) b j c ≤
      baseFactor A * slicePrice A s k b j c := by
  let L := shortLength common
  have hL : 3 ≤ L := le_max_left ..
  have hK : L ≤ k := max_le (by decide) (Nat.sub_le ..)
  obtain ⟨ha, hu, hv, hw⟩ := volumeScale s hs L hL hK hJ
  have hscl : (k : ℚ) * slicePrice A s L b j c ≤ (L : ℚ) * slicePrice A s k b j c := by
    have hui := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg b)
    have hvi := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg j)
    have hwi := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg c)
    have hai := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg b)
    have hcurve : 0 ≤ curveFactor A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hvol := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hui hvi) hwi) hcurve
    unfold slicePrice bandVolume
    nlinarith only [hvol, hai]
  have hp : 0 ≤ slicePrice A s k b j c := by
    obtain ⟨hu, hv, hw⟩ := volume_nonneg s hs k (by decide)
    have hcurve : 0 ≤ curveFactor A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    unfold slicePrice bandVolume
    positivity
  have h := mul_le_mul_of_nonneg_left hscl (show 0 ≤ incidenceFactor A common by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h' := mul_le_mul_of_nonneg_right (incidenceLength A common hA hAn hc) hp
  have h'' : (k : ℚ) * (incidenceFactor A common * slicePrice A s L b j c) ≤
      (k : ℚ) * (baseFactor A * slicePrice A s k b j c) := by
    nlinarith only [h, h']
  exact le_of_mul_le_mul_left h'' (by positivity)

theorem volume_full (s : Source) (hs : ShapeOK s) : bandVolume s k s.B s.J s.C = R₂ s := by
  have hda : D s ≤ a₀ s := indexCap_le_totalCap s hs k (by decide)
  have hde : 2 * e s ≤ D s := twice_topCap_le s k
  have hD' : D s ≤ 2*a₀ s := by omega
  have hJ' : s.J ≤ 2*s.B := by have := hs.total_index; omega
  have he' : e s ≤ D s := by omega
  have hC' : 2*s.C*e s ≤ s.C*D s + e s*s.J := by
    calc
      _ = s.C * (2*e s) := by ring
      _ ≤ s.C*D s := Nat.mul_le_mul_left _ hde
      _ ≤ _ := Nat.le_add_right _ _
  unfold bandVolume volumeTotal volumeIndex volumeTop
  rw [show totalCap s k = a₀ s by rfl, show indexCap s k = D s by rfl, show topCap s k = e s by rfl]
  dsimp [R₂]
  push_cast [Nat.cast_sub hD', Nat.cast_sub hJ', Nat.cast_sub he', Nat.cast_sub hC']
  ring

end

end StructuralList

end Merged_StructuralListPrice

set_option Elab.async false

-- merged module StructuralListIncidence
section Merged_StructuralListIncidence

set_option Elab.async false

namespace StructuralList

open CJ0 Finset Polynomial
open K1_14_6 (occupancy)

noncomputable section

/-- Positions at which every polynomial in the finite family agrees with the word. -/
def commonSites (w : Node → K) (T : Finset (Polynomial K)) : Finset Node :=
  univ.filter fun i => ∀ f ∈ T, f.eval (node i) = w i

theorem mem_commonSites {w : Node → K} {T : Finset (Polynomial K)} {i : Node} :
    i ∈ commonSites w T ↔ ∀ f ∈ T, f.eval (node i) = w i := by
  simp [commonSites]

theorem commonSites_card_le {A w} {T : Finset (Polynomial K)}
    (hT : (T : Set (Polynomial K)) ⊆ close A w) (hsize : 1 < T.card) :
    (commonSites w T).card ≤ N := by
  obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.mp hsize
  have hdeg {P : (Polynomial K)} (hP : P ∈ T) : P.natDegree ≤ N := by
    by_cases hz : P = 0
    · simp [hz, N]
    · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hz).2 (hT hP).1)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node node.injective (f - g)
    (sub_ne_zero.mpr hfg) _ ?_).trans
      ((natDegree_sub_le _ _).trans (max_le (hdeg hf) (hdeg hg)))
  intro i hi
  change (f-g).eval (node i) = 0
  rw [eval_sub, mem_commonSites.mp hi f hf, mem_commonSites.mp hi g hg, sub_self]

theorem firstMoment {A w} {T : Finset (Polynomial K)}
    (hT : (T : Set (Polynomial K)) ⊆ close A w) (hS : (commonSites w T).card ≤ A)
    (cap : ℚ) (hcap : ∀ i ∉ commonSites w T,
      ((T.filter fun f => f.eval (node i) = w i).card : ℚ) ≤ cap) :
    ((A - (commonSites w T).card : ℕ) : ℚ) * T.card ≤
      ((n - (commonSites w T).card : ℕ) : ℚ) * cap := by
  classical
  let S := commonSites w T
  let candidates := (univ : Finset Node) \ S
  let hits := fun f : (Polynomial K) => univ.filter fun i : Node => f.eval (node i) = w i
  let occ := fun i : Node => (T.filter fun f => f.eval (node i) = w i).card
  have hcard : candidates.card = n - S.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ProximityPrize.Benchmark.IRSProfile.card_index]
  have hnew (f : (Polynomial K)) (hf : f ∈ T) : A - S.card ≤ (hits f \ S).card := by
    have hsub : S ⊆ hits f := fun i hi => mem_filter.mpr ⟨mem_univ _, mem_commonSites.mp hi f hf⟩
    exact (Nat.sub_le_sub_right (hT hf).2 _).trans_eq (card_sdiff_of_subset hsub).symm
  have hsum : ∑ i ∈ candidates, occ i = ∑ f ∈ T, (hits f \ S).card := by
    simp only [occ, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_boole, Nat.cast_id]
    have eqSet : (candidates.filter fun i => f.eval (node i) = w i) = hits f \ S := by
      ext i
      simp [candidates, hits, and_comm]
    rw [eqSet]
  have lower : T.card * (A - S.card) ≤ ∑ i ∈ candidates, occ i := by
    rw [hsum]
    calc
      _ = ∑ f ∈ T, (A - S.card) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hnew
  have hlower : (T.card : ℚ) * (A - S.card : ℕ) ≤ ∑ i ∈ candidates, (occ i : ℚ) := by
    exact_mod_cast lower
  calc
    _ = (T.card : ℚ) * (A - S.card : ℕ) := mul_comm _ _
    _ ≤ _ := hlower
    _ ≤ ∑ i ∈ candidates, cap := sum_le_sum fun i hi => hcap i (mem_sdiff.mp hi).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]

end

end StructuralList

end Merged_StructuralListIncidence

-- merged module StructuralListMain
section Merged_StructuralListMain

-- merged module ScalarCutCapacity
section Merged_ScalarCutCapacity
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace ScalarCutCapacity
noncomputable section
open CJ0 CJ0_4 MvPolynomial Finset
open scoped BigOperators Polynomial
open CJ0 (valueCut valueCut_eval valueCut_degree curve_capacity)
open CJ0_4 (openEval openEval_localize openEval_chartMap)
open K1_14_6 (curve_degree_nat)
private def pullback (T : Chart 2) (x a : K) : InitialRing 2 :=
  (∑ j : Fin k, C (embed x ^ j.val) * T.numerator j) - C (embed a) * T.denominator
private theorem pullback_degree (T : Chart 2) (x a : K) (b : ℕ)
    (hd : T.denominator.totalDegree ≤ b) (hn : ∀ j, (T.numerator j).totalDegree ≤ b) :
    (pullback T x a).totalDegree ≤ b := by
  apply (totalDegree_sub _ _).trans
  refine max_le (totalDegree_finsetSum_le ?_) ?_
  · intro j _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hn j)
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hd)
private theorem eval_pullback (T : Chart 2) (x a : K) (y : Fin 3 → Geo)
    (hd : eval y T.denominator ≠ 0) :
    eval y (pullback T x a) = eval (T.output y) (valueCut x a) * eval y T.denominator := by
  simp only [pullback, valueCut, map_sub, map_sum, map_mul, eval_C, eval_X, Chart.output]
  rw [sub_mul, sum_mul]
  refine congrArg₂ (· - ·) (sum_congr rfl ?_) rfl
  intro j _
  rw [mul_assoc, div_mul_cancel₀ _ hd]
private def componentImage (T : Chart 2) (Q : Ideal (InitialRing 2)) : Set (Fin k → Geo) :=
  T.output '' {y | y ∈ zeroLocus Geo Q ∧ eval y T.denominator ≠ 0}
private theorem belongs_chart (T : Chart 2) {Q : Ideal (InitialRing 2)}
    (hle : sourceIdeal T ≤ Q) {y : Fin 3 → Geo}
    (hy : y ∈ zeroLocus Geo Q) (hd : eval y T.denominator ≠ 0) : y ∈ T.locus :=
  ⟨hy _ (hle (Ideal.mem_span_singleton_self T.equation)), hd⟩
private theorem clear_at_chart (T : Chart 2) (P : CoeffRing) :
    ∃ R : InitialRing 2, ∃ m : ℕ, ∀ y ∈ T.locus,
      eval y R = eval (T.output y) P * eval y T.denominator ^ m := by
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj
    (Ideal.Quotient.mk (sourceIdeal T) T.denominator) (chartMap T P)
  obtain ⟨R, rfl⟩ := Ideal.Quotient.mk_surjective a
  change chartMap T P * localize T T.denominator ^ m = localize T R at ha
  refine ⟨R, m, fun y hy => ?_⟩
  have hh := congrArg (openEval hy) ha
  rw [map_mul, map_pow, openEval_chartMap hy, openEval_localize hy, openEval_localize hy] at hh
  exact hh.symm
private theorem component_image_prime (T : Chart 2) (Q : Ideal (InitialRing 2))
    (hQ : Q.IsPrime) (hle : sourceIdeal T ≤ Q) (hD : T.denominator ∉ Q) :
    (vanishingIdeal Geo (componentImage T Q)).IsPrime := by
  let _ := hQ
  have hrad := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := Geo) Q
  have hpoint : ∃ y ∈ zeroLocus Geo Q, eval y T.denominator ≠ 0 := by
    by_contra! h
    apply hD
    rw [← hrad]
    exact h
  apply Ideal.isPrime_iff.mpr
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨y,hy,hdy⟩ := hpoint
    have hone : (1 : CoeffRing) ∈ vanishingIdeal Geo (componentImage T Q) := by rw [h]; trivial
    have hh := hone _ ⟨y, ⟨hy,hdy⟩, rfl⟩
    exact one_ne_zero (by simpa only [map_one] using hh)
  · intro P₁ P₂ hmul
    obtain ⟨R₁,m₁,h₁⟩ := clear_at_chart T P₁
    obtain ⟨R₂,m₂,h₂⟩ := clear_at_chart T P₂
    have hRs : T.denominator * (R₁ * R₂) ∈ Q := by
      rw [← hrad]
      intro y hy
      change eval y (T.denominator * (R₁ * R₂)) = 0
      by_cases hdy : eval y T.denominator = 0
      · rw [map_mul, hdy, zero_mul]
      · have hchart := belongs_chart T hle hy hdy
        have hh : eval (T.output y) (P₁ * P₂) = 0 :=
          hmul _ ⟨y, ⟨hy,hdy⟩, rfl⟩
        rw [map_mul] at hh
        rw [map_mul, map_mul, h₁ y hchart, h₂ y hchart]
        calc
          _ = (eval (T.output y) P₁ * eval (T.output y) P₂) *
              (eval y T.denominator * eval y T.denominator ^ m₁ * eval y T.denominator ^ m₂) := by ring
          _ = 0 := by rw [hh, zero_mul]
    have hor := hQ.mem_or_mem ((hQ.mem_or_mem hRs).resolve_left hD)
    have conclude {P : CoeffRing} {R : InitialRing 2} {m : ℕ}
        (hr : R ∈ Q) (he : ∀ y ∈ T.locus,
          eval y R = eval (T.output y) P * eval y T.denominator ^ m) :
        P ∈ vanishingIdeal Geo (componentImage T Q) := by
      rintro _ ⟨y, ⟨hy,hdy⟩, rfl⟩
      have hval : eval y R = 0 := hy R hr
      exact (mul_eq_zero.mp ((he y (belongs_chart T hle hy hdy)).symm.trans hval)).resolve_right
        (pow_ne_zero _ hdy)
    exact hor.imp (fun hr => conclude hr h₁) (fun hr => conclude hr h₂)
private theorem component_target (T : Chart 2) (x a : K)
    {Q : Ideal (InitialRing 2)} (hQ : Q.IsPrime) (hle : sourceIdeal T ≤ Q)
    (hD : T.denominator ∉ Q) (hcut : pullback T x a ∈ Q) :
    ∃ P ∈ (T.ideal ⊔ Ideal.span {valueCut x a}).minimalPrimesFinset,
      componentImage T Q ⊆ zeroLocus Geo P := by
  let J := vanishingIdeal Geo (componentImage T Q)
  let _ : J.IsPrime := component_image_prime T Q hQ hle hD
  have hT : T.ideal ≤ J := by
    intro q hq
    rintro _ ⟨y,⟨hy,hdy⟩,rfl⟩
    exact hq _ ⟨y, belongs_chart T hle hy hdy, rfl⟩
  have hC : valueCut x a ∈ J := by
    rintro _ ⟨y,⟨hy,hdy⟩,rfl⟩
    have he : eval y (pullback T x a) = 0 := hy _ hcut
    exact (mul_eq_zero.mp ((eval_pullback T x a y hdy).symm.trans he)).resolve_right hdy
  obtain ⟨P,hP,hPJ⟩ := Ideal.exists_minimalPrimes_le
    (sup_le hT ((Ideal.span_singleton_le_iff_mem J).mpr hC))
  exact ⟨P,Ideal.mem_minimalPrimesFinset.mpr hP,fun y hy q hq => hPJ hq _ hy⟩
theorem cutCap {A w} {V : Finset (Polynomial K)} (T : Chart 2) (hT : ChartOK T)
    (hA : AgreementOK A) (hV : (V : Set (Polynomial K)) ⊆ close A w)
    (hcover : ∀ f∈V, coeffPoint f ∈ T.imageSet)
    (i : Node) (hmiss : ∃ f∈V, f.eval (node i) ≠ w i)
    (a : ℕ) (hden : T.denominator.totalDegree ≤ a) (hnum : ∀ j, (T.numerator j).totalDegree ≤ a) :
    (gap A : ℚ) * (V.filter (fun f => f.eval (node i) = w i)).card ≤
      (errors A : ℚ) * affineDegree T.ideal + (gap A : ℚ) * (a * T.equation.totalDegree : ℕ) := by
  classical
  let x := node i
  let b := w i
  let c := valueCut x b
  let r := pullback T x b
  let J := sourceIdeal T ⊔ Ideal.span {r}
  let D := T.ideal ⊔ Ideal.span {c}
  let src := J.retainedMinimalPrimes T.denominator
  let Vhit := V.filter fun f => f.eval x = b
  have hp : (sourceIdeal T).IsPrime :=
    (Ideal.span_singleton_prime hT.irreducible.ne_zero).mpr hT.irreducible.prime
  let _ := hp
  obtain ⟨hprime,hdim⟩ := image_geometry T hT
  let _ := hprime
  have hsrcDim : (affineHilbertPolynomial (sourceIdeal T)).natDegree = 2 := by
    have h := natDegree_affineHilbertPolynomial_span_singleton_add_one
      hT.irreducible.ne_zero hp.ne_top
    rw [Nat.card_fin] at h
    exact Nat.add_right_cancel h
  obtain ⟨f,hf,hmiss⟩ := hmiss
  obtain ⟨y,hy,hyf⟩ := hcover f hf
  have hcNe : eval (T.output y) c ≠ 0 := by
    rw [hyf]
    exact fun h => hmiss ((valueCut_eval (hV hf).1 x b).mp h)
  have hc : c ∉ T.ideal := fun hm => hcNe (hm _ ⟨y,hy,rfl⟩)
  have hr : r ∉ sourceIdeal T := by
    intro hh
    have hpt : y ∈ zeroLocus Geo (sourceIdeal T) := by
      apply mem_zeroLocus_iff_le_ker_aeval.mpr
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact RingHom.mem_ker.mpr hy.1
    have he : eval y r = 0 := hpt _ hh
    rw [eval_pullback T x b y hy.2] at he
    exact mul_ne_zero hcNe hy.2 he
  have srcDegree : (src.card : ℚ) ≤ (a * T.equation.totalDegree : ℕ) := by
    have hs := principalCut_sum_affineDegree_minimalPrimes_le hr (pullback_degree T x b a hden hnum)
    rw [show affineDegree (sourceIdeal T) = (T.equation.totalDegree : ℚ) from
      affineDegree_span_singleton hT.irreducible.ne_zero] at hs
    rw [Nat.cast_mul]
    calc
      _ = ∑ Q ∈ src, (1 : ℚ) := by simp
      _ ≤ ∑ Q ∈ src, affineDegree Q := by
        apply sum_le_sum
        intro Q hQ
        have hmin := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
        have hq := principalCut_natDegree_affineHilbertPolynomial_add_one hr hmin
        obtain ⟨n,hn,he⟩ := curve_degree_nat Q hmin.isPrime (by omega)
        rw [he]
        exact_mod_cast hn
      _ ≤ ∑ Q ∈ J.minimalPrimesFinset, affineDegree Q :=
        sum_le_sum_of_subset_of_nonneg (Ideal.retainedMinimalPrimes_subset _ _)
          (fun Q _ _ => affineDegree_nonneg Q)
      _ ≤ _ := hs
  have hcomp (Q : Ideal (InitialRing 2)) (hQ : Q ∈ src) :
      ∃ P ∈ D.minimalPrimesFinset, componentImage T Q ⊆ zeroLocus Geo P := by
    obtain ⟨hmin,hdenQ⟩ := Ideal.mem_retainedMinimalPrimes.mp hQ
    exact component_target T x b hmin.isPrime (le_sup_left.trans hmin.le) hdenQ
      (hmin.le ((show Ideal.span {r} ≤ J from le_sup_right) (Ideal.mem_span_singleton_self r)))
  let pick (Q : Ideal (InitialRing 2)) : Ideal CoeffRing :=
    if hQ : Q ∈ src then (hcomp Q hQ).choose else ⊤
  have picked (Q : Ideal (InitialRing 2)) (hQ : Q ∈ src) :
      pick Q ∈ D.minimalPrimesFinset ∧ componentImage T Q ⊆ zeroLocus Geo (pick Q) := by
    dsimp only [pick]
    rw [dite_eq_left hQ]
    exact (hcomp Q hQ).choose_spec
  let Ps := src.image pick
  have hPs : Ps ⊆ D.minimalPrimesFinset := by
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hP
    exact (picked Q hQ).1
  let part (P : Ideal CoeffRing) := Vhit.filter fun f => coeffPoint f ∈ zeroLocus Geo P
  have hpart : Vhit ⊆ Ps.biUnion part := by
    intro f hf
    obtain ⟨hfV,hfb⟩ := mem_filter.mp hf
    obtain ⟨z,hz,hzf⟩ := hcover f hfV
    have hzEq : eval z r = 0 := by
      have hv : eval (coeffPoint f) (valueCut x b) = 0 := (valueCut_eval (hV hfV).1 x b).mpr hfb
      rw [eval_pullback T x b z hz.2, hzf, hv, zero_mul]
    have hzJ : z ∈ zeroLocus Geo J := by
      apply mem_zeroLocus_sup_span_singleton_iff.mpr
      refine ⟨?_, hzEq⟩
      apply mem_zeroLocus_iff_le_ker_aeval.mpr
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      exact RingHom.mem_ker.mpr hz.1
    obtain ⟨Q,hQ,hzQ⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus J T.denominator z hzJ hz.2
    refine mem_biUnion.mpr ⟨pick Q, mem_image.mpr ⟨Q,hQ,rfl⟩, mem_filter.mpr ⟨hf, ?_⟩⟩
    apply (picked Q hQ).2
    exact ⟨z,⟨hzQ,hz.2⟩,hzf⟩
  have hone (P : Ideal CoeffRing) (hP : P ∈ Ps) :
      (gap A : ℚ) * (part P).card ≤ (errors A : ℚ) * affineDegree P + gap A := by
    have hmin := Ideal.mem_minimalPrimesFinset.mp (hPs hP)
    have hd := principalCut_natDegree_affineHilbertPolynomial_add_one hc hmin
    exact (curve_capacity (fun _ hf => hV (mem_filter.mp (mem_filter.mp hf).1).1) hA
      hmin.isPrime (by omega) (fun _ hf => (mem_filter.mp hf).2)).1
  have hsum : (Vhit.card : ℚ) ≤ ∑ P ∈ Ps, ((part P).card : ℚ) := by
    exact_mod_cast ((card_le_card hpart).trans card_biUnion_le)
  have hpdeg : (∑ P ∈ Ps, affineDegree P) ≤ affineDegree T.ideal := by
    apply (sum_le_sum_of_subset_of_nonneg hPs (fun P _ _ => affineDegree_nonneg P)).trans
    simpa only [D, Nat.cast_one, one_mul] using
      principalCut_sum_affineDegree_minimalPrimes_le hc (valueCut_degree x b)
  have hcard : (Ps.card : ℚ) ≤ (a * T.equation.totalDegree : ℕ) :=
    (Nat.cast_le.mpr card_image_le).trans srcDegree
  calc
    _ ≤ (gap A : ℚ) * ∑ P ∈ Ps, ((part P).card : ℚ) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = ∑ P ∈ Ps, (gap A : ℚ) * (part P).card := mul_sum ..
    _ ≤ _ := sum_le_sum hone
    _ = (errors A : ℚ) * (∑ P ∈ Ps, affineDegree P) + (gap A : ℚ) * Ps.card := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (Ps.card : ℚ)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hpdeg (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _))
end
end ScalarCutCapacity

end Merged_ScalarCutCapacity

-- merged module StructuralListMain
section Merged_StructuralListMain

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace StructuralList

open CJ0 Polynomial PolynomialDifferential Finset
open scoped BigOperators

noncomputable section

/-- A shortened order-two chart using a prescribed set of common evaluations. -/
def ShortenChartClaim : Prop :=
  ∀ (s : Source) (_ : ShapeOK s) (G : CJ0_3.Equation) (_ : OrderTwo s G)
      (E : InitialRing 2) (_ : Irreducible E) (_ : E ∣ CJ0_3.initial G)
      (_ : ¬ E ∣ CJ0_3.initialSep G) (S : Finset Node) (_ : S.card + 3 ≤ k) (w : Node → K),
    ∃ T : Chart 2, ChartOK T ∧ T.equation = E ∧ ShortBand s (k-S.card) T ∧
      ∀ f : (Polynomial K), f.degree < k → differentialSpecialization G f = 0 →
        MvPolynomial.eval (CJ0_3.nativeJet f) E = 0 →
        MvPolynomial.eval (CJ0_3.nativeJet f) (CJ0_3.initialSep G) ≠ 0 →
        (∀ i∈S, f.eval (node i)=w i) → coeffPoint f ∈ T.imageSet

private theorem factorPrice (shorten : ShortenChartClaim)
    {A w s} (hA : AgreementOK A) (hA₅ : k + 5 ≤ A) (hs : ShapeOK s)
    (hJ : 2 * s.C + 1 ≤ s.J) {G : CJ0_3.Equation} (hG : OrderTwo s G)
    {E : InitialRing 2} (hE : Irreducible E) (hEdvd : E ∣ CJ0_3.initial G)
    (hreg : ¬ E ∣ CJ0_3.initialSep G) (V : Finset (Polynomial K))
    (hV : (V : Set (Polynomial K)) ⊆ close A w)
    (hroots : ∀ f∈V, differentialSpecialization G f = 0 ∧
      MvPolynomial.eval (CJ0_3.nativeJet f) E = 0 ∧
      MvPolynomial.eval (CJ0_3.nativeJet f) (CJ0_3.initialSep G) ≠ 0) :
    (V.card : ℚ) ≤ baseFactor A * slicePrice A s k E.totalDegree
      (E.weightedTotalDegree Fin.val) (E.degreeOf (Fin.last 2)) + 1 := by
  classical
  by_cases hv : 1 < V.card
  · let S := commonSites w V
    obtain ⟨S', hsubset, hcard⟩ := exists_subset_card_eq (min_le_left S.card (k-3))
    have hshort : S'.card + 3 ≤ k := by rw [hcard]; have := min_le_right S.card (k-3); unfold k at *; omega
    have hL : k - S'.card = shortLength S.card := by
      rw [hcard]; unfold shortLength k; omega
    obtain ⟨T, hT, heq, hband, hcovers⟩ := shorten s hs G hG E hE hEdvd hreg S' hshort w
    rw [hL] at hband
    have hcov (f : (Polynomial K)) (hf : f ∈ V) : coeffPoint f ∈ T.imageSet := by
      obtain ⟨h₁, h₂, h₃⟩ := hroots f hf
      exact hcovers f (hV hf).1 h₁ h₂ h₃ (fun i hi => mem_commonSites.mp (hsubset hi) f hf)
    have hc : S.card ≤ N := commonSites_card_le hV hv
    have hS : S.card < A := hc.trans_lt hA.gt_degree
    have hd : (0 : ℚ) < gap A := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hA.gt_degree)
    have hdegree := volumeDegree s hs (shortLength S.card) (le_max_left ..) T hT hband
    rw [heq] at hdegree
    let price := slicePrice A s (shortLength S.card) E.totalDegree
      (E.weightedTotalDegree Fin.val) (E.degreeOf (Fin.last 2))
    have hprice (i : Node) (hi : i ∉ S) : ((V.filter fun f => f.eval (node i) = w i).card : ℚ) ≤ price := by
      have hmiss : ∃ f∈V, f.eval (node i) ≠ w i := by
        simpa only [S, mem_commonSites, not_forall, exists_prop] using hi
      have cut := ScalarCutCapacity.cutCap T hT hA hV hcov i hmiss
        (totalCap s (shortLength S.card)) hband.denominator.1 (fun i => (hband.numerator i).1)
      rw [heq, Nat.cast_mul] at cut
      have price_mul : (gap A : ℚ) * price =
          (errors A : ℚ) * bandVolume s (shortLength S.card) E.totalDegree
            (E.weightedTotalDegree Fin.val) (E.degreeOf (Fin.last 2)) +
          (gap A : ℚ) * ((totalCap s (shortLength S.card) : ℚ) * E.totalDegree) := by
        dsimp only [price, slicePrice, curveFactor]
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
      apply le_of_mul_le_mul_left _ hd
      rw [price_mul]
      exact cut.trans (add_le_add (mul_le_mul_of_nonneg_left hdegree (Nat.cast_nonneg (errors A))) le_rfl)
    have hh := firstMoment hV hS.le price hprice
    have hu : (0 : ℚ) < (A - S.card : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS)
    have hpart : (V.card : ℚ) ≤ incidenceFactor A S.card * price := by
      rw [incidenceFactor, div_mul_eq_mul_div, le_div_iff₀ hu, mul_comm (V.card : ℚ)]
      exact hh
    exact hpart.trans ((weighted_price A S.card s hs hJ hA₅ hA.lt_length.le hc ..).trans
      (le_add_of_nonneg_right zero_le_one))
  · have hc : (V.card : ℚ) ≤ 1 := by exact_mod_cast (show V.card ≤ 1 by omega)
    have hp : 0 ≤ baseFactor A * slicePrice A s k E.totalDegree
        (E.weightedTotalDegree Fin.val) (E.degreeOf (Fin.last 2)) := by
      obtain ⟨ht, hi, hz⟩ := volume_nonneg s hs k (by decide)
      have hbf : 0 ≤ baseFactor A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcf : 0 ≤ curveFactor A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      unfold slicePrice bandVolume
      positivity
    exact hc.trans (le_add_of_nonneg_left hp)

private theorem regularPrice (shorten : ShortenChartClaim)
    {A w s Q} (hA : AgreementOK A) (hA₅ : k + 5 ≤ A) (hs : ShapeOK s)
    (hJ : 2 * s.C + 1 ≤ s.J) (hQ : OrderTwo s Q) (T : Finset (Polynomial K))
    (hT : (T : Set (Polynomial K)) ⊆ close A w) (hreg : ∀ f∈T, RegularRoot Q f) :
    (T.card : ℚ) ≤ surfacePrice A s + s.B := by
  classical
  obtain ⟨F⟩ := CJ0_3_1.proof Q hQ.1
  let root (i : Fin F.count) (f : (Polynomial K)) := differentialSpecialization (F.source i) f = 0 ∧
    MvPolynomial.eval (CJ0_3.nativeJet f) (F.equation i) = 0 ∧
    MvPolynomial.eval (CJ0_3.nativeJet f) (CJ0_3.initialSep (F.source i)) ≠ 0
  let part (i : Fin F.count) := T.filter (root i)
  have hc : T.card ≤ ∑ i, (part i).card := by
    apply (card_le_card (t := univ.biUnion part) ?_).trans card_biUnion_le
    intro f hf
    obtain ⟨i, hi⟩ := F.covers f (hreg f hf)
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hf, hi⟩⟩
  let b (i : Fin F.count) := (F.equation i).totalDegree
  let j (i : Fin F.count) := (F.equation i).weightedTotalDegree Fin.val
  let c (i : Fin F.count) := (F.equation i).degreeOf (Fin.last 2)
  have hp (i : Fin F.count) : ((part i).card : ℚ) ≤
      baseFactor A * slicePrice A s k (b i) (j i) (c i) + 1 :=
    factorPrice shorten hA hA₅ hs hJ (CJ0_3.orderTwo_of_dvd hQ (F.source_dvd i))
      (F.irreducible i) (F.component i) (F.regular i) (part i)
      (fun _ hf => hT (mem_filter.mp hf).1) (fun _ hf => (mem_filter.mp hf).2)
  obtain ⟨hb, hj, ht⟩ := CJ0_3.factor_weights hQ F
  have hn : F.count ≤ s.B := (CJ0_3.factor_count F).trans hb
  have hbq : (∑ i, (b i : ℚ)) ≤ s.B := by exact_mod_cast hb
  have hjq : (∑ i, (j i : ℚ)) ≤ s.J := by exact_mod_cast hj
  have hcq : (∑ i, (c i : ℚ)) ≤ s.C := by exact_mod_cast ht
  obtain ⟨hu, hv, hw⟩ := volume_nonneg s hs k (by decide)
  have hsum : (∑ i, bandVolume s k (b i) (j i) (c i)) ≤ R₂ s := by
    rw [← volume_full s hs]
    simp only [bandVolume, sum_add_distrib, ← mul_sum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbq hu)
      (mul_le_mul_of_nonneg_left hjq hv)) (mul_le_mul_of_nonneg_left hcq hw)
  have hprice : (∑ i, slicePrice A s k (b i) (j i) (c i)) ≤
      curveFactor A * R₂ s + (s.B : ℚ) * totalCap s k := by
    simp only [slicePrice, sum_add_distrib, ← mul_sum]
    rw [mul_comm (s.B : ℚ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_left hbq (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ i, ((part i).card : ℚ) := by exact_mod_cast hc
    _ ≤ ∑ i, (baseFactor A * slicePrice A s k (b i) (j i) (c i) + 1) := sum_le_sum fun i _ => hp i
    _ = baseFactor A * (∑ i, slicePrice A s k (b i) (j i) (c i)) + F.count := by
      simp only [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hprice (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (Nat.cast_le.mpr hn)

/-- Use the original rank certificate with proper value sections and shortened charts. -/
theorem scalar_list_of_shortening (shorten : ShortenChartClaim)
    (A : ℕ) (s : Source) (R : ℕ) (hA : AgreementOK A) (hA₅ : k+5 ≤ A)
    (hs : ShapeOK s) (hJ : 2*s.C+1 ≤ s.J) (hw : s.m ≤ s.m*A - N*s.B)
    (hsur : Surplus A s R) (hcert : RankCertificate A s R) : ScalarList A (tariff A s) := by
  classical
  intro w
  have horig : originRank A s ≤ R := by
    rcases hcert with h | ⟨cut, hcut, htail, hp⟩
    · exact h
    · exact (CJ0_1.proof A s cut hs hw hcut htail).trans hp
  have hr := (CJ0_2.proof A s hs hw w).trans (Nat.mul_le_mul_left n horig)
  have hdim := source_dimension A s hs hw
  unfold Surplus at hsur
  have hsmall : stackRank A s w < Fintype.card (ColumnIndex A s) := by omega
  obtain ⟨Q, hQ, hwt, hloc⟩ := interpolant hs hw w hsmall
  have hroot := specializes hwt hloc
  obtain ⟨Q₁, hQ₁, hremain₁⟩ := CJ0_5.proof s hs Q hQ
  obtain ⟨F₁, hF₁, hcover₁⟩ := CJ0_6.proof s hs Q₁ hQ₁
  obtain ⟨G, hG, hGdeg, hordinary⟩ := CJ0_8.proof s hs Q₁ hQ₁
  have hfin : (close A w).Finite :=
    ReedSolomon.closePolynomialSet_finite node w (show k ≤ A from hA.gt_degree)
  let T := hfin.toFinset
  have hall (f : (Polynomial K)) (hf : f ∈ T) : f ∈ close A w := hfin.mem_toFinset.mp hf
  let T₂ := T.filter (RegularRoot Q)
  let rest := T.filter fun f => ¬ RegularRoot Q f
  let T₁ := rest.filter (RegularRoot Q₁)
  let T₀ := rest.filter fun f => ¬ RegularRoot Q₁ f
  have h₂ (f) (hf : f ∈ T₂) := hall f (mem_filter.mp hf).1
  have hrest (f) (hf : f ∈ rest) := hall f (mem_filter.mp hf).1
  have h₁ (f) (hf : f ∈ T₁) := hrest f (mem_filter.mp hf).1
  have p₂ := regularPrice shorten hA hA₅ hs hJ hQ T₂
    (fun f hf => h₂ f hf) (fun _ hf => (mem_filter.mp hf).2)
  have hprice₁ := family_capacity (fun f hf => h₁ f hf) hA (Or.inl rfl) F₁ (CJ0_7.proof s hs F₁ hF₁)
    (fun f hf => hcover₁ f (h₁ f hf).1 (mem_filter.mp hf).2)
  have hd : (0 : ℚ) < gap A := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hA.gt_degree)
  have p₁ : (T₁.card : ℚ) ≤ curveFactor A * R₁ s + H s := by
    apply le_of_mul_le_mul_left _ hd
    unfold curveFactor
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
    simp only [one_mul] at hprice₁
    have hcount : (F₁.count : ℚ) ≤ H s := by exact_mod_cast hF₁.count
    exact hprice₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcount hd.le))
  have p₀ : T₀.card ≤ H s*(H s-1) := by
    refine (Polynomial.card_le_degree_of_subset_roots (p := G) ?_).trans hGdeg
    intro f hf
    obtain ⟨hr', hsing₁⟩ := mem_filter.mp (show f ∈ T₀ from hf)
    have hf' := hrest f hr'
    exact (Polynomial.mem_roots hG).mpr (hordinary f hf'.1
      (hremain₁ f hf'.1 (hroot f hf') (mem_filter.mp hr').2) hsing₁)
  have htail : ∀ h : ℕ, h+h*(h-1) = h^2 := by
    intro h
    cases h with
    | zero => rfl
    | succ h => rw [Nat.succ_sub_one]; ring
  have hp₀ : (H s : ℚ) + T₀.card ≤ (H s : ℚ)^2 := by
    exact_mod_cast (Nat.add_le_add_left p₀ (H s)).trans_eq (htail (H s))
  have hpart₂ : T₂.card + rest.card = T.card := card_filter_add_card_filter_not ..
  have hpart₁ : T₁.card + T₀.card = rest.card := card_filter_add_card_filter_not ..
  have hp : (T.card : ℚ) ≤ totalPrice A s := by
    rw [show T.card = T₂.card+T₁.card+T₀.card by omega, Nat.cast_add, Nat.cast_add]
    unfold totalPrice
    linarith only [p₂, p₁, hp₀]
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.cast_le.mp (hp.trans (Nat.le_ceil _))

end

end StructuralList


end Merged_StructuralListMain

end Merged_StructuralListMain

set_option Elab.async false

-- merged module ShortenChartJet
section Merged_ShortenChartJet

set_option Elab.async false
set_option maxRecDepth 5000
namespace ShortenChart
noncomputable section
open CJ0 CJ0_3 PolynomialDifferential MvPolynomial
open scoped BigOperators Polynomial
open CJ0_3 (eval_at_center)

section Affine

variable {R : Type*} [CommRing R]

/-- The first three coefficients of `g + l · u` in power-series coordinates. -/
def triangular (g l u : Fin 3 → R) : Fin 3 → R :=
  ![g 0 + l 0 * u 0,
    g 1 + l 1 * u 0 + l 0 * u 1,
    g 2 + l 2 * u 0 + l 1 * u 1 + l 0 * u 2]

theorem map_triangular {A : Type*} [CommRing A] (φ : R →+* A)
    (g l u : Fin 3 → R) (i : Fin 3) :
    φ (triangular g l u i) = triangular (φ ∘ g) (φ ∘ l) (φ ∘ u) i := by
  fin_cases i <;> simp [triangular]

def affineVars (g l : Fin 3 → R) : Fin 3 → MvPolynomial (Fin 3) R :=
  triangular (C ∘ g) (C ∘ l) MvPolynomial.X

def affineMap (g l : Fin 3 → R) : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (affineVars g l)

theorem eval_affine (g l u : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval u (affineMap g l P) = MvPolynomial.eval (triangular g l u) P := by
  change MvPolynomial.aeval u (MvPolynomial.aeval (affineVars g l) P) =
    MvPolynomial.aeval (triangular g l u) P
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i => MvPolynomial.aeval u (affineVars g l i)) = triangular g l u := by
    funext i
    simpa only [affineVars, MvPolynomial.aeval_eq_eval, Function.comp_def,
      MvPolynomial.eval_C, MvPolynomial.eval_X] using
      map_triangular (MvPolynomial.eval u) (C ∘ g) (C ∘ l) MvPolynomial.X i
  rw [he]

theorem map_affine {A : Type*} [CommRing A] (φ : R →+* A)
    (g l : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.map φ (affineMap g l P) = affineMap (φ ∘ g) (φ ∘ l) (MvPolynomial.map φ P) := by
  let F := (MvPolynomial.map φ).comp (affineMap g l).toRingHom
  let H := (affineMap (φ ∘ g) (φ ∘ l)).toRingHom.comp (MvPolynomial.map φ)
  have heq : F = H := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [F, H, affineMap, MvPolynomial.algebraMap_eq]
    · intro i
      simpa only [F, H, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        affineMap, aeval_X, affineVars, Function.comp_def, MvPolynomial.map_C, MvPolynomial.map_X] using
        map_triangular (MvPolynomial.map φ) (C ∘ g) (C ∘ l) MvPolynomial.X i
  exact DFunLike.congr_fun heq P

private theorem weight_sum (w : Fin 3 → ℕ) {P Q : MvPolynomial (Fin 3) R} {b : ℕ}
    (hp : P.weightedTotalDegree w ≤ b) (hq : Q.weightedTotalDegree w ≤ b) :
    (P + Q).weightedTotalDegree w ≤ b :=
  (show (P + Q).weightedTotalDegree w ≤ max (P.weightedTotalDegree w) (Q.weightedTotalDegree w)
    from AddMonoidAlgebra.supDegree_add_le).trans (max_le hp hq)

private theorem weight_C_mul (w : Fin 3 → ℕ) (a : R)
    {P : MvPolynomial (Fin 3) R} {b : ℕ} (hp : P.weightedTotalDegree w ≤ b) :
    (C a * P).weightedTotalDegree w ≤ b :=
  (weightedTotalDegree_mul_le _ _ _).trans (by simpa only [weightedTotalDegree_C, zero_add] using hp)

private theorem weight_X [Nontrivial R] (w : Fin 3 → ℕ) (i : Fin 3) :
    (MvPolynomial.X i : MvPolynomial (Fin 3) R).weightedTotalDegree w = w i := by
  classical
  rw [show MvPolynomial.X i = (monomial (Finsupp.single i 1) 1 : MvPolynomial (Fin 3) R) from rfl]
  simp [weightedTotalDegree_monomial, Finsupp.weight_single]

private theorem triangular_weight (w : Fin 3 → ℕ) (hw : Monotone w) (g l : Fin 3 → R)
    (u : Fin 3 → MvPolynomial (Fin 3) R) (hu : ∀ i, (u i).weightedTotalDegree w ≤ w i)
    (i : Fin 3) :
    (triangular (C ∘ g) (C ∘ l) u i).weightedTotalDegree w ≤ w i := by
  have hC (a : R) (b : ℕ) : (C a : MvPolynomial (Fin 3) R).weightedTotalDegree w ≤ b := by simp
  have hu' (i j : Fin 3) (h : i ≤ j) : (u i).weightedTotalDegree w ≤ w j := (hu i).trans (hw h)
  fin_cases i
  · exact weight_sum w (hC _ _) (weight_C_mul w _ (hu 0))
  · exact weight_sum w (weight_sum w (hC _ _) (weight_C_mul w _ (hu' 0 1 (by decide))))
      (weight_C_mul w _ (hu 1))
  · exact weight_sum w
      (weight_sum w (weight_sum w (hC _ _) (weight_C_mul w _ (hu' 0 2 (by decide))))
        (weight_C_mul w _ (hu' 1 2 (by decide))))
      (weight_C_mul w _ (hu 2))

theorem affine_weight [Nontrivial R] (w : Fin 3 → ℕ) (hw : Monotone w)
    (g l : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    (affineMap g l P).weightedTotalDegree w ≤ P.weightedTotalDegree w :=
  weightedTotalDegree_aeval_le_of_le w w _ _ <|
    triangular_weight w hw g l MvPolynomial.X (fun i => (weight_X (R := R) w i).le)

private theorem pderiv_affineVar (g l : Fin 3 → R) (i : Fin 3) :
    pderiv (Fin.last 2) (affineMap g l (MvPolynomial.X i)) =
      C (l 0) * affineMap g l (pderiv (Fin.last 2) (MvPolynomial.X i)) := by
  change pderiv (Fin.last 2) (MvPolynomial.aeval (affineVars g l) (MvPolynomial.X i)) = _
  rw [MvPolynomial.aeval_X]
  fin_cases i <;> simp [affineVars, triangular, affineMap, pderiv_X,
    show Fin.last 2 = (2 : Fin 3) from rfl]

theorem pderiv_affine (g l : Fin 3 → R) (P : MvPolynomial (Fin 3) R) :
    pderiv (Fin.last 2) (affineMap g l P) = C (l 0) * affineMap g l (pderiv (Fin.last 2) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [affineMap, MvPolynomial.algebraMap_eq]
  | add P Q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X P i ih =>
    rw [map_mul, pderiv_mul, ih, pderiv_affineVar, pderiv_mul, map_add, map_mul, map_mul]
    ring

end Affine

section Inverse
variable {F : Type*} [Field F]

def inverseScale (l : Fin 3 → F) : Fin 3 → F :=
  ![(l 0)⁻¹, -(l 1) * ((l 0)⁻¹)^2,
    (l 1)^2 * ((l 0)⁻¹)^3 - l 2 * ((l 0)⁻¹)^2]

def inverseJet (g l u : Fin 3 → F) : Fin 3 → F :=
  triangular 0 (inverseScale l) (fun i => u i - g i)

theorem triangular_inverse (g l u : Fin 3 → F) (hl : l 0 ≠ 0) :
    triangular g l (inverseJet g l u) = u := by
  funext i
  fin_cases i <;> simp [triangular, inverseJet, inverseScale] <;> field_simp [hl] <;> ring

theorem inverse_triangular (g l u : Fin 3 → F) (hl : l 0 ≠ 0) :
    inverseJet g l (triangular g l u) = u := by
  funext i
  fin_cases i <;> simp [triangular, inverseJet, inverseScale] <;> field_simp [hl] <;> ring

def inverseVars (g l : Fin 3 → F) : Fin 3 → MvPolynomial (Fin 3) F :=
  triangular (C ∘ 0) (C ∘ inverseScale l) (fun i => MvPolynomial.X i - C (g i))

def inverseMap (g l : Fin 3 → F) : MvPolynomial (Fin 3) F →ₐ[F] MvPolynomial (Fin 3) F :=
  MvPolynomial.aeval (inverseVars g l)

theorem eval_inverse (g l u : Fin 3 → F) (P : MvPolynomial (Fin 3) F) :
    MvPolynomial.eval u (inverseMap g l P) = MvPolynomial.eval (inverseJet g l u) P := by
  change MvPolynomial.aeval u (MvPolynomial.aeval (inverseVars g l) P) =
    MvPolynomial.aeval (inverseJet g l u) P
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i => MvPolynomial.aeval u (inverseVars g l i)) = inverseJet g l u := by
    funext i
    fin_cases i <;> simp [inverseVars, inverseJet, triangular, MvPolynomial.aeval_eq_eval]
  rw [he]

theorem inverse_weight (w : Fin 3 → ℕ) (hw : Monotone w)
    (g l : Fin 3 → F) (P : MvPolynomial (Fin 3) F) :
    (inverseMap g l P).weightedTotalDegree w ≤ P.weightedTotalDegree w := by
  refine weightedTotalDegree_aeval_le_of_le w w _ _
    (triangular_weight w hw 0 (inverseScale l) _ ?_)
  intro i
  change (MvPolynomial.X i - C (g i) : MvPolynomial (Fin 3) F).weightedTotalDegree w ≤ w i
  rw [sub_eq_add_neg, ← map_neg (C : F →+* MvPolynomial (Fin 3) F)]
  exact weight_sum w (weight_X w i).le ((weightedTotalDegree_C w (-g i)).le.trans (Nat.zero_le _))

end Inverse

def derivatives {R : Type*} [CommRing R] (g : (Polynomial R)) (i : Fin 3) : (Polynomial R) :=
  Polynomial.hasseDeriv i.val g

theorem derivatives_affine {R : Type*} [CommRing R] (g L h : (Polynomial R)) :
    derivatives (g + L * h) = triangular (derivatives g) (derivatives L) (derivatives h) := by
  funext i
  have h₂ : Finset.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  fin_cases i <;> simp [derivatives, triangular, Polynomial.hasseDeriv_mul, h₂] <;> ring

def transform (g L : (Polynomial K)) (G : Equation) : Equation :=
  (MvPolynomial.optionEquivRight K (Fin 3)).symm
    (affineMap (derivatives g) (derivatives L) (MvPolynomial.optionEquivRight K (Fin 3) G))

private theorem spec_of_flatten {R : Type*} [CommRing R]
    (Q : MvPolynomial (Fin 3) (Polynomial R)) (h : (Polynomial R)) :
    differentialSpecialization ((MvPolynomial.optionEquivRight R (Fin 3)).symm Q) h =
      MvPolynomial.eval (derivatives h) Q := by
  let x : Option (Fin 3) → (Polynomial R) := fun i => i.elim Polynomial.X (derivatives h)
  have he : differentialSpecializationHom h = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    cases i with
    | none => exact differentialSpecialization_x h
    | some i => exact differentialSpecialization_jet i h
  rw [differentialSpecialization, he, MvPolynomial.aeval_optionEquivRight_symm]
  rw [show x none = Polynomial.X from rfl, Polynomial.aeval_X_left,
    show (AlgHom.id R (Polynomial R)).toRingHom = RingHom.id (Polynomial R) from rfl, MvPolynomial.map_id]
  rfl

theorem transform_spec (g L h : (Polynomial K)) (G : Equation) :
    differentialSpecialization (transform g L G) h =
      differentialSpecialization G (g + L * h) := by
  conv_rhs => rw [← (MvPolynomial.optionEquivRight K (Fin 3)).symm_apply_apply G]
  rw [transform, spec_of_flatten, eval_affine, spec_of_flatten, derivatives_affine]

theorem nativeJet_derivatives (g : (Polynomial K)) (i : Fin 3) :
    nativeJet g i = centerMap (derivatives g i) := by
  change (Polynomial.hasseDeriv i.val (g.map embed)).eval center = _
  rw [Polynomial.hasseDeriv_map, eval_at_center]
  rfl

theorem nativeJet_eq (g : (Polynomial K)) : nativeJet g = centerMap ∘ derivatives g :=
  funext (nativeJet_derivatives g)

theorem nativeJet_affine (g L h : (Polynomial K)) :
    nativeJet (g + L * h) = triangular (nativeJet g) (nativeJet L) (nativeJet h) := by
  funext i
  simp only [nativeJet_eq, Function.comp_apply, derivatives_affine]
  exact map_triangular centerMap _ _ _ i

theorem nativeJet_zero_ne {L : (Polynomial K)} (hL : L ≠ 0) : nativeJet L 0 ≠ 0 := by
  rw [nativeJet_derivatives]
  exact map_ne_zero_iff centerMap centerMap_injective |>.mpr (by simpa [derivatives] using hL)

theorem transform_initial (g L : (Polynomial K)) (G : Equation) :
    initial (transform g L G) = affineMap (nativeJet g) (nativeJet L) (initial G) := by
  rw [initial_eq_map, transform, AlgEquiv.apply_symm_apply, map_affine, ← initial_eq_map]
  simp only [nativeJet_eq]

theorem transform_initialSep (g L : (Polynomial K)) (G : Equation) :
    initialSep (transform g L G) =
      C (nativeJet L 0) * affineMap (nativeJet g) (nativeJet L) (initialSep G) := by
  rw [show initialSep (transform g L G) = pderiv (Fin.last 2) (initial (transform g L G)) from
    (pderiv_last_initialJetEquation _ _).symm, transform_initial, pderiv_affine,
    show pderiv (Fin.last 2) (initial G) = initialSep G from pderiv_last_initialJetEquation _ _]

theorem transform_weight (g L : (Polynomial K)) (G : Equation) (w : Fin 3 → ℕ) (hw : Monotone w) :
    (transform g L G).weightedTotalDegree (fun j => j.elim 0 w) ≤
      G.weightedTotalDegree (fun j => j.elim 0 w) := by
  rw [← weightedTotalDegree_optionEquivRight, ← weightedTotalDegree_optionEquivRight]
  rw [transform, AlgEquiv.apply_symm_apply]
  exact affine_weight w hw _ _ _

end
end ShortenChart

end Merged_ShortenChartJet

-- merged module ShortenChart
section Merged_ShortenChart

set_option Elab.async false
set_option maxRecDepth 8000
namespace ShortenChart
noncomputable section
open CJ0 CJ0_3 PolynomialDifferential MvPolynomial
open StructuralList (ShortBand InBand exponent totalCap indexCap topCap)
open scoped Polynomial BigOperators
open CJ0_3 (lifted_total lifted_top lifted_weight indexWeight_eq coeffWeight_eq totalWeight_eq degreeOf_top_of_index readJet_eq)
open CJ0_3_2 (commonTaylor_top)

private theorem exponent_sufficient (length : ℕ) :
    TaylorExponentSufficient 2 length (exponent length) := by
  intro l
  have hl := l.isLt
  unfold exponent
  omega

private theorem top_monotone : Monotone (Pi.single (Fin.last 2) (1 : ℕ)) := by
  intro i j hij
  by_cases hi : i = Fin.last 2
  · have hj : j = Fin.last 2 := le_antisymm (Fin.le_last j) (hi ▸ hij)
    rw [hi, hj]
  · have hi₂ : i ≠ (2 : Fin 3) := hi
    have hw : (Pi.single (Fin.last 2) (1 : ℕ) : Fin 3 → ℕ) i = 0 := by simp [hi₂]
    rw [hw]
    exact Nat.zero_le _

private theorem lift_total {s : Source} {G : Equation} (hG : OrderTwo s G) (g L : (Polynomial K)) :
    jetTotalDegree (lifted (transform g L G)) ≤ s.B := by
  rw [lifted_total]
  have h := transform_weight g L G 1 (fun _ _ _ => le_rfl)
  rw [totalWeight_eq] at h
  exact h.trans hG.2.1

private theorem lift_index {s : Source} {G : Equation} (hG : OrderTwo s G) (g L : (Polynomial K)) :
    (lifted (transform g L G)).weightedTotalDegree (Astra7.jetWeight 0 1 3) ≤ s.J := by
  rw [lifted_weight, indexWeight_eq]
  exact (transform_weight g L G Fin.val (fun _ _ h => h)).trans hG.2.2.1

private theorem lift_top {s : Source} {G : Equation} (hG : OrderTwo s G) (g L : (Polynomial K)) :
    (lifted (transform g L G)).degreeOf (some (Fin.last 2)) ≤ s.C := by
  change jetDegree (lifted (transform g L G)) (Fin.last 2) ≤ s.C
  rw [lifted_top]
  have hw := transform_weight g L G (Pi.single (Fin.last 2) 1) top_monotone
  have he : (fun v : Option (Fin 3) => v.elim 0 (Pi.single (Fin.last 2) 1)) =
      Pi.single (some (Fin.last 2)) (1 : ℕ) := by
    funext v
    cases v <;> simp [Pi.single_apply]
  rw [he, weightedTotalDegree_piSingle, weightedTotalDegree_piSingle] at hw
  exact hw.trans hG.2.2.2

private def basisPolynomial (L : (Polynomial K)) (j : ℕ) : (Polynomial Geo) :=
  L.map embed * (Polynomial.X - Polynomial.C center) ^ j

private def rawDenominator (length : ℕ) (G : Equation) : InitialRing 2 :=
  initialSep G ^ exponent length

private def rawNumerator (length : ℕ) (g L : (Polynomial K)) (G : Equation)
    (i : Fin k) : InitialRing 2 :=
  C ((g.map embed).coeff i.val) * rawDenominator length G +
    ∑ l : Fin length, C ((basisPolynomial L l.val).coeff i.val) *
      commonTaylorNumerator center (lifted G) (exponent length) l.val

def chart (length : ℕ) (g L : (Polynomial K)) (G : Equation) (E : InitialRing 2) : Chart 2 :=
  ⟨E, inverseMap (nativeJet g) (nativeJet L) (rawDenominator length (transform g L G)),
    fun i => inverseMap (nativeJet g) (nativeJet L) (rawNumerator length g L (transform g L G) i)⟩

private theorem rawDenominator_band (s : Source) (length : ℕ) (hK : 3 ≤ length)
    (g L : (Polynomial K)) (G : Equation) (hG : OrderTwo s G) :
    InBand s length (rawDenominator length (transform g L G)) := by
  let Q := lifted (transform g L G)
  have hb : (initialJetSeparant center Q).totalDegree ≤ s.B - 1 :=
    (totalDegree_initialJetSeparant_le center Q).trans
      (Nat.sub_le_sub_right (lift_total hG g L) 1)
  have hi : (initialJetSeparant center Q).weightedTotalDegree Fin.val ≤ s.J - 2 := by
    simpa only [coeffWeight_eq, zero_add, one_mul] using
      (Astra7.initialSeparant_weight 0 1 center Q).trans (Nat.sub_le_sub_right (lift_index hG g L) (0 + 1 * 2))
  have ht : (initialJetSeparant center Q).degreeOf (Fin.last 2) ≤ s.C - 1 :=
    (degreeOf_initialJetSeparant_le center Q).trans (Nat.sub_le_sub_right (lift_top hG g L) 1)
  have hindex : (initialJetSeparant center Q ^ exponent length).weightedTotalDegree Fin.val ≤ indexCap s length :=
    ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hi)).trans (by
      unfold indexCap
      omega)
  refine ⟨((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hb)).trans (by unfold totalCap; omega),
    hindex, le_min ?_ (degreeOf_top_of_index hindex)⟩
  exact ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ ht)).trans (by omega)

private theorem rawCentered_band (s : Source) (hs : ShapeOK s) (length : ℕ) (hK : 3 ≤ length)
    (g L : (Polynomial K)) (G : Equation) (hG : OrderTwo s G) (l : Fin length) :
    InBand s length (commonTaylorNumerator center (lifted (transform g L G)) (exponent length) l.val) := by
  let Q := lifted (transform g L G)
  have hlK := l.isLt
  have hJ := hs.index_top
  have hC := hs.top_pos
  have hi := Astra7.commonTaylor_weight 0 1 s.J length (exponent length) center Q
    (exponent_sufficient length) (by omega) (lift_index hG g L) l
  have hindex : (commonTaylorNumerator center Q (exponent length) l.val).weightedTotalDegree Fin.val ≤
      indexCap s length := by
    have h : (commonTaylorNumerator center Q (exponent length) l.val).weightedTotalDegree Fin.val ≤
        exponent length * (s.J - 2) + l.val := by
      simpa only [coeffWeight_eq, zero_add, one_mul, add_zero] using hi
    exact h.trans (by unfold indexCap; omega)
  refine ⟨?_, hindex, le_min ?_ (degreeOf_top_of_index hindex)⟩
  · exact (totalDegree_commonTaylorNumerator_le center Q (exponent_sufficient length l)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (lift_total hG g L) 1)) 1)
  · have hl : l.val - 1 ≤ length - 2 := by omega
    apply (commonTaylor_top center Q hs.top_pos (lift_top hG g L) (exponent_sufficient length) l).trans
    rw [Nat.add_sub_assoc (by omega : 2 ≤ length)]
    exact Nat.add_le_add_left hl _

private theorem rawNumerator_band (s : Source) (hs : ShapeOK s) (length : ℕ) (hK : 3 ≤ length)
    (g L : (Polynomial K)) (G : Equation) (hG : OrderTwo s G) (i : Fin k) :
    InBand s length (rawNumerator length g L (transform g L G) i) := by
  let V := CJ0_4.bandSpace (totalCap s length) (indexCap s length) (topCap s length)
  have hmem {P : InitialRing 2} (hp : InBand s length P) : P ∈ V := CJ0_4.mem_bandSpace.mpr hp
  have hc (a : Geo) {P : InitialRing 2} (hp : InBand s length P) : C a * P ∈ V := by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact V.smul_mem _ (hmem hp)
  suffices h : rawNumerator length g L (transform g L G) i ∈ V from CJ0_4.mem_bandSpace.mp h
  unfold rawNumerator
  exact V.add_mem (hc _ (rawDenominator_band s length hK g L G hG))
    (V.sum_mem fun l _ => hc _ (rawCentered_band s hs length hK g L G hG l))

private theorem inverse_band (s : Source) (length : ℕ) (g L : (Polynomial K)) {P : InitialRing 2}
    (hp : InBand s length P) : InBand s length (inverseMap (nativeJet g) (nativeJet L) P) := by
  have hb := inverse_weight (1 : Fin 3 → ℕ) (fun _ _ _ => le_rfl) (nativeJet g) (nativeJet L) P
  have hi := inverse_weight Fin.val (fun _ _ h => h) (nativeJet g) (nativeJet L) P
  have ht := inverse_weight (Pi.single (Fin.last 2) 1) top_monotone (nativeJet g) (nativeJet L) P
  simp only [weightedTotalDegree_one] at hb
  simp only [weightedTotalDegree_piSingle] at ht
  exact ⟨hb.trans hp.1, hi.trans hp.2.1, ht.trans hp.2.2⟩

theorem chart_band (s : Source) (hs : ShapeOK s) (length : ℕ) (hK : 3 ≤ length)
    (g L : (Polynomial K)) (G : Equation) (hG : OrderTwo s G) (E : InitialRing 2) :
    ShortBand s length (chart length g L G E) :=
  ⟨inverse_band s length g L (rawDenominator_band s length hK g L G hG),
    fun i => inverse_band s length g L (rawNumerator_band s hs length hK g L G hG i)⟩

private theorem denominator_eval (length : ℕ) (g L : (Polynomial K)) (G : Equation) (E : InitialRing 2)
    (u : Fin 3 → Geo) (hL : L ≠ 0) :
    MvPolynomial.eval u (chart length g L G E).denominator =
      (nativeJet L 0 * MvPolynomial.eval u (initialSep G)) ^ exponent length := by
  change MvPolynomial.eval u (inverseMap (nativeJet g) (nativeJet L)
    (rawDenominator length (transform g L G))) = _
  rw [eval_inverse, rawDenominator, map_pow, transform_initialSep, map_mul, MvPolynomial.eval_C,
    eval_affine, triangular_inverse _ _ _ (nativeJet_zero_ne hL)]

private theorem denominator_regular (length : ℕ) (g L : (Polynomial K)) (G : Equation) (E : InitialRing 2)
    (hL : L ≠ 0) (hE : Irreducible E) (hreg : ¬ E ∣ initialSep G) :
    ¬ E ∣ (chart length g L G E).denominator := by
  have he : (chart length g L G E).denominator =
      C (nativeJet L 0 ^ exponent length) * (initialSep G) ^ exponent length := by
    apply MvPolynomial.funext
    intro u
    rw [denominator_eval length g L G E u hL, map_mul, MvPolynomial.eval_C, map_pow, mul_pow]
  rw [he]
  have hu : IsUnit (C (nativeJet L 0 ^ exponent length) : InitialRing 2) :=
    ((isUnit_iff_ne_zero).mpr (pow_ne_zero _ (nativeJet_zero_ne hL))).map C
  intro h
  have hh := (hE.prime.dvd_or_dvd h).resolve_left (fun hd => hE.not_isUnit (isUnit_of_dvd_unit hd hu))
  exact hreg (hE.prime.dvd_of_dvd_pow hh)

private theorem reconstruct_basis (length : ℕ) (L : (Polynomial K)) (G : Equation) (u : Fin 3 → Geo) :
    L.map embed * rationalTaylorPolynomial center (lifted G) length u =
      ∑ l : Fin length, Polynomial.C (rationalTaylorCoefficient center (lifted G) u l.val) *
        basisPolynomial L l.val := by
  rw [rationalTaylorPolynomial, Polynomial.centeredCoefficientPrefix, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Polynomial.taylor_monomial, map_neg, ← sub_eq_add_neg]
  unfold basisPolynomial
  ring

private theorem raw_output (length : ℕ) (g L : (Polynomial K)) (G : Equation)
    (u : Fin 3 → Geo) (hsep : MvPolynomial.eval u (initialSep G) ≠ 0) (i : Fin k) :
    MvPolynomial.eval u (rawNumerator length g L G i) / MvPolynomial.eval u (rawDenominator length G) =
      (g.map embed + L.map embed * rationalTaylorPolynomial center (lifted G) length u).coeff i.val := by
  have hpow : MvPolynomial.eval u (initialSep G) ^ exponent length ≠ 0 := pow_ne_zero _ hsep
  rw [reconstruct_basis, Polynomial.coeff_add, Polynomial.finsetSum_coeff, rawNumerator,
    map_add, add_div, map_mul, MvPolynomial.eval_C, rawDenominator, map_pow, mul_div_cancel_right₀ _ hpow,
    map_sum, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [Polynomial.coeff_C_mul, map_mul, MvPolynomial.eval_C, ← MvPolynomial.aeval_eq_eval (f := u),
    aeval_commonTaylorNumerator center (lifted G) u (exponent_sufficient length l) hsep]
  change _ * (MvPolynomial.eval u (initialSep G) ^ exponent length * _) /
    MvPolynomial.eval u (initialSep G) ^ exponent length = _
  field_simp

private theorem chart_output (length : ℕ) (hK : 3 ≤ length) (g L : (Polynomial K)) (G : Equation)
    (E : InitialRing 2) (u : Fin 3 → Geo) (hu : MvPolynomial.eval u (chart length g L G E).denominator ≠ 0)
    (i : Fin k) :
    (chart length g L G E).output u i =
      (g.map embed + L.map embed * rationalTaylorPolynomial center (lifted (transform g L G))
        length (inverseJet (nativeJet g) (nativeJet L) u)).coeff i.val := by
  let v := inverseJet (nativeJet g) (nativeJet L) u
  have hv : MvPolynomial.eval v (initialSep (transform g L G)) ≠ 0 := by
    intro hh
    apply hu
    change MvPolynomial.eval u (inverseMap (nativeJet g) (nativeJet L)
      (rawDenominator length (transform g L G))) = 0
    rw [eval_inverse, rawDenominator, map_pow, hh, zero_pow]
    unfold exponent
    omega
  rw [Chart.output, chart, eval_inverse, eval_inverse]
  exact raw_output length g L (transform g L G) v hv i

private theorem geoJet_affine (g L h : (Polynomial Geo)) :
    polynomialJet (d := 2) center (g + L * h) =
      triangular (polynomialJet center g) (polynomialJet center L) (polynomialJet center h) := by
  funext i
  change Polynomial.evalRingHom center (derivatives (g + L * h) i) =
    triangular (Polynomial.evalRingHom center ∘ derivatives g)
      (Polynomial.evalRingHom center ∘ derivatives L) (Polynomial.evalRingHom center ∘ derivatives h) i
  rw [derivatives_affine]
  exact map_triangular (Polynomial.evalRingHom center) _ _ _ i

private theorem natDegree_lt {F : Type*} [Field F] {P : (Polynomial F)} {b : ℕ} (hb : 0 < b)
    (hp : P.degree < b) : P.natDegree < b := by
  by_cases hz : P = 0
  · simpa [hz] using hb
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hp

private theorem reconstruction_degree (length : ℕ) (hK : 3 ≤ length) (g L : (Polynomial K))
    (hg : g.degree < k) (hsum : L.natDegree + length ≤ k) (G : Equation) (u : Fin 3 → Geo) :
    (g.map embed + L.map embed * rationalTaylorPolynomial center (lifted G) length u).degree < k := by
  let U := rationalTaylorPolynomial center (lifted G) length u
  have hU : U.natDegree < length :=
    natDegree_lt (by omega) (Polynomial.degree_centeredCoefficientPrefix_lt _ _ _)
  have hg' : (g.map embed).natDegree < k :=
    Polynomial.natDegree_map_le.trans_lt (natDegree_lt (by decide) hg)
  have hm : (L.map embed * U).natDegree < k :=
    (Polynomial.natDegree_mul_le).trans_lt ((Nat.add_lt_add_of_le_of_lt Polynomial.natDegree_map_le hU).trans_le hsum)
  have hh : (g.map embed + L.map embed * U).natDegree < k :=
    (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hg' hm)
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hh)

theorem chart_ok (length : ℕ) (hK : 3 ≤ length) (g L : (Polynomial K)) (hL : L ≠ 0)
    (hg : g.degree < k) (hsum : L.natDegree + length ≤ k) (G : Equation)
    (E : InitialRing 2) (hE : Irreducible E) (hreg : ¬ E ∣ initialSep G) :
    ChartOK (chart length g L G E) := by
  refine ⟨hE, denominator_regular length g L G E hL hE hreg, ?_⟩
  intro u hu j
  let v := inverseJet (nativeJet g) (nativeJet L) u
  let U := rationalTaylorPolynomial center (lifted (transform g L G)) length v
  let P := g.map embed + L.map embed * U
  have hcoeff : (chart length g L G E).output u = (fun i : Fin k => P.coeff i.val) := by
    funext i
    exact chart_output length hK g L G E u hu.2 i
  rw [hcoeff, show readJet (fun i : Fin k => P.coeff i.val) j.val =
    (polynomialJet (d := 2) center P) j from readJet_eq P
      (reconstruction_degree length hK g L hg hsum (transform g L G) v) j.val]
  have hU : polynomialJet (d := 2) center U = v :=
    polynomialJet_rationalTaylorPolynomial center (lifted (transform g L G)) (by omega) v
  change (polynomialJet (d := 2) center (g.map embed + L.map embed * U)) j = u j
  rw [geoJet_affine, hU]
  exact congrFun (triangular_inverse (nativeJet g) (nativeJet L) u (nativeJet_zero_ne hL)) j

private theorem chart_contains (length : ℕ) (hK : 3 ≤ length) (hk : length ≤ k)
    (g L : (Polynomial K)) (hL : L ≠ 0) (G : Equation) (E : InitialRing 2)
    {f h : (Polynomial K)} (hh : h.degree < length) (hf : f = g + L * h)
    (hsol : differentialSpecialization G f = 0) (hE : MvPolynomial.eval (nativeJet f) E = 0)
    (hsep : MvPolynomial.eval (nativeJet f) (initialSep G) ≠ 0) :
    coeffPoint f ∈ (chart length g L G E).imageSet := by
  have hL0 := nativeJet_zero_ne hL
  have hu : MvPolynomial.eval (nativeJet f) (chart length g L G E).denominator ≠ 0 := by
    rw [denominator_eval length g L G E _ hL]
    exact pow_ne_zero _ (mul_ne_zero hL0 hsep)
  have hv : inverseJet (nativeJet g) (nativeJet L) (nativeJet f) = nativeJet h := by
    rw [hf, nativeJet_affine]
    exact inverse_triangular _ _ _ hL0
  have hs : MvPolynomial.eval (nativeJet h) (initialSep (transform g L G)) ≠ 0 := by
    rw [transform_initialSep, map_mul, MvPolynomial.eval_C, eval_affine, ← nativeJet_affine, ← hf]
    exact mul_ne_zero hL0 hsep
  have hsol' : differentialSpecialization (lifted (transform g L G)) (h.map embed) = 0 := by
    rw [lifted, ← map_differentialSpecialization, transform_spec, ← hf, hsol, Polynomial.map_zero]
  have hsep' : jetEvaluation (separant (lifted (transform g L G)) (Fin.last 2)) center (nativeJet h) ≠ 0 := by
    simpa only [initialSep, ← MvPolynomial.aeval_eq_eval, aeval_initialJetSeparant] using hs
  let : CharP Geo p := charP_of_injective_ringHom embed.injective p
  have hbin (i : ℕ) (hlo : 2 < i) (hhi : i < length) : (i.choose 2 : Geo) ≠ 0 :=
    Sol1.C40Primitives.native_binomial_guard 2 le_rfl i hlo (Nat.lt_succ_of_lt (hhi.trans_le hk))
  have hrec := rationalTaylorPolynomial_polynomialJet center (lifted (transform g L G))
    (h.map embed) hsol' hsep' (Polynomial.degree_map_le.trans_lt hh) hbin
  refine ⟨nativeJet f, ⟨hE, hu⟩, ?_⟩
  funext i
  rw [chart_output length hK g L G E _ hu, hv, nativeJet, hrec,
    ← Polynomial.map_mul, ← Polynomial.map_add, ← hf, Polynomial.coeff_map]
  rfl

/-- Shortening the quotient chart by the number of common agreement positions bounds the
numerator and denominator while retaining the original jet coordinates. -/
theorem shortenChart (s : Source) (hs : ShapeOK s) (G : Equation) (hG : OrderTwo s G)
    (E : InitialRing 2) (hE : Irreducible E) (_hEdvd : E ∣ initial G)
    (hreg : ¬ E ∣ initialSep G) (S : Finset Node) (hS : S.card + 3 ≤ k) (w : Node → K) :
    ∃ T : Chart 2, ChartOK T ∧ T.equation = E ∧ ShortBand s (k - S.card) T ∧
      ∀ f : (Polynomial K), f.degree < k → differentialSpecialization G f = 0 →
        MvPolynomial.eval (nativeJet f) E = 0 → MvPolynomial.eval (nativeJet f) (initialSep G) ≠ 0 →
        (∀ i ∈ S, f.eval (node i) = w i) → coeffPoint f ∈ T.imageSet := by
  classical
  let g := Lagrange.interpolate S node w
  let L := FrobeniusLocator.locator node S
  let length := k - S.card
  have hK : 3 ≤ length := by dsimp [length]; omega
  have hk : length ≤ k := Nat.sub_le _ _
  have hL := (FrobeniusLocator.locator_monic node S).ne_zero
  have hLn : L.natDegree = S.card := FrobeniusLocator.locator_natDegree _ _
  have hx : Function.Injective node := ProximityPrize.Benchmark.IRSProfile.domain.injective
  have hg : g.degree < k := (Lagrange.degree_interpolate_lt w hx.injOn).trans_le
    (by exact_mod_cast (show S.card ≤ k by omega))
  have hsum : L.natDegree + length ≤ k := by rw [hLn]; dsimp [length]; omega
  refine ⟨chart length g L G E, chart_ok length hK g L hL hg hsum G E hE hreg, rfl,
    chart_band s hs length hK g L G hG E, ?_⟩
  intro f hf hroot hEroot hsep hits
  have hdiv : L ∣ f - g := FrobeniusLocator.Strata.locator_dvd_of_eval_zero node hx S _ (fun i hi => by
    rw [Polynomial.eval_sub, hits i hi, show g.eval (node i) = w i from
      Lagrange.eval_interpolate_at_node w hx.injOn hi, sub_self])
  have hd : (f - g).degree < k := (Polynomial.degree_sub_le _ _).trans_lt (max_lt hf hg)
  have hdN : (f - g).natDegree ≤ N := by
    have hh := natDegree_lt (by decide) hd
    change _ < 131072 at hh
    change _ ≤ 131071
    omega
  have hS' : S.card ≤ N := by
    change _ ≤ 131072 at hS
    change _ ≤ 131071
    omega
  obtain ⟨h, hdeg, he⟩ :=
    FrobeniusLocator.Strata.bounded_locator_quotient node S (f - g) N hS' hdN hdiv
  have hf' : f = g + L * h := by rw [← he]; ring
  have hlen : N - S.card + 1 = length := by
    dsimp [length]
    change _ ≤ 131072 at hS
    change 131071 - S.card + 1 = 131072 - S.card
    omega
  rw [hlen] at hdeg
  exact chart_contains length hK hk g L hL G E hdeg hf' hroot hEroot hsep

end
end ShortenChart

end Merged_ShortenChart

end Merged_CP_ListGeometry
