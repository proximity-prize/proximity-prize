import ProximityPrize.SubmissionLower.LegacyPart182
import Mathlib.Algebra.Order.Sub.Prod

set_option linter.all false
set_option Elab.async false

section UnitLegacyPart163
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960HelperSourceArithmetic
section Merged_UpperBranch8
set_option autoImplicit true
section
set_option autoImplicit false
namespace P1_7_8_3
noncomputable section
open P1 (K I node)
open K1_14 (FX Equation Seeds atX graphEval seedEmbedding)
open K1_14_6_1 (Dx)
open Polynomial (eval₂RingHom)
abbrev JetRing := Polynomial Equation
instance jetCommRing : CommRing JetRing := @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
open scoped BigOperators
end
end P1_7_8_3
end
end Merged_UpperBranch8
section Merged_UpperBranch4
set_option autoImplicit true
section
namespace P1_7_4
noncomputable section
open Polynomial
open P1 (K p)
open P1_7 (Stage)
open K1_14 (Shape Jet Seeds FX Banks atX jetAt seedHasse graphEval)
open K1_14_2 (Ambient ODE OnJet)
open K1_14_2_2 (Active Fits FixedPart ODECaps fixedOn mass sectionDegree weight dot)
open K1_14_2_2_4 (pairCap residualShape highCap highScale)
open scoped BigOperators Classical
abbrev Mass := Fin 4 → ℚ
def massQ (S : Finset (Ideal Ambient)) : Mass := fun k => mass S k
def dotQ (a c : Mass) : ℚ := ∑ k, a k * c k
def pairMinSeed (s t : Shape) : ℕ := min s.U t.U
def pairMinOrdinate (s t : Shape) : ℕ := min s.B t.B
def sharedBound (s t : Shape) (x z r m : ℕ) (square : Bool) (k : Fin 4) : ℚ :=
  let n := m + 1 - r
  let d := if square || (k == 3) then n^2 else n
  (highCap x z k : ℚ) / highScale r k +
    (pairCap (residualShape s x z) (residualShape t x z) k : ℚ) / d
def cornerBound (s t : Shape) (r m : ℕ) (square : Bool) (k : Fin 4) : ℚ :=
  let xs := [0, pairMinSeed s t]
  let zMax := pairMinOrdinate s t
  let zs := [0, zMax, min zMax (s.B-s.J), min zMax (t.B-t.J)]
  (xs.flatMap fun x => zs.map fun z => sharedBound s t x z r m square k).foldl max 0
def pairedCap (s t : Shape) (reserve : ℕ) (square : Bool) : Mass :=
  fun k =>
    let m := reserve+1
    (List.range m).foldl
      (fun a r => min a (cornerBound s t (r+1) m square k))
      (cornerBound s t 1 m square k)
def PairedMass : Prop :=
  ∀ (s t : Shape) (r : ℕ) (square : Bool) (P Q : Jet),
    0 < r → r < p → s.B < p → t.B < p → s.U < p → t.U < p →
    s.J ≤ s.B → t.J ≤ t.B → P ≠ 0 → Q ≠ 0 →
    K1_14_3.RowCaps P s → K1_14_3.RowCaps Q t → K1_14_3.NoMovingCommon P Q →
    ∀ (A : FixedPart P s) (B : FixedPart Q t) (S : Finset (Ideal Ambient)),
    (square = true → ∀ I ∈ S, K1_14_2_2.dual I) →
    (∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧
      ¬ fixedOn A.equation I ∧ ¬ fixedOn B.equation I ∧
      K1_14_2_2.orderOn I P (r+1) ∧ K1_14_2_2.orderOn I Q (r+1)) →
    ∀ k, massQ S k ≤ pairedCap s t r square k
def degreeVector (s : Shape) : Fin 3 → ℕ := ![s.B, s.J, s.U]
def introWeight (s : Shape) (k : Fin 4) : Fin 3 → ℕ :=
  ![![s.J, s.B-s.J, 0], ![0, s.U, s.J], ![s.U, 0, s.B], ![0, 0, s.U]] k
def introJump (cap old : Fin 3 → ℕ) (s : Shape) (k : Fin 4) : ℕ :=
  ∑ j, (max (old j) (introWeight s k j) - old j) * cap j
def envelope (s : Stage) : Shape :=
  let a := s.free.shape
  let b := s.moving.shape
  let j := max a.J b.J
  ⟨0, max (a.B-a.J) (b.B-b.J) + j, j, max a.U b.U⟩
def running (v : ℕ → Mass) : ℕ → Mass
  | 0 => fun _ => 0
  | i+1 => fun k => max (running v i k) (v i k)
def weightedBill (n : ℕ) (v : ℕ → Mass) (hist : ℕ → Mass) : ℚ :=
  ∑ i ∈ Finset.range n, dotQ (fun k => running v (i+1) k - running v i k) (hist i)
structure ODEGuard (B J : ℕ) : Prop where
  bmin : 2 ≤ B
  jpos : 0 < J
  jb : J ≤ B
  small : B < p
end
end P1_7_4
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace P1_7_4
noncomputable section
open K1_14_2 (Ambient)
open K1_14_2_2 (mass)
open scoped BigOperators Classical
theorem massQ_mono {S T : Finset (Ideal Ambient)} (h : S ⊆ T) (k : Fin 4) :
    massQ S k ≤ massQ T k := by
  exact (Nat.cast_le (α := ℚ)).mpr (K1_14_2_2.mass_mono h k)
theorem massQ_nonneg (S : Finset (Ideal Ambient)) (k : Fin 4) : 0 ≤ massQ S k :=
  Nat.cast_nonneg _
theorem massQ_split {S T : Finset (Ideal Ambient)} (h : T ⊆ S) (k : Fin 4) :
    massQ (S \ T) k + massQ T k = massQ S k := by
  unfold massQ
  exact_mod_cast (Finset.sum_sdiff h :
    mass (S \ T) k + mass T k = mass S k)
theorem dotQ_nonneg {v c : Mass} (hv : ∀ k, 0 ≤ v k) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ dotQ v c :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hv k) (hc k)
theorem dotQ_mono_mass {v c d : Mass} (hv : ∀ k, 0 ≤ v k) (h : ∀ k, c k ≤ d k) :
    dotQ v c ≤ dotQ v d :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hv k)
theorem dotQ_mono_weight {v w c : Mass} (hc : ∀ k, 0 ≤ c k) (h : ∀ k, v k ≤ w k) :
    dotQ v c ≤ dotQ w c :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (hc k)
theorem dotQ_scale_add (a h : ℚ) (v w x : Mass) :
    a * dotQ v x + h * dotQ w x = dotQ (fun k => a*v k + h*w k) x := by
  simp only [dotQ, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring
private theorem running_nonneg (v : ℕ → Mass) (i : ℕ) (k : Fin 4) :
    0 ≤ running v i k := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (le_max_left _ _)
private theorem jump_nonneg (v : ℕ → Mass) (i : ℕ) (k : Fin 4) :
    0 ≤ running v (i+1) k - running v i k :=
  sub_nonneg.mpr (le_max_left _ _)
private theorem running_succ_dot (v : ℕ → Mass) (i : ℕ) (c : Mass) :
    dotQ (running v (i+1)) c = dotQ (running v i) c +
      dotQ (fun k => running v (i+1) k - running v i k) c := by
  unfold dotQ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring
private theorem pay_one (v : ℕ → Mass) (hist : ℕ → Mass) (i : ℕ)
    {S T U : Finset (Ideal Ambient)} (hT : T ⊆ S) (hU : U ⊆ S \ T)
    (hcap : ∀ k, massQ S k ≤ hist i k) :
    dotQ (v i) (massQ U) + dotQ (running v (i+1)) (massQ T) ≤
      dotQ (running v i) (massQ S) +
        dotQ (fun k => running v (i+1) k - running v i k) (hist i) := by
  have hleft : dotQ (v i) (massQ U) ≤ dotQ (running v (i+1)) (massQ (S \ T)) :=
    (dotQ_mono_weight (massQ_nonneg U) (fun k => le_max_right _ _)).trans
      (dotQ_mono_mass (running_nonneg v (i+1)) (massQ_mono hU))
  have hsplit :
      dotQ (running v (i+1)) (massQ (S \ T)) + dotQ (running v (i+1)) (massQ T) =
        dotQ (running v (i+1)) (massQ S) := by
    unfold dotQ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← mul_add, massQ_split hT]
  calc
    _ ≤ _ := add_le_add hleft le_rfl
    _ = _ := hsplit
    _ = _ := running_succ_dot v i _
    _ ≤ _ := add_le_add le_rfl (dotQ_mono_mass (jump_nonneg v i) hcap)
theorem bill_bound_with_final (n : ℕ) (v hist : ℕ → Mass)
    (live lost : ℕ → Finset (Ideal Ambient))
    (next : ∀ i < n, live (i+1) ⊆ live i)
    (fail : ∀ i < n, lost i ⊆ live i \ live (i+1))
    (cap : ∀ i < n, ∀ k, massQ (live i) k ≤ hist i k) :
    (∑ i ∈ Finset.range n, dotQ (v i) (massQ (lost i))) +
      dotQ (running v n) (massQ (live n)) ≤ weightedBill n v hist := by
  induction n with
  | zero => simp [running, dotQ, weightedBill]
  | succ n ih =>
    have old := ih (fun i hi => next i (by omega)) (fun i hi => fail i (by omega))
      (fun i hi => cap i (by omega))
    have step := pay_one v hist n (next n (by omega)) (fail n (by omega)) (cap n (by omega))
    unfold weightedBill at old ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith
theorem final_credit_nonneg (n : ℕ) (v : ℕ → Mass) (S : Finset (Ideal Ambient)) :
    0 ≤ dotQ (running v n) (massQ S) :=
  dotQ_nonneg (running_nonneg v n) (massQ_nonneg S)
theorem bill_bound (n : ℕ) (v hist : ℕ → Mass)
    (live lost : ℕ → Finset (Ideal Ambient))
    (next : ∀ i < n, live (i+1) ⊆ live i)
    (fail : ∀ i < n, lost i ⊆ live i \ live (i+1))
    (cap : ∀ i < n, ∀ k, massQ (live i) k ≤ hist i k) :
    (∑ i ∈ Finset.range n, dotQ (v i) (massQ (lost i))) ≤ weightedBill n v hist := by
  have h := bill_bound_with_final n v hist live lost next fail cap
  exact (le_add_of_nonneg_right (dotQ_nonneg (running_nonneg v n) (massQ_nonneg _))).trans h
end
end P1_7_4
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
namespace P1_7_4
noncomputable section
open Polynomial
open P1 (K p)
open P1_7 (Stage)
open K1_14 (Shape Banks Jet Equation jetAt seedHasse seedEmbedding)
open K1_14_2 (Ambient OnJet jetMarkHom toJet eval_toJet CoordinateRing SeedField JetSeedSection JetYSection ODE)
open K1_14_2_2 (Active dual orderOn FixedPart ODECaps fixedOn RowCaps CutCover sectionDegree weight dot joinCuts joinCuts_cost sum_dot emptyCut mass)
open K1_14_2_2_3
open K1_14_2_2_7
open K1_14_2_2_3 (specialize_shiftedWord shift_word)
open K1_14_2_2_7 (seed_value_eq)
open K1_14_2_2_5 (parent_caps)
open scoped BigOperators Classical
theorem rank_equation (S : Finset (Ideal Ambient))
    (hS : ∀ I ∈ S, Active I ∧ ¬ dual I) {B J : ℕ}
    (hord : mass S 1 ≤ J) (hmix : mass S 2 ≤ B) :
    ∃ G : ODE, ODECaps G B J ∧ ∀ I ∈ S, fixedOn G I := by
  have hchoose (I : Ideal Ambient) :
      ∃ G : ODE, I ∈ S → ODECaps G (sectionDegree I 2) (sectionDegree I 1) ∧ fixedOn G I := by
    by_cases hI : I ∈ S
    · obtain ⟨G, hg⟩ := parent_caps K1_14_2_2_5_1.proof K1_14_2_2_5_2.proof
        (hS I hI).1 (hS I hI).2
      exact ⟨G, fun _ => hg⟩
    · exact ⟨1, fun h => (hI h).elim⟩
  choose G hG using hchoose
  have hp := K1_14_2_2_5.product_caps S G (fun I => sectionDegree I 2)
    (fun I => sectionDegree I 1) (fun I hI => (hG I hI).1)
  exact ⟨∏ I ∈ S, G I, ⟨hp.1, hp.2.1.trans hord, fun j i h => (hp.2.2 j i h).trans hmix⟩,
    fun I hI => K1_14_2_2_5.product_fixedOn hI G (hG I hI).2⟩
end
end P1_7_4
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1500000
namespace P1_7_4
noncomputable section
open Polynomial
open P1 (K p)
open K1_14 (Jet Banks seedHasse jetAt atX graphEval)
open K1_14_2 (Ambient ODE fixedAt)
open K1_14_2_2 (FixedPart ODECaps fixedOn dual)
open K1_14_3 (SeedCover Surface RowCaps NoMovingCommon)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open scoped BigOperators Classical
def c2 : Prop := PairedMass
end
end P1_7_4
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
namespace P1_7_4_2
noncomputable section
open P1 (p)
open P1_7_4 (massQ sharedBound)
open K1_14 (Jet Shape)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 K1_14_2_2_4 Polynomial
open scoped Classical
open K1_14_2_2_4 (cancel_fixed)
open K1_14_2_2_4_1 (factor_caps)
private theorem cancellation : K1_14_2_2_4.c3 :=
  K1_14_2_2_4_3.of_children K1_14_2_2_4_3_1.proof K1_14_2_2_4_3_2.proof
theorem sections : K1_14_2_2_4.c5 :=
  K1_14_2_2_4_5.of_children K1_14_2_2_4_5_1.proof K1_14_2_2_4_5_2.proof
    K1_14_2_2_4_5_3.proof K1_14_2_2_4_5_4.proof K1_14_2_2_4_5_5.proof
private theorem scaled_le_div {d m c : ℕ} (hd : 0 < d) (h : d * m ≤ c) :
    (m : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℚ) < (d : ℚ))).mpr
  rw [mul_comm]
  exact_mod_cast h
private theorem paired_stage {s t : Shape} {P Q : Jet} {A : FixedPart P s} {B : FixedPart Q t}
    (G : P0_10R_2.SharedGcd A B) (S : Finset (Ideal Ambient)) (square : Bool)
    (m r : ℕ) (k : Fin 4) (hr : 0 < r) (hrm : r ≤ m)
    (hx : seedDegree G.ordinary < p) (hz : G.ordinary.natDegree < p)
    (hdual : square = true → ∀ I ∈ S, dual I)
    (hpass : ∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧
      ¬ fixedOn A.equation I ∧ ¬ fixedOn B.equation I ∧ orderOn I P m ∧ orderOn I Q m) :
    massQ S k ≤ sharedBound s t (seedDegree G.ordinary) G.ordinary.natDegree r m square k := by
  let x := seedDegree G.ordinary
  let z := G.ordinary.natDegree
  let n := m + 1 - r
  let d := if square || (k == 3) then n^2 else n
  have hn : 0 < n := by dsimp [n]; omega
  have hd : 0 < d := by
    unfold d
    split
    · exact Nat.pow_pos hn
    · exact hn
  have hg : 0 < highScale r k := by
    fin_cases k <;> first | exact hr | exact Nat.pow_pos hr
  have hh : highScale r k * mass (S.filter (HighOn G.ordinary r)) k ≤ highCap x z k := by
    apply K1_14_2_2R.high_graph_mass K1_14_2_2_4_4.proof sections G.ordinary P Q
      _ r G.ordinary_ne hz hr
    · refine ⟨fixedIncl A.equation * G.left, G.left_factor.trans ?_⟩
      ring
    · refine ⟨fixedIncl B.equation * G.right, G.right_factor.trans ?_⟩
      ring
    intro I hI
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hI
    exact ⟨(hpass I hm).1, (hpass I hm).2.1, hf⟩
  have hl : d * mass (S.filter fun I => ¬ HighOn G.ordinary r I) k ≤
      pairCap (residualShape s x z) (residualShape t x z) k := by
    apply sections G.left G.right _ _ _ k d G.left_ne G.right_ne G.relativelyPrime
      (min_le_right _ _) (min_le_right _ _) G.left_caps G.right_caps hd
    intro I hI
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hI
    obtain ⟨ha, _, hA, hB, hP, hQ⟩ := hpass I hm
    rw [G.left_factor] at hP
    rw [G.right_factor] at hQ
    have hlP := cancellation G.ordinary G.left I m r G.ordinary_ne hx hz ha hr hrm hf
      (cancel_fixed ha.prime _ _ m hA hP)
    have hlQ := cancellation G.ordinary G.right I m r G.ordinary_ne hx hz ha hr hrm hf
      (cancel_fixed ha.prime _ _ m hB hQ)
    have hlen := K1_14_2_2_4_4.proof G.left G.right I ha n hn hlP hlQ
    refine ⟨ha, fun hdegree => ?_⟩
    by_cases hIdual : dual I
    · rw [ite_eq_left hIdual] at hlen
      apply le_trans _ hlen
      apply Nat.cast_le.mpr
      unfold d
      split
      · exact le_rfl
      · simpa only [pow_two, mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    · have hs : square = false := Bool.eq_false_iff.mpr fun he => hIdual (hdual he I hm)
      have hk : k ≠ 3 := fun he => hIdual (show 0 < sectionDegree I 3 by
        rw [← he]
        exact Nat.pos_of_ne_zero hdegree)
      simpa [d, hs, hk, hIdual] using hlen
  have hadd : mass (S.filter (HighOn G.ordinary r)) k +
      mass (S.filter fun I => ¬ HighOn G.ordinary r I) k = mass S k :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (mass S k : ℚ) ≤ (highCap x z k : ℚ) / highScale r k +
    (pairCap (residualShape s x z) (residualShape t x z) k : ℚ) / d
  rw [← hadd, Nat.cast_add]
  exact add_le_add (scaled_le_div hg hh) (scaled_le_div hd hl)
theorem paired_thresholds (s t : Shape) (m : ℕ) (square : Bool) (P Q : Jet)
    (hsB : s.B < p) (hsU : s.U < p) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPs : RowCaps P s) (hQt : RowCaps Q t) (hno : K1_14_3.NoMovingCommon P Q)
    (A : FixedPart P s) (B : FixedPart Q t) (S : Finset (Ideal Ambient))
    (hdual : square = true → ∀ I ∈ S, dual I)
    (hpass : ∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧
      ¬ fixedOn A.equation I ∧ ¬ fixedOn B.equation I ∧ orderOn I P m ∧ orderOn I Q m) :
    ∃ x ≤ P1_7_4.pairMinSeed s t, ∃ z ≤ P1_7_4.pairMinOrdinate s t,
      ∀ r, 0 < r → r ≤ m → ∀ k, massQ S k ≤ sharedBound s t x z r m square k := by
  obtain ⟨G⟩ := P0_10R_2.sharedGcd A B hP hQ hPs hQt hno
  obtain ⟨hU, hB, _⟩ := factor_caps hQ G.ordinary_ne hQt G.right_factor
  refine ⟨seedDegree G.ordinary, le_min G.seed_le hU, G.ordinary.natDegree,
    le_min G.ordinate_le hB, ?_⟩
  intro r hr hrm k
  exact paired_stage G S square m r k hr hrm (G.seed_le.trans_lt hsU)
    (G.ordinate_le.trans_lt hsB) hdual hpass
end
end P1_7_4_2
end
section
set_option maxHeartbeats 1000000
namespace P1_7_4_2
noncomputable section
open P1_7_4 (pairMinSeed pairMinOrdinate cornerBound sharedBound)
open K1_14 (Shape)
open K1_14_2_2_4 (highCap highScale pairCap residualShape)
private theorem at_endpoints {F : ℕ → ℚ} {l x u : ℕ} {a b c M : ℚ}
    (hl : l ≤ x) (hu : x ≤ u) (ha : 0 ≤ a)
    (hF : ∀ y, l ≤ y → y ≤ u → F y = a * (y : ℚ)^2 + b * (y : ℚ) + c)
    (hL : F l ≤ M) (hU : F u ≤ M) : F x ≤ M := by
  have hl' : (l : ℚ) ≤ x := by exact_mod_cast hl
  have hu' : (x : ℚ) ≤ u := by exact_mod_cast hu
  have hchord := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu'))
  rw [hF x hl hu]
  rw [hF l le_rfl (hl.trans hu)] at hL
  rw [hF u (hl.trans hu) le_rfl] at hU
  by_cases hs : 0 ≤ a * ((l : ℚ) + u) + b
  · have h := mul_nonneg hs (sub_nonneg.mpr hu')
    linarith only [hU, hchord, h]
  · have h := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (sub_nonneg.mpr hl')
    linarith only [hL, hchord, h]
private def sectionBound (s t : Shape) (a b : ℚ) (k : Fin 4) (x z : ℕ) : ℚ :=
  a * (highCap x z k : ℚ) + b * (pairCap (residualShape s x z) (residualShape t x z) k : ℚ)
private theorem cast_trapezoid (B C J E : ℕ) (hJ : J ≤ B) :
    ((B * E + C * J - J * E : ℕ) : ℚ) =
      (B : ℚ) * E + (C : ℚ) * J - (J : ℚ) * E := by
  have h := (Nat.mul_le_mul_right E hJ).trans (Nat.le_add_right (B * E) (C * J))
  simp only [Nat.cast_sub h, Nat.cast_add, Nat.cast_mul]
private theorem seed_endpoints (s t : Shape) {a b M : ℚ} (hb : 0 ≤ b)
    {x z : ℕ} (hz : z ≤ pairMinOrdinate s t) (hsJ : s.J ≤ s.B) (htJ : t.J ≤ t.B)
    (h0 : sectionBound s t a b 0 0 0 ≤ M)
    (hZ : sectionBound s t a b 0 0 (pairMinOrdinate s t) ≤ M)
    (hC : sectionBound s t a b 0 0 (min (s.B-s.J) (t.B-t.J)) ≤ M) :
    sectionBound s t a b 0 x z ≤ M := by
  let C := min (s.B-s.J) (t.B-t.J)
  let limit := pairMinOrdinate s t
  let F (y : ℕ) := sectionBound s t a b 0 0 y
  have hcS : C ≤ s.B-s.J := min_le_left _ _
  have hcT : C ≤ t.B-t.J := min_le_right _ _
  change F z ≤ M
  by_cases hlow : z ≤ C
  · refine at_endpoints (F := F) (l := 0) (u := C) (a := 0)
      (b := a - b * ((s.J : ℚ) + t.J))
      (c := b * ((s.B : ℚ) * t.J + (t.B : ℚ) * s.J - (s.J : ℚ) * t.J))
      (Nat.zero_le z) hlow le_rfl ?_ h0 hC
    intro y _ hy
    have hsj : s.J ≤ s.B-y := by omega
    have htj : t.J ≤ t.B-y := by omega
    change a * (y : ℚ) + b * (((s.B-y) * min t.J (t.B-y) +
      (t.B-y) * min s.J (s.B-y) - min s.J (s.B-y) * min t.J (t.B-y) : ℕ) : ℚ) = _
    rw [min_eq_left hsj, min_eq_left htj, cast_trapezoid _ _ _ _ hsj,
      Nat.cast_sub (show y ≤ s.B by omega), Nat.cast_sub (show y ≤ t.B by omega)]
    ring
  · refine at_endpoints (F := F) (l := C) (u := limit) (a := b)
      (b := a - b * ((s.B : ℚ) + t.B)) (c := b * (s.B : ℚ) * t.B)
      (by omega) hz hb ?_ hC hZ
    intro y hy hyZ
    have hyS := hyZ.trans (min_le_left s.B t.B)
    have hyT := hyZ.trans (min_le_right s.B t.B)
    change a * (y : ℚ) + b * (((s.B-y) * min t.J (t.B-y) +
      (t.B-y) * min s.J (s.B-y) - min s.J (s.B-y) * min t.J (t.B-y) : ℕ) : ℚ) = _
    rw [cast_trapezoid _ _ _ _ (min_le_right _ _)]
    rcases min_choice (s.B-s.J) (t.B-t.J) with hc | hc
    · have hj : s.B-y ≤ s.J := by change min (s.B-s.J) (t.B-t.J) ≤ y at hy; omega
      rw [min_eq_right hj, Nat.cast_sub hyS, Nat.cast_sub hyT]
      ring
    · have hj : t.B-y ≤ t.J := by change min (s.B-s.J) (t.B-t.J) ≤ y at hy; omega
      rw [min_eq_right hj, Nat.cast_sub hyS, Nat.cast_sub hyT]
      ring
private theorem ordinate_endpoints (s t : Shape) {a b M : ℚ} (hb : 0 ≤ b)
    {x z : ℕ} (hx : x ≤ pairMinSeed s t) (hsJ : s.J ≤ s.B) (htJ : t.J ≤ t.B)
    (h0 : sectionBound s t a b 1 0 0 ≤ M)
    (hX : sectionBound s t a b 1 (pairMinSeed s t) 0 ≤ M) :
    sectionBound s t a b 1 x z ≤ M := by
  have hmono : sectionBound s t a b 1 x z ≤ sectionBound s t a b 1 x 0 := by
    change a * (x : ℚ) + b * (((s.U-x) * min t.J (t.B-z) +
      (t.U-x) * min s.J (s.B-z) : ℕ) : ℚ) ≤ a * (x : ℚ) +
      b * (((s.U-x) * min t.J (t.B-0) + (t.U-x) * min s.J (s.B-0) : ℕ) : ℚ)
    simp only [Nat.sub_zero, min_eq_left hsJ, min_eq_left htJ]
    apply add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
    exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left _ _))
      (Nat.mul_le_mul_left _ (min_le_left _ _))
  apply hmono.trans
  refine at_endpoints (F := fun y => sectionBound s t a b 1 y 0)
    (l := 0) (u := pairMinSeed s t) (a := 0)
    (b := a - b * ((t.J : ℚ) + s.J)) (c := b * ((s.U : ℚ) * t.J + (t.U : ℚ) * s.J))
    (Nat.zero_le x) hx le_rfl ?_ h0 hX
  intro y _ hy
  change a * (y : ℚ) + b * (((s.U-y) * min t.J (t.B-0) +
    (t.U-y) * min s.J (s.B-0) : ℕ) : ℚ) = _
  simp only [Nat.sub_zero, min_eq_left hsJ, min_eq_left htJ, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
    Nat.cast_sub (hy.trans (min_le_right s.U t.U))]
  ring
private theorem mixed_endpoints (s t : Shape) {a b M : ℚ} {x z : ℕ}
    (hx : x ≤ pairMinSeed s t) (hz : z ≤ pairMinOrdinate s t)
    (hC : ∀ y, (y = 0 ∨ y = pairMinSeed s t) → ∀ w,
      (w = 0 ∨ w = pairMinOrdinate s t) → sectionBound s t a b 2 y w ≤ M) :
    sectionBound s t a b 2 x z ≤ M := by
  have hform (y w : ℕ) (hy : y ≤ pairMinSeed s t) (hw : w ≤ pairMinOrdinate s t) :
      sectionBound s t a b 2 y w =
        a * (2 * (y : ℚ) * (w : ℚ)) +
          b * (((s.U : ℚ)-y) * ((t.B : ℚ)-w) + ((t.U : ℚ)-y) * ((s.B : ℚ)-w)) := by
    change a * ((2*y*w : ℕ) : ℚ) +
      b * (((s.U-y) * (t.B-w) + (t.U-y) * (s.B-w) : ℕ) : ℚ) = _
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
      Nat.cast_sub (hy.trans (min_le_right s.U t.U)),
      Nat.cast_sub (hw.trans (min_le_left s.B t.B)),
      Nat.cast_sub (hw.trans (min_le_right s.B t.B))]
  have hxCorner (y : ℕ) (hy : y = 0 ∨ y = pairMinSeed s t) :
      sectionBound s t a b 2 y z ≤ M := by
    have hy' : y ≤ pairMinSeed s t := hy.elim (fun h => h ▸ Nat.zero_le _) (fun h => h ▸ le_rfl)
    refine at_endpoints (F := sectionBound s t a b 2 y)
      (l := 0) (u := pairMinOrdinate s t) (a := 0)
      (b := 2 * a * y - b * (((s.U : ℚ)-y) + ((t.U : ℚ)-y)))
      (c := b * (((s.U : ℚ)-y) * t.B + ((t.U : ℚ)-y) * s.B))
      (Nat.zero_le z) hz le_rfl ?_ (hC y hy 0 (Or.inl rfl)) (hC y hy _ (Or.inr rfl))
    intro w _ hw
    rw [hform y w hy' hw]
    ring
  refine at_endpoints (F := fun y => sectionBound s t a b 2 y z)
    (l := 0) (u := pairMinSeed s t) (a := 0)
    (b := 2 * a * z - b * (((t.B : ℚ)-z) + ((s.B : ℚ)-z)))
    (c := b * ((s.U : ℚ) * ((t.B : ℚ)-z) + (t.U : ℚ) * ((s.B : ℚ)-z)))
    (Nat.zero_le x) hx le_rfl ?_ (hxCorner 0 (Or.inl rfl)) (hxCorner _ (Or.inr rfl))
  intro y _ hy
  rw [hform y z hy hz]
  ring
private theorem jet_endpoints (s t : Shape) {a b M : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x z : ℕ} (hx : x ≤ pairMinSeed s t)
    (h0 : sectionBound s t a b 3 0 0 ≤ M)
    (hX : sectionBound s t a b 3 (pairMinSeed s t) 0 ≤ M) :
    sectionBound s t a b 3 x z ≤ M := by
  change sectionBound s t a b 3 x 0 ≤ M
  refine at_endpoints (F := fun y => sectionBound s t a b 3 y 0)
    (l := 0) (u := pairMinSeed s t) (a := a+b)
    (b := -b * ((s.U : ℚ) + t.U)) (c := b * (s.U : ℚ) * t.U)
    (Nat.zero_le x) hx (add_nonneg ha hb) ?_ h0 hX
  intro y _ hy
  change a * ((y*y : ℕ) : ℚ) + b * (((s.U-y) * (t.U-y) : ℕ) : ℚ) = _
  simp only [Nat.cast_mul, Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
    Nat.cast_sub (hy.trans (min_le_right s.U t.U))]
  ring
private theorem foldMax_ge {w : ℚ} (L : List ℚ) (init : ℚ)
    (h : w ≤ init ∨ w ∈ L) : w ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => exact h.resolve_right List.not_mem_nil
  | cons v L ih =>
    apply ih
    rcases h with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr h
private def ordinateCorners (s t : Shape) : List ℕ :=
  [0, pairMinOrdinate s t, min (pairMinOrdinate s t) (s.B-s.J),
    min (pairMinOrdinate s t) (t.B-t.J)]
private theorem first_break_mem (s t : Shape) :
    min (s.B-s.J) (t.B-t.J) ∈ ordinateCorners s t := by
  let c := min (s.B-s.J) (t.B-t.J)
  have hc : c ≤ pairMinOrdinate s t :=
    le_min ((min_le_left _ _).trans (Nat.sub_le ..)) ((min_le_right _ _).trans (Nat.sub_le ..))
  rcases min_choice (s.B-s.J) (t.B-t.J) with h | h
  · have he := min_eq_right (show s.B-s.J ≤ pairMinOrdinate s t from h ▸ hc)
    simp [ordinateCorners, h, he]
  · have he := min_eq_right (show t.B-t.J ≤ pairMinOrdinate s t from h ▸ hc)
    simp [ordinateCorners, h, he]
theorem shared_le_corner (s t : Shape) {x z r m : ℕ} (square : Bool) (k : Fin 4)
    (hx : x ≤ pairMinSeed s t) (hz : z ≤ pairMinOrdinate s t)
    (hsJ : s.J ≤ s.B) (htJ : t.J ≤ t.B) :
    sharedBound s t x z r m square k ≤ cornerBound s t r m square k := by
  let a : ℚ := (highScale r k : ℚ)⁻¹
  let n := m + 1 - r
  let d := if square || (k == 3) then n^2 else n
  let b : ℚ := (d : ℚ)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hb : 0 ≤ b := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hEq (y w : ℕ) : sharedBound s t y w r m square k = sectionBound s t a b k y w := by
    simp only [sharedBound, sectionBound, a, b, d, n, div_eq_mul_inv, mul_comm]
  have hcorner (y w : ℕ) (hy : y = 0 ∨ y = pairMinSeed s t) (hw : w ∈ ordinateCorners s t) :
      sectionBound s t a b k y w ≤ cornerBound s t r m square k := by
    rw [← hEq]
    apply foldMax_ge
    refine Or.inr (List.mem_flatMap.mpr ⟨y, ?_, List.mem_map.mpr ⟨w, hw, rfl⟩⟩)
    exact hy.elim (fun h => by simp [h]) (fun h => by simp [h])
  rw [hEq]
  have h0 : 0 ∈ ordinateCorners s t := by simp [ordinateCorners]
  have hZ : pairMinOrdinate s t ∈ ordinateCorners s t := by simp [ordinateCorners]
  fin_cases k
  · exact seed_endpoints s t hb hz hsJ htJ (hcorner 0 0 (Or.inl rfl) h0)
      (hcorner 0 _ (Or.inl rfl) hZ) (hcorner 0 _ (Or.inl rfl) (first_break_mem s t))
  · exact ordinate_endpoints s t hb hx hsJ htJ (hcorner 0 0 (Or.inl rfl) h0)
      (hcorner _ 0 (Or.inr rfl) h0)
  · exact mixed_endpoints s t hx hz (fun y hy w hw =>
      hcorner y w hy (hw.elim (fun h => h ▸ h0) (fun h => h ▸ hZ)))
  · exact jet_endpoints s t ha hb hx (hcorner 0 0 (Or.inl rfl) h0)
      (hcorner _ 0 (Or.inr rfl) h0)
end
end P1_7_4_2
end
section
namespace P1_7_4_2
open P1_7_4 (pairedCap cornerBound)
private theorem le_foldMin (v : ℚ) (f : ℕ → ℚ) (L : List ℕ) (init : ℚ)
    (hi : v ≤ init) (h : ∀ j ∈ L, v ≤ f j) :
    v ≤ L.foldl (fun a j => min a (f j)) init := by
  induction L generalizing init with
  | nil => exact hi
  | cons j L ih =>
    exact ih _ (le_min hi (h j (List.mem_cons_self ..)))
      (fun i hii => h i (List.mem_cons_of_mem _ hii))
theorem proof : P1_7_4.c2 := by
  intro s t r square P Q _ _ hsB _ hsU _ hsJ htJ hP hQ hPs hQt hno A B S hdual hpass k
  let m := r + 1
  obtain ⟨x, hx, z, hz, ht⟩ :=
    paired_thresholds s t m square P Q hsB hsU hP hQ hPs hQt hno A B S hdual hpass
  have bound (j : ℕ) (hj : j < m) :
      P1_7_4.massQ S k ≤ cornerBound s t (j+1) m square k :=
    (ht (j+1) (Nat.succ_pos _) hj k).trans (shared_le_corner s t square k hx hz hsJ htJ)
  change _ ≤ pairedCap s t r square k
  unfold pairedCap
  exact le_foldMin _ _ _ _ (bound 0 (Nat.succ_pos _))
    (fun j hj => bound j (List.mem_range.mp hj))
end P1_7_4_2
end
section
namespace P1_7_4_1
noncomputable section
open P1 (K p)
open K1_14 (Jet Shape Seeds FX graphEval seedHasse)
open K1_14_2 (Ambient CoordinateRing ODE OnJet fixedAt)
open K1_14_2_2 (Fits RowCaps)
open K1_14_2_2_2 (FiniteSections residualBudget ordinaryBudget)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open scoped BigOperators
def SectionGeometry (S : Finset (Ideal Ambient)) : Prop :=
  ∀ I ∈ S, I.IsPrime ∧ ringKrullDim (CoordinateRing I) = 2 ∧ I.height = 2 ∧ FiniteSections I
def factorDegree (D : Jet) : Fin 3 → ℕ :=
  ![jetDegree D, D.natDegree, seedDegree D]
def factorMass (D : Finset Jet) (j : Fin 3) : ℕ :=
  ∑ f ∈ D, factorDegree f j
def IntroHasse : Prop :=
  ∀ (s : Shape) (P : Jet), RowCaps P s →
    ∀ j a, RowCaps (seedHasse j a P) s
end
end P1_7_4_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1200000
namespace P1_7_4_1
noncomputable section
open P1 (K p)
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 K1_14_3_2 Polynomial
open K1_14_3 (SeedCover joinCovers joinCovers_degree joinCovers_points joinCovers_covers)
open scoped BigOperators Classical
open P0_10R_1 (section_bound seed_projection component_height ordinary_cover)
theorem proper_cover {P Q : Jet} (hp : ProperPair P Q) {s t : Shape}
    (hs : s.J ≤ s.B) (ht : t.J ≤ t.B) (hP : RowCaps P s) (hQ : RowCaps Q t) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ Fits S (residualBudget s t) ∧
      ∀ z R, jetAt P z R = 0 → jetAt Q z R = 0 → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨S, hS, hcover⟩ := K1_14_2_2_2_3.proof _ _ hp
  obtain ⟨hfinite, hfits⟩ := section_bound _ _ hp s t hs ht hP hQ S hS
  refine ⟨S, ?_, hfits, hcover⟩
  intro I hI
  obtain ⟨hprime, hdim, hrow, hcut⟩ := hS I hI
  exact ⟨hprime, hdim, component_height hp hprime hdim hrow hcut, hfinite I hI⟩
theorem ordinary_component_cover (f : Equation) (hi : Irreducible f)
    (hd : 0 < f.natDegree) (hp : f.natDegree < p) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      Fits S (ordinaryBudget (ordinarySeedDegree f) f.natDegree) ∧
      ∀ z R, atMark f z R = 0 → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨S, hS, hf, hc⟩ := ordinary_cover f hi hd hp
  exact ⟨S, fun I hI => ⟨(hS I hI).1, (hS I hI).2.1, (hS I hI).2.2.1,
    (hS I hI).2.2.2.1⟩, hf, hc⟩
theorem collect {α : Type*} (D : Finset α)
    (budget : α → Fin 4 → ℕ) (T : α → K → (Polynomial K) → Prop)
    (h : ∀ d ∈ D, ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ Fits S (budget d) ∧
      ∀ z R, T d z R → ∃ I ∈ S, OnJet I z R) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧ Fits S (fun k => ∑ d ∈ D, budget d k) ∧
      ∀ d ∈ D, ∀ z R, T d z R → ∃ I ∈ S, OnJet I z R := by
  classical
  let C (d : α) := if hd : d ∈ D then Classical.choose (h d hd) else ∅
  have hC (d : α) (hd : d ∈ D) :
      SectionGeometry (C d) ∧ Fits (C d) (budget d) ∧
      ∀ z R, T d z R → ∃ I ∈ C d, OnJet I z R := by
    simpa only [C, dite_eq_left hd] using Classical.choose_spec (h d hd)
  refine ⟨D.biUnion C, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨d, hd, hi⟩ := Finset.mem_biUnion.mp hI
    exact (hC d hd).1 I hi
  · intro k
    exact (sum_biUnion_le D C (fun I => sectionDegree I k)).trans
      (Finset.sum_le_sum fun d hd => (hC d hd).2.1 k)
  · intro d hd z R hr
    obtain ⟨I, hI, hone⟩ := (hC d hd).2.2 z R hr
    exact ⟨I, Finset.mem_biUnion.mpr ⟨d, hd, hI⟩, hone⟩
end
end P1_7_4_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1200000
namespace P1_7_4_1
noncomputable section
open P1 (K p)
open P1_7_4 (degreeVector)
open K1_14 K1_14_2 K1_14_2_2 K1_14_3_2 Polynomial UniqueFactorizationMonoid
open K1_14_2_2_2_1 (extractSeed rowCaps_iff jetDegree seedDegree seedDegree_le jetDegree_mul seedDegree_mul seedDegree_seed jetDegree_C)
open K1_14_2_1_1 (view exists_view_degree_pos view_seedHasse view_degree_le OtherSeed)
open K1_14_3_2_1 (seedToJet markEval_fixed markEval_seed)
open K1_14_3 (fixedEmbedding)
open scoped BigOperators Classical
open K1_14_2_2_2_1 (seedContent_cap divisor_caps)
open K1_14_2_2_2_1 (exists_fixedIncl)
open K1_14_2_1_1 (dvd_pow_of_dvd_hasse derivative_not_dvd)
structure Stripped {P : Jet} {s : Shape} (A : FixedPart P s) where
  content : Seeds
  row : Jet
  content_ne : content ≠ 0
  content_le : content.totalDegree ≤ s.U
  row_ne : row ≠ 0
  row_dvd : row ∣ P
  row_caps : RowCaps row s
  residual_eq : A.residual = C (C content) * row
  primitive : ∀ b : Seeds, C (C b) ∣ row → IsUnit b
  no_fixed : ∀ g : ODE, Irreducible (fixedIncl g) → ¬ fixedIncl g ∣ row
  covers : ∀ z S, jetAt P z S = 0 →
    graphEval z content = 0 ∨ fixedAt A.equation S = 0 ∨ jetAt row z S = 0
theorem strip {P : Jet} {s : Shape} (hP : P ≠ 0) (hc : RowCaps P s) (A : FixedPart P s) :
    Nonempty (Stripped A) := by
  have hr : A.residual ≠ 0 := fun hz => hP (by rw [A.factorization, hz, mul_zero])
  have hd : A.residual ∣ P := ⟨_, A.factorization.trans (mul_comm _ _)⟩
  obtain ⟨a, R, he, hprim⟩ := extractSeed A.residual hr
  have hm : (C (C a) * R : Jet) ≠ 0 := he ▸ hr
  have hR := (show R ∣ A.residual from ⟨_, he.trans (mul_comm _ _)⟩)
  refine ⟨⟨a, R, by simpa using left_ne_zero_of_mul hm,
    seedContent_cap hP hc ((show C (C a) ∣ A.residual from ⟨R, he⟩).trans hd),
    right_ne_zero_of_mul hm, hR.trans hd, divisor_caps hP hc (hR.trans hd),
    he, hprim, fun g hg hgR => A.stripped g hg (hgR.trans hR), ?_⟩⟩
  intro z S h
  have H := congrArg (markEval z S) (A.factorization.trans (congrArg (fixedIncl A.equation * ·) he))
  change markEval z S P = 0 at h
  rw [h, map_mul, map_mul] at H
  change 0 = markEval z S (fixedEmbedding A.equation) *
    (markEval z S (seedToJet a) * markEval z S R) at H
  rw [markEval_fixed, markEval_seed, eq_comm, mul_eq_zero, mul_eq_zero] at H
  rcases H with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
theorem factorDegree_add {P Q : Jet} (hP : P ≠ 0) (hQ : Q ≠ 0) (j : Fin 3) :
    factorDegree (P * Q) j = factorDegree P j + factorDegree Q j := by
  fin_cases j
  · exact jetDegree_mul hP hQ
  · exact natDegree_mul hP hQ
  · exact seedDegree_mul hP hQ
private theorem factorDegree_one (j : Fin 3) : factorDegree 1 j = 0 := by
  fin_cases j
  · exact jetDegree_C (1 : Equation) |>.trans natDegree_one
  · exact natDegree_one
  · exact seedDegree_seed (1 : Seeds) |>.trans MvPolynomial.totalDegree_one
theorem factorDegree_pow {P : Jet} (hP : P ≠ 0) (r : ℕ) (j : Fin 3) :
    factorDegree (P ^ r) j = r * factorDegree P j := by
  induction r with
  | zero => simp [factorDegree_one]
  | succ r ih =>
    rw [pow_succ, factorDegree_add (pow_ne_zero _ hP) hP, ih, Nat.succ_mul]
theorem factorDegree_prod {S : Finset Jet} {f : Jet → Jet} (hf : ∀ d ∈ S, f d ≠ 0) (j : Fin 3) :
    factorDegree (∏ d ∈ S, f d) j = ∑ d ∈ S, factorDegree (f d) j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [factorDegree_one]
  | insert d S hd ih =>
    have hS : ∀ e ∈ S, f e ≠ 0 := fun e he => hf e (Finset.mem_insert_of_mem he)
    rw [Finset.prod_insert hd, Finset.sum_insert hd,
      factorDegree_add (hf d (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hS), ih hS]
theorem factorDegree_dvd {P Q : Jet} (hQ : Q ≠ 0) (hd : P ∣ Q) (j : Fin 3) :
    factorDegree P j ≤ factorDegree Q j := by
  obtain ⟨T, rfl⟩ := hd
  rw [factorDegree_add (left_ne_zero_of_mul hQ) (right_ne_zero_of_mul hQ)]
  exact Nat.le_add_right _ _
theorem caps_iff (P : Jet) (s : Shape) :
    RowCaps P s ↔ ∀ j, factorDegree P j ≤ degreeVector s j := by
  rw [rowCaps_iff]
  constructor
  · rintro ⟨hB, hJ, hU⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2⟩
def ownShape (P : Jet) : Shape :=
  ⟨0, factorDegree P 0, factorDegree P 1, factorDegree P 2⟩
theorem own_caps (P : Jet) : RowCaps P (ownShape P) := by
  apply (caps_iff _ _).mpr
  intro j
  fin_cases j <;> exact le_rfl
theorem own_J_le_B {P : Jet} (hP : P ≠ 0) : (ownShape P).J ≤ (ownShape P).B := by
  have hc : (P.coeff P.natDegree).coeff P.leadingCoeff.natDegree ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
  exact (Nat.le_add_left _ _).trans ((own_caps P) _ _ hc).1
theorem factorMass_mono {D E : Finset Jet} (h : D ⊆ E) (j : Fin 3) :
    factorMass D j ≤ factorMass E j :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
structure IntroFactors (P : Jet) (D : Finset Jet) : Prop where
  factors : ∀ f ∈ D, Irreducible f ∧ f ∣ P ∧ UsesSeed f ∧
    f ∉ Set.range seedToJet ∧ f ∉ Set.range fixedEmbedding
  pairwise : (D : Set Jet).Pairwise IsRelPrime
theorem IntroFactors.mono {P : Jet} {D E : Finset Jet} (h : IntroFactors P E) (he : D ⊆ E) :
    IntroFactors P D :=
  ⟨fun f hf => h.factors f (he hf), h.pairwise.mono he⟩
theorem initial_factors {P : Jet} {s : Shape} {A : FixedPart P s} (R : Stripped A) :
    ∃ D : Finset Jet, IntroFactors P D ∧ (∀ j, factorMass D j ≤ degreeVector s j) ∧
      ∀ z S, jetAt R.row z S = 0 → ∃ f ∈ D, jetAt f z S = 0 := by
  classical
  let _ : StrongNormalizationMonoid Jet := UniqueFactorizationMonoid.strongNormalizationMonoid
  let N := normalizedFactors R.row
  let D := N.toFinset
  have hmem (f : Jet) (hf : f ∈ D) : f ∈ N := Multiset.mem_toFinset.mp hf
  have hirr (f : Jet) (hf : f ∈ D) : Irreducible f :=
    irreducible_of_normalized_factor f (hmem f hf)
  have hdvd (f : Jet) (hf : f ∈ D) : f ∣ R.row := dvd_of_mem_normalizedFactors (hmem f hf)
  have hprod : (∏ f ∈ D, f) ∣ R.row :=
    (Multiset.toFinset_prod_dvd_prod N).trans (prod_normalizedFactors R.row_ne).dvd
  refine ⟨D, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro f hf
    have hfix : f ∉ Set.range fixedEmbedding := by
      rintro ⟨g, rfl⟩
      exact R.no_fixed g (hirr _ hf) (hdvd _ hf)
    have hseed : f ∉ Set.range seedToJet := by
      rintro ⟨a, rfl⟩
      exact (hirr _ hf).not_isUnit (isUnit_C.mpr (isUnit_C.mpr (R.primitive a (hdvd _ hf))))
    exact ⟨hirr f hf, (hdvd f hf).trans R.row_dvd,
      by_contra (fun h => hfix (by
        obtain ⟨g, hg⟩ := exists_fixedIncl f h
        exact ⟨g, hg.symm⟩)), hseed, hfix⟩
  · intro f hf g hg hne
    exact (hirr f hf).isRelPrime_iff_not_dvd.mpr fun hd =>
      hne (normalizedFactors_eq_of_dvd R.row f (hmem _ hf) g (hmem _ hg) hd)
  · intro j
    calc
      _ = factorDegree (∏ f ∈ D, id f) j :=
        (factorDegree_prod (f := id) (fun f hf => (hirr f hf).ne_zero) j).symm
      _ ≤ factorDegree R.row j := factorDegree_dvd R.row_ne hprod j
      _ ≤ _ := (caps_iff _ _).mp R.row_caps j
  · intro z S hz
    change markEval z S R.row = 0 at hz
    have hm := map_dvd (markEval z S) (prod_normalizedFactors R.row_ne).symm.dvd
    change markEval z S R.row ∣ markEval z S N.prod at hm
    rw [hz, zero_dvd_iff, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hm
    obtain ⟨f, hf, he⟩ := hm
    exact ⟨f, Multiset.mem_toFinset.mpr hf, he⟩
theorem hasse_power {D R : Jet} {s : Shape} (hi : Irreducible D) (hseed : UsesSeed D)
    (hR : R ≠ 0) (hcap : RowCaps R s) (hsmall : s.U < p) {e : ℕ}
    (hall : ∀ i a, a ≤ e → D ∣ seedHasse i a R) : D^(e+1) ∣ R := by
  obtain ⟨i, hpos⟩ := exists_view_degree_pos D hseed
  have hD : D ∣ R := by
    apply (map_dvd_iff (view i)).mp
    simpa only [view_seedHasse, hasseDeriv_zero'] using
      (map_dvd_iff (view i)).mpr (hall i 0 (Nat.zero_le _))
  have hbound : (view i D).natDegree < p :=
    ((natDegree_le_of_dvd ((map_dvd_iff (view i)).mpr hD)
      ((view i).map_ne_zero_iff.mpr hR)).trans
        (view_degree_le i R s.U ((seedDegree_le _ _).mp ((rowCaps_iff _ _).mp hcap).2.2))).trans_lt hsmall
  let : CharP FX p := charP_of_injective_ringHom seedEmbedding.injective p
  let : CharP OtherSeed p := charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) FX) p
  have hirr : Irreducible (view i D) := (MulEquiv.irreducible_iff (view i)).mpr hi
  have hprime : Prime (view i D) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  apply (map_dvd_iff (view i)).mp
  rw [map_pow]
  apply dvd_pow_of_dvd_hasse hprime (derivative_not_dvd _ hpos hbound)
  intro a ha
  rw [← view_seedHasse]
  exact (map_dvd_iff (view i)).mpr (hall i a (Nat.le_of_lt_succ ha))
theorem retained_mass {P R : Jet} {D : Finset Jet} (hD : IntroFactors P D)
    {s : Shape} (hR : R ≠ 0) (hcap : RowCaps R s) (hsmall : s.U < p)
    (e : ℕ) (hall : ∀ f ∈ D, ∀ i a, a ≤ e → f ∣ seedHasse i a R) (j : Fin 3) :
    factorMass D j ≤ degreeVector s j / (e+1) := by
  have hprod : (∏ f ∈ D, f^(e+1)) ∣ R := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg hne
      exact (hD.pairwise hf hg hne).pow_left.pow_right
    · intro f hf
      exact hasse_power (hD.factors f hf).1 (hD.factors f hf).2.2.1 hR hcap hsmall (hall f hf)
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos e)).mpr
  rw [Nat.mul_comm, factorMass, Finset.mul_sum]
  calc
    _ = factorDegree (∏ f ∈ D, f^(e+1)) j := by
      rw [factorDegree_prod (fun f hf => pow_ne_zero _ (hD.factors f hf).1.ne_zero)]
      exact Finset.sum_congr rfl fun f hf =>
        (factorDegree_pow (hD.factors f hf).1.ne_zero _ j).symm
    _ ≤ factorDegree R j := factorDegree_dvd hR hprod j
    _ ≤ _ := (caps_iff _ _).mp hcap j
end
end P1_7_4_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace P1_7_4_1
noncomputable section
open P1_7_4 (introWeight introJump)
open K1_14 (Jet Shape)
open K1_14_2_2_2 (residualBudget ordinaryBudget)
open scoped BigOperators Classical
def factorTariff (s : Shape) (k : Fin 4) (f : Jet) : ℕ :=
  ∑ j, introWeight s k j * factorDegree f j
def weightedDegree (w : Fin 3 → ℕ) (D : Finset Jet) : ℕ :=
  ∑ j, w j * factorMass D j
theorem weighted_factors (w : Fin 3 → ℕ) (D : Finset Jet) :
    weightedDegree w D = ∑ f ∈ D, ∑ j, w j * factorDegree f j := by
  unfold weightedDegree factorMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
theorem residual_tariff (f : Jet) (s : Shape) (hs : s.J ≤ s.B) (k : Fin 4) :
    residualBudget (ownShape f) s k = factorTariff s k f := by
  fin_cases k
  · simp only [residualBudget, factorTariff, Fin.sum_univ_three, introWeight, ownShape]
    change factorDegree f 0*s.J + s.B*factorDegree f 1 - factorDegree f 1*s.J =
      s.J*factorDegree f 0 + (s.B-s.J)*factorDegree f 1 + 0*factorDegree f 2
    have hm := Nat.mul_le_mul_right (factorDegree f 1) hs
    rw [Nat.mul_comm (factorDegree f 1) s.J, Nat.add_sub_assoc hm, ← Nat.sub_mul]
    ring
  · change _ = ∑ j, introWeight s 1 j * factorDegree f j
    rw [Fin.sum_univ_three]
    change factorDegree f 2*s.J + s.U*factorDegree f 1 =
      0*factorDegree f 0 + s.U*factorDegree f 1 + s.J*factorDegree f 2
    ring
  · change _ = ∑ j, introWeight s 2 j * factorDegree f j
    rw [Fin.sum_univ_three]
    change factorDegree f 2*s.B + s.U*factorDegree f 0 =
      s.U*factorDegree f 0 + 0*factorDegree f 1 + s.B*factorDegree f 2
    ring
  · change _ = ∑ j, introWeight s 3 j * factorDegree f j
    rw [Fin.sum_univ_three]
    change factorDegree f 2*s.U = 0*factorDegree f 0 + 0*factorDegree f 1 + s.U*factorDegree f 2
    ring
theorem tariff_step {D T : Finset Jet} (hT : T ⊆ D) (cap old : Fin 3 → ℕ)
    (s : Shape) (k : Fin 4) (hcap : ∀ j, factorMass D j ≤ cap j) :
    (∑ f ∈ D \ T, factorTariff s k f) +
      weightedDegree (fun j => max (old j) (introWeight s k j)) T ≤
      weightedDegree old D + introJump cap old s k := by
  classical
  let w := fun j => max (old j) (introWeight s k j)
  have hadd (j : Fin 3) : old j + (w j-old j) = w j :=
    Nat.add_sub_of_le (le_max_left _ _)
  calc
    _ ≤ weightedDegree w (D \ T) + weightedDegree w T := by
      apply Nat.add_le_add_right
      rw [weighted_factors]
      exact Finset.sum_le_sum fun f _ =>
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (le_max_right _ _)
    _ = weightedDegree w D := by
      simp only [weighted_factors]
      exact Finset.sum_sdiff hT
    _ = weightedDegree old D + ∑ j, (w j-old j) * factorMass D j := by
      unfold weightedDegree
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← Nat.add_mul, hadd]
    _ ≤ _ := Nat.add_le_add_left
      (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hcap j)) _
theorem ordinary_charge (D : Finset Jet) (cap : Fin 3 → ℕ)
    (hcap : ∀ j, factorMass D j ≤ cap j) (k : Fin 4) :
    (∑ f ∈ D, ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) ≤
      ordinaryBudget (cap 2) (cap 0) k := by
  fin_cases k
  · exact hcap 0
  · exact hcap 2
  · change (∑ f ∈ D, 2 * factorDegree f 2 * factorDegree f 0) ≤ 2 * cap 2 * cap 0
    calc
      _ ≤ ∑ f ∈ D, 2 * factorDegree f 2 * cap 0 := by
        exact Finset.sum_le_sum fun f hf => Nat.mul_le_mul_left _
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (hcap 0))
      _ = (2 * factorMass D 2) * cap 0 := by rw [factorMass, Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hcap 2))
  · change (∑ f ∈ D, factorDegree f 2 * factorDegree f 2) ≤ cap 2 * cap 2
    calc
      _ ≤ ∑ f ∈ D, factorDegree f 2 * cap 2 := by
        exact Finset.sum_le_sum fun f hf => Nat.mul_le_mul_left _
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (hcap 2))
      _ = factorMass D 2 * cap 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (hcap 2)
end
end P1_7_4_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1400000
namespace P1_7_4_1
noncomputable section
open P1 (K p)
open P1_7_4 (introJump introWeight degreeVector)
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 K1_14_3_2 Polynomial
open K1_14_3 (NoMovingCommon)
open K1_14_2_2_2_1 (jetDegree_C seedDegree_C)
open scoped BigOperators Classical
open K1_14_3_2_1 (ordinary_factor)
theorem irreducible_cut {f C : Jet} (hf : Irreducible f) (hd : ¬ f ∣ C) :
    ProperPair f C :=
  ⟨hf.ne_zero, fun h => hd (h ▸ dvd_zero _), fun _ hD hDf hDC =>
    hd ((hD.associated_of_dvd hf hDf).dvd'.trans hDC)⟩
theorem terminal_piece {P Q : Jet} {t : Shape} {D : Finset Jet}
    (hD : IntroFactors P D) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q t) (hJB : t.J ≤ t.B) (hB : t.B < p) (hQ : Q ≠ 0)
    (f : Jet) (hf : f ∈ D) :
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      Fits S (fun k => factorTariff t k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) ∧
      ∀ z R, (jetAt f z R = 0 ∧ jetAt Q z R = 0) → ∃ I ∈ S, OnJet I z R := by
  obtain ⟨hi, hPf, _, hs, hfix⟩ := hD.factors f hf
  by_cases hd : f ∣ Q
  · have hv : f.natDegree = 0 := by
      by_contra h
      exact hfix (hnc f hi hPf hd (Nat.pos_of_ne_zero h))
    obtain ⟨hc, hirr, hpos⟩ := ordinary_factor hi hv hs
    have hdegrees : factorDegree f 0 = (f.coeff 0).natDegree ∧
        factorDegree f 2 = ordinarySeedDegree (f.coeff 0) :=
      ⟨(congrArg K1_14_2_2_2_1.jetDegree hc).symm.trans (jetDegree_C _),
       (congrArg K1_14_2_2_2_1.seedDegree hc).symm.trans (seedDegree_C _)⟩
    have hsmall : (f.coeff 0).natDegree < p := by
      rw [← hdegrees.1]
      exact ((factorDegree_dvd hQ hd 0).trans ((caps_iff _ _).mp hQc 0)).trans_lt hB
    obtain ⟨S, hG, hF, hC⟩ := ordinary_component_cover _ hirr hpos hsmall
    refine ⟨S, hG, fun k => (hF k).trans ?_, fun z R h => hC z R ?_⟩
    · rw [hdegrees.1, hdegrees.2]
      exact Nat.le_add_left _ _
    · have hz := h.1
      rw [← hc] at hz
      simpa [jetAt, atMark] using hz
  · obtain ⟨S, hG, hF, hC⟩ :=
      proper_cover (irreducible_cut hi hd) (own_J_le_B hi.ne_zero) hJB (own_caps f) hQc
    refine ⟨S, hG, fun k => (hF k).trans ?_, fun z R h => hC z R h.1 h.2⟩
    rw [residual_tariff f t hJB]
    exact Nat.le_add_right _ _
end
end P1_7_4_1
end
section
set_option backward.isDefEq.respectTransparency false
namespace P1_7_4_1
def c2 : Prop := IntroHasse
end P1_7_4_1
end
section
set_option backward.isDefEq.respectTransparency false
namespace P1_7_4_1_2
open K1_14 (FX Seeds Jet seedHasse)
open K1_14_1_3 (translation seedCoeff mapCoeffs mapCoeffs_coeff)
private theorem seedCoeff_totalDegree (i : Fin 2) (r : ℕ) (P : Seeds) :
    (seedCoeff i r P).totalDegree ≤ P.totalDegree := by
  classical
  let g : Fin 2 → MvPolynomial (Option (Fin 2)) FX :=
    fun j => MvPolynomial.X (some j) + if j = i then MvPolynomial.X none else 0
  let f : Seeds →ₐ[FX] MvPolynomial (Option (Fin 2)) FX := MvPolynomial.aeval g
  have htrans : translation i = (MvPolynomial.optionEquivLeft FX (Fin 2)).toAlgHom.comp f := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i <;> simp [translation, f, g, hj]
  have hg (j : Fin 2) : (g j).totalDegree ≤ 1 := by
    by_cases hj : j = i
    · simpa [g, hj] using (MvPolynomial.totalDegree_add
        (MvPolynomial.X (some j) : MvPolynomial (Option (Fin 2)) FX)
        (MvPolynomial.X none))
    · simp [g, hj]
  have hf : (f P).totalDegree ≤ P.totalDegree := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro m hm
    change (MvPolynomial.aeval g (MvPolynomial.monomial m (P.coeff m))).totalDegree ≤ _
    rw [MvPolynomial.aeval_monomial]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (MvPolynomial.le_totalDegree hm)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m j) (hg j))
  change ((translation i P).coeff r).totalDegree ≤ _
  rw [htrans]
  exact (MvPolynomial.totalDegree_coeff_optionEquivLeft_le FX (Fin 2) (f P) r).trans hf
private theorem seedHasse_coeff (i : Fin 2) (r : ℕ) (P : Jet) (j k : ℕ) :
    ((seedHasse i r P).coeff j).coeff k = seedCoeff i r ((P.coeff j).coeff k) := by
  change ((mapCoeffs (mapCoeffs (seedCoeff i r)) P).coeff j).coeff k = _
  rw [mapCoeffs_coeff, mapCoeffs_coeff]
theorem proof : P1_7_4_1.c2 := by
  intro s P hP i r j k hc
  rw [seedHasse_coeff] at hc ⊢
  have hsource : (P.coeff j).coeff k ≠ 0 := by
    intro hz
    exact hc (by rw [hz, map_zero])
  obtain ⟨hB, hJ, hU⟩ := hP j k hsource
  exact ⟨hB, hJ, (seedCoeff_totalDegree i r _).trans hU⟩
end P1_7_4_1_2
end
section
namespace P1_7_4_3
noncomputable section
open Polynomial Finset
open P1 (K I node)
open K1_13 (Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_3_6 (totalCap topCap)
def mix (b j : ℕ) (a v : ℚ) : ℚ := (↑(b-j : ℕ) : ℚ) * v + j * a
theorem mix_eq {b j : ℕ} (h : j ≤ b) (a v : ℚ) :
    mix b j a v = (b : ℚ) * v + j * (a-v) := by
  unfold mix
  rw [Nat.cast_sub h]
  ring
theorem cast_mixed {b j a v : ℕ} (h : j ≤ b) (hv : v ≤ a) :
    (MvPolynomial.cappedDegreeMixedVolume b j a v : ℚ) = mix b j a v := by
  rw [MvPolynomial.cappedDegreeMixedVolume_eq h hv, mix]
  push_cast
  rfl
end
end P1_7_4_3
end
section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace P1_7_4_3
noncomputable section
open Polynomial PolynomialDifferential
open P1 (K I node p)
open K1_13 (Row Geom extend embed atJet)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14 (seedEmbedding)
open K1_14_3_6 (power totalCap topCap)
open scoped BigOperators
open K1_14_3_6_2 (specialization_flatten eval_at_center)
private theorem solution_taylor {f : Row 2} {S : (Polynomial K)} {d : ℕ}
    (hd : d < p) (hS : RegularAt 1 f (extend S)) :
    MvPolynomial.aeval (marked (extend S)) (initialJetSeparant center (chart f)) ≠ 0 ∧
    ∀ j ≤ d, rationalTaylorCoefficient center (chart f) (marked (extend S)) j =
      (Polynomial.taylor center (S.map seedEmbedding)).coeff j := by
  let P := (extend S).map constants
  have hsol : differentialSpecialization (chart f) P = 0 := by
    change differentialSpecialization (chart f) ((extend S).map constants) = 0
    rw [chart, ← map_differentialSpecialization, K1_14_3_6_2.specialization_flatten, hS.1, Polynomial.map_zero]
  have hsf : differentialSpecialization (PolynomialDifferential.separant (flatten f) 1) (extend S) ≠ 0 := by
    change differentialSpecialization
      (MvPolynomial.pderiv (some 1) ((MvPolynomial.optionEquivRight Geom (Fin 2)).symm f)) _ ≠ 0
    rw [← MvPolynomial.optionEquivRight_symm_pderiv]
    exact (K1_14_3_6_2.specialization_flatten (MvPolynomial.pderiv 1 f) _).substr hS.2
  have hsep : jetEvaluation (PolynomialDifferential.separant (chart f) (Fin.last 1))
      center (marked (extend S)) ≠ 0 := by
    change jetEvaluation (PolynomialDifferential.separant (chart f) 1) center (marked (extend S)) ≠ 0
    rw [marked, ← eval_differentialSpecialization, chart, ← map_separant,
      ← map_differentialSpecialization, K1_14_3_6_2.eval_at_center]
    exact fun he => hsf (toCenter_inj (he.trans (map_zero _).symm))
  refine ⟨by rwa [aeval_initialJetSeparant], ?_⟩
  have hcharG : CharP Geom p := charP_of_injective_ringHom embed.injective p
  have : CharP CenterField p := charP_of_injective_ringHom constants.injective p
  have hP : P = S.map seedEmbedding := by
    change (extend S).map constants = _
    rw [Polynomial.map_map]
    rfl
  intro j hj
  rw [← hP]
  refine rationalTaylorCoefficient_eq_solution center (chart f) P hsol hsep j (fun i hi ht => ?_)
  rw [Nat.choose_one_right]
  intro hz
  exact (not_le_of_gt ((ht.trans hj).trans_lt hd))
    (Nat.le_of_dvd (by omega : 0 < i) ((CharP.cast_eq_zero_iff CenterField p i).mp hz))
private theorem short_numerator_bound (f : Row 2) {B J t : ℕ} (hJ : 0 < J)
    (hB : f.totalDegree ≤ B) (hj : f.degreeOf 1 ≤ J) (j : Fin (t+1)) :
    commonTaylorNumerator center (chart f) (power t) j ∈
      MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 (totalCap t B) (topCap t B J) := by
  let Q := chart f
  let N := commonTaylorNumerator center Q (power t) j
  have hτ : TaylorExponentSufficient 1 (t+1) (power t) :=
    taylorExponentSufficient_firstOrder_tight t
  have htot : N.totalDegree ≤ totalCap t B :=
    (totalDegree_commonTaylorNumerator_le center Q (hτ j)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ((chart_degree f).trans hB) 1)) 1)
  exact mem_capped _ htot (le_min
    ((MvPolynomial.degreeOf_le_totalDegree _ _).trans htot)
    ((degreeOf_commonTaylorNumerator_firstOrder_le center Q J (t+1) (power t) hτ
      ((chart_top f).trans hj) j).trans (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _)))
private theorem short_denominator_bound (f : Row 2) {B J t : ℕ}
    (hB : f.totalDegree ≤ B) (hj : f.degreeOf 1 ≤ J) :
    initialJetSeparant center (chart f) ^ power t ∈
      MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 (totalCap t B) (topCap t B J) := by
  let Q := chart f
  let D := initialJetSeparant center Q ^ power t
  have hD₀ : D.totalDegree ≤ totalCap t B :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _
      ((totalDegree_initialJetSeparant_le center Q).trans
        (Nat.sub_le_sub_right ((chart_degree f).trans hB) 1))).trans (Nat.le_add_left _ _))
  have hD₁ : D.degreeOf 1 ≤ power t * (J-1) :=
    (MvPolynomial.degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _
      ((degreeOf_initialJetSeparant_le center Q).trans
        (Nat.sub_le_sub_right ((chart_top f).trans hj) 1)))
  exact mem_capped D hD₀ (le_min
    ((MvPolynomial.degreeOf_le_totalDegree _ _).trans hD₀) (hD₁.trans (Nat.le_add_right _ _)))
theorem short_cut (f : Row 2) {d t B J : ℕ} (hd : d < p) (ht : t ≤ d)
    (hJ : 0 < J) (hB : f.totalDegree ≤ B) (hj : f.degreeOf 1 ≤ J)
    (sites : Finset I) (hs : d ≤ sites.card + t) (w : I → K) (i : I) :
    ∃ cut : MvPolynomial (Fin 2) CenterField,
      cut ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 (totalCap t B) (topCap t B J) ∧
      ∀ S : (Polynomial K), S.natDegree ≤ d → RegularAt 1 f (extend S) →
        (∀ j ∈ sites, S.eval (node j) = w j) →
        (MvPolynomial.aeval (marked (extend S)) cut = 0 ↔ S.eval (node i) = w i) := by
  classical
  obtain ⟨c, a, ha⟩ := P1_7_3.interpolation_weights sites d t hs w (node i)
  let Q := chart f
  let D := initialJetSeparant center Q ^ power t
  let N (j : Fin (t+1)) := commonTaylorNumerator center Q (power t) j
  let cut := MvPolynomial.C (c - seedEmbedding (w i)) * D + ∑ j, MvPolynomial.C (a j) * N j
  have hτ : TaylorExponentSufficient 1 (t+1) (power t) :=
    taylorExponentSufficient_firstOrder_tight t
  refine ⟨cut, ?_, ?_⟩
  · dsimp only [cut]
    apply Submodule.add_mem
    · rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (short_denominator_bound f hB hj)
    · apply Submodule.sum_mem
      intro j _
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (short_numerator_bound f hJ hB hj j)
  · intro S hS hreg hnodes
    obtain ⟨hsep, hcoef⟩ := solution_taylor hd hreg
    have hval := ha (S.map seedEmbedding) (Polynomial.natDegree_map_le.trans hS)
      (fun j hj => by rw [Polynomial.eval_map_apply, hnodes j hj])
    change (S.map seedEmbedding).eval (seedEmbedding (node i)) = _ at hval
    rw [Polynomial.eval_map_apply] at hval
    let x := marked (extend S)
    have he (j : Fin (t+1)) : MvPolynomial.aeval x (N j) =
        MvPolynomial.aeval x D * (Polynomial.taylor center (S.map seedEmbedding)).coeff j := by
      dsimp only [N, D]
      rw [aeval_commonTaylorNumerator center Q x (hτ j) hsep, map_pow,
        hcoef _ ((Nat.le_of_lt_succ j.isLt).trans ht)]
    have hdne : MvPolynomial.aeval x D ≠ 0 := by
      dsimp only [D]
      rw [map_pow]
      exact pow_ne_zero _ hsep
    have hc : MvPolynomial.aeval x cut =
        MvPolynomial.aeval x D * (seedEmbedding (S.eval (node i)) - seedEmbedding (w i)) := by
      dsimp only [cut]
      rw [hval, map_add, map_mul, map_sum, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply,
        mul_sub, mul_add, Finset.mul_sum]
      simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, he]
      have hsum : (∑ j : Fin (t+1), a j *
          (MvPolynomial.aeval x D * (Polynomial.taylor center (S.map seedEmbedding)).coeff j)) =
          ∑ j : Fin (t+1), MvPolynomial.aeval x D *
            (a j * (Polynomial.taylor center (S.map seedEmbedding)).coeff j) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum]
      ring
    change MvPolynomial.aeval x cut = 0 ↔ _
    rw [hc, mul_eq_zero, or_iff_right hdne, sub_eq_zero, seedEmbedding.injective.eq_iff]
end
end P1_7_4_3
end
end Merged_UpperBranch4
section Merged_R6960PowerLayers
noncomputable section
set_option maxHeartbeats 1400000
namespace Lower6960.PowerLayers
open K1_14 (Shape Jet Equation Seeds FX triangle)
open K1_14_3 (RowCaps)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open P1_7_4_1 (factorDegree factorDegree_pow factorDegree_add)
open Polynomial Finset
open scoped BigOperators Classical
open K1_14_2_1_2 (seed_finrank)
theorem forced_power {h N W U : ℕ} (hh : 0<h) (hw : W<N) {G P R : Jet}
    (irr : Irreducible G) (slope : 0<G.natDegree) (seeded : UsesSeed G)
    (np : P≠0) (div : G∣P) (small : U<K1.p)
    (caps : ∀ j i, ((P.coeff j).coeff i).totalDegree≤U)
    (shifts : ∀ (i : Fin 2) a, W+2*h*a≤N-1 → G∣K1_14.seedHasse i a R) :
    G^(1+(N-1-W)/(2*h))∣R := by
  apply K1_14_2_1_1.proof G P R U _ irr slope seeded np div small caps
  intro i a ha
  apply shifts i a
  have le : a≤(N-1-W)/(2*h) := by omega
  have := (Nat.le_div_iff_mul_le (by omega : 0<2*h)).mp le
  rw [Nat.mul_comm a] at this
  omega
def positions (s : Shape) (h W : ℕ) (F : Jet) : Finset (ℕ×ℕ) :=
  ((range (s.B+1)).product (range (s.J+1))).filter fun a =>
    a.1+a.2+jetDegree F≤s.B ∧ a.2+F.natDegree≤s.J ∧
    (a.1+a.2+F.leadingCoeff.natDegree+F.natDegree)*(131071-h) ≤ W+(a.2+F.natDegree)
theorem quotient_rank (s : Shape) (h W : ℕ) (V : Submodule FX Jet) (F : Jet)
    (nf : F≠0) (dvd : ∀ R∈V,F∣R) (caps : ∀ R∈V,RowCaps R s)
    (lead : ∀ R∈V,R≠0 →
      (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree) :
    Module.finrank FX V≤(positions s h W F).card*triangle (s.U-seedDegree F) := by
  classical
  let U := V.comap (Algebra.lmul FX Jet F)
  let mulF : U →ₗ[FX] V := (((Algebra.lmul FX Jet F).comp U.subtype).codRestrict V
    (fun Q=>Q.property))
  have eqv : Function.Bijective mulF := by
    constructor
    · intro x y he
      exact Subtype.ext (mul_left_cancel₀ nf (congrArg Subtype.val he))
    · intro x
      obtain ⟨y,hy⟩:=dvd x x.property
      exact ⟨⟨y,by change F*y∈V; rw [←hy]; exact x.property⟩, Subtype.ext hy.symm⟩
  have cdeg (Q : U) : seedDegree (Q : Jet)≤s.U-seedDegree F := by
    by_cases zero : (Q : Jet)=0
    · simp [zero,seedDegree]
    have hp : seedDegree (F*(Q : Jet))≤s.U := by
      apply (seedDegree_le ..).2
      intro j i
      by_cases z : (((F*(Q : Jet)).coeff j).coeff i)=0
      · simp [z]
      exact (caps _ Q.property j i z).2.2
    rw [seedDegree_mul nf zero] at hp
    omega
  let T := MvPolynomial.restrictTotalDegree (Fin 2) FX (s.U-seedDegree F)
  let S := positions s h W F
  let coord (a : S) : U →ₗ[FX] Seeds :=
    (((lcoeff Seeds a.val.1).restrictScalars FX).comp
      ((lcoeff Equation a.val.2).restrictScalars FX)).comp U.subtype
  let proj : U →ₗ[FX] (S→T) := LinearMap.pi fun a => (coord a).codRestrict T (fun Q =>
    (MvPolynomial.mem_restrictTotalDegree ..).2 ((seedDegree_le ..).1 (cdeg Q) a.val.2 a.val.1))
  have hz : ∀ Q : U, proj Q=0 → Q=0 := by
    intro Q z
    apply Subtype.ext
    by_contra bad
    have nq : (Q : Jet)≠0 := bad
    let j := (Q : Jet).natDegree
    let i := (Q : Jet).leadingCoeff.natDegree
    have coeff : (((Q : Jet).coeff j).coeff i)≠0 := by
      dsimp only [i,j]
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nq)
    have jq := (jetDegree_le (Q : Jet) _).1 le_rfl j i coeff
    have total : jetDegree (F*(Q : Jet))≤s.B := (jetDegree_le ..).2 (fun v y ne=>(caps _ Q.property v y ne).1)
    rw [jetDegree_mul nf nq] at total
    have nd : (F*(Q : Jet)).natDegree≤s.J := by
      let R := F*(Q : Jet)
      have hn : R≠0 := mul_ne_zero nf nq
      apply (caps R Q.property R.natDegree R.leadingCoeff.natDegree ?_).2.1
      rw [coeff_natDegree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
    have l := lead (F*(Q:Jet)) Q.property (mul_ne_zero nf nq)
    rw [natDegree_mul nf nq] at nd l
    rw [leadingCoeff_mul,natDegree_mul (leadingCoeff_ne_zero.mpr nf) (leadingCoeff_ne_zero.mpr nq)] at l
    have mem : (i,j)∈S := by
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by dsimp [j]; omega)⟩,?_,?_,?_⟩
      · omega
      · dsimp [j]; omega
      · dsimp [i,j]; linarith
    have witness := congrArg (fun f : S→T => ((f ⟨(i,j),mem⟩ : T) : Seeds)) z
    exact coeff witness
  have inj : Function.Injective proj := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,hxy]
    ext a
    exact sub_self _
  let eq := LinearEquiv.ofBijective mulF eqv
  rw [←eq.finrank_eq]
  calc _ ≤ Module.finrank FX (S→T) := LinearMap.finrank_le_finrank_of_injective inj
       _ = _ := by
          let : Module.Free FX T := Module.Free.of_basis (MvPolynomial.basisRestrictSupport FX _)
          rw [Module.finrank_pi_fintype FX (M:=fun _ : S=>T)]
          simp [T,S,seed_finrank]
def eligiblePositions (s : Shape) (h W slope trim : ℕ) : Finset (ℕ×ℕ) :=
  ((range (s.B+1)).product (range (s.J+1))).filter fun a =>
    a.2≤a.1 ∧ slope≤a.2 ∧ a.1+trim≤s.B ∧ a.1*(131071-h)≤W+a.2
theorem layer_rank (s : Shape) (h W k slope extra u : ℕ) (V : Submodule FX Jet)
    (G : Jet) (g : G≠0) (sg : slope≤G.natDegree) (ug : u≤seedDegree G)
    (bg : G.natDegree+extra≤jetDegree G)
    (dvd : ∀ R∈V,G^k∣R) (caps : ∀ R∈V,RowCaps R s)
    (lead : ∀ R∈V,R≠0 →
      (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree) :
    Module.finrank FX V ≤ (eligiblePositions s h W (k*slope) (k*extra)).card *
      (if k*u≤s.U then triangle (s.U-k*u) else 0) := by
  classical
  let F:=G^k
  have nf : F≠0 := pow_ne_zero k g
  have ds : F.natDegree=k*G.natDegree := natDegree_pow G k
  have du : seedDegree F=k*seedDegree G := factorDegree_pow g k 2
  have db : jetDegree F=k*jetDegree G := factorDegree_pow g k 0
  have sfit : k*slope≤F.natDegree := ds ▸ Nat.mul_le_mul_left _ sg
  have bfit : F.natDegree+k*extra≤jetDegree F := by
    rw [ds,db,←Nat.mul_add]; exact Nat.mul_le_mul_left _ bg
  have ufit : k*u≤seedDegree F := du ▸ Nat.mul_le_mul_left _ ug
  by_cases zero : s.U<k*u
  · rw [ite_eq_right (Nat.not_le.mpr zero),Nat.mul_zero]
    have sub : V=⊥ := by
      apply bot_unique
      intro R hr
      change R=0
      by_contra nr
      obtain ⟨Q,hq⟩:=dvd R hr
      have qn : Q≠0 := right_ne_zero_of_mul (hq ▸ nr)
      have cap : seedDegree R≤s.U := (seedDegree_le ..).2 (by
        intro j i
        by_cases hz : ((R.coeff j).coeff i)=0
        · simp [hz]
        exact (caps R hr j i hz).2.2)
      change R=F*Q at hq
      rw [hq,seedDegree_mul nf qn] at cap
      omega
    rw [sub,finrank_bot]
  · rw [ite_eq_left (Nat.le_of_not_gt zero)]
    have rank:=quotient_rank s h W V F nf dvd caps lead
    have card : (positions s h W F).card ≤ (eligiblePositions s h W (k*slope) (k*extra)).card := by
      apply card_le_card_of_injOn (fun a:ℕ×ℕ=>(a.1+a.2+F.natDegree,a.2+F.natDegree))
      · intro a ha
        obtain ⟨_,ht,hj,hw⟩:=mem_filter.mp ha
        apply mem_filter.mpr
        dsimp only
        refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
          by omega, by omega, by omega, ?_⟩
        exact (Nat.mul_le_mul_right _ (by omega)).trans hw
      · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
        simp only [Prod.mk.injEq,Nat.add_left_inj] at he
        obtain ⟨ha,rfl⟩:=he
        simp_all
    have tri : triangle (s.U-seedDegree F)≤triangle (s.U-k*u) := by
      unfold triangle
      apply Nat.div_le_div_right
      have := Nat.sub_le_sub_left ufit s.U
      exact Nat.mul_le_mul (by omega) (by omega)
    exact rank.trans (Nat.mul_le_mul card tri)
def layerCost (s : Shape) (h N W slope extra u : ℕ) : ℕ :=
  let k:=1+(N-1-W)/(2*h)
  (eligiblePositions s h W (k*slope) (k*extra)).card *
    (if k*u≤s.U then triangle (s.U-k*u) else 0)
theorem no_common_power (s : Shape) (h N slope extra u : ℕ)
    (rows : ℕ→Submodule FX Jet) (G : Jet) (nz : G≠0)
    (sg : slope≤G.natDegree) (ug : u≤seedDegree G) (bg : G.natDegree+extra≤jetDegree G)
    (caps : ∀ W<N, ∀ R∈rows W, RowCaps R s)
    (lead : ∀ W<N, ∀ R∈rows W, R≠0 →
      (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
    (supply : (∑ W∈range N,layerCost s h N W slope extra u) <
      ∑ W∈range N,Module.finrank FX (rows W)) :
    ¬ (∀ W<N, ∀ R∈rows W,G^(1+(N-1-W)/(2*h))∣R) := by
  intro power
  apply (Nat.not_lt_of_ge (Finset.sum_le_sum (s:=range N) (fun W mem =>
    layer_rank s h W _ slope extra u (rows W) G nz sg ug bg (power W (mem_range.mp mem))
      (caps W (mem_range.mp mem)) (lead W (mem_range.mp mem))))) supply
theorem avoiding_row (s : Shape) (h N slope extra u : ℕ) (hh : 0<h)
    (rows : ℕ→Submodule FX Jet) (G P : Jet) (irr : Irreducible G)
    (gs : 0<G.natDegree) (seeded : UsesSeed G) (np : P≠0) (gp : G∣P)
    (small : s.U<K1.p) (pc : ∀ j i,((P.coeff j).coeff i).totalDegree≤s.U)
    (sg : slope≤G.natDegree) (ug : u≤seedDegree G) (bg : G.natDegree+extra≤jetDegree G)
    (caps : ∀ W<N, ∀ R∈rows W, RowCaps R s)
    (lead : ∀ W<N, ∀ R∈rows W, R≠0 →
      (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
    (shift : ∀ W<N,∀ R∈rows W,∀ i a, W+2*h*a≤N-1 → K1_14.seedHasse i a R∈rows (N-1))
    (supply : (∑ W∈range N,layerCost s h N W slope extra u) <
      ∑ W∈range N,Module.finrank FX (rows W)) :
    ∃ Q∈rows (N-1), ¬ G∣Q := by
  by_contra! shared
  apply no_common_power s h N slope extra u rows G irr.ne_zero sg ug bg caps lead supply
  intro W hw R hr
  exact forced_power hh hw irr gs seeded np gp small pc
    (fun i a hsp => shared _ (shift W hw R hr i a hsp))
end Lower6960.PowerLayers
end
end Merged_R6960PowerLayers
section Merged_R6960HelperSource
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.HelperSource
open Finset Polynomial
open K1_14 (Shape Jet FX L Banks shapeSum triangle slots seedHasse jetAt)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree)
open K1_14_3 (RowCaps)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono evaluated_shape)
open P1_7 (Bank debit)
open P1_7_1 (nodeRows groupedPoleMoment)
open P1_7_5 (kept)
open PowerLayers (eligiblePositions layerCost)
open P1_7_5 (position_sum)
open P1_7_1 (pole_bound)
open P1_7_6 (slots_anti rise_of_convex)
def orderCap (s : Shape) (d c q j : ℕ) : ℕ :=
  if c = 0 then j/d else min (j/d) ((s.B-q)/c)
theorem le_orderCap (s : Shape) {d c q j k : ℕ} (hd : 0 < d) (hq : q ≤ s.B) :
    k ≤ orderCap s d c q j ↔ k*d ≤ j ∧ q+k*c ≤ s.B := by
  unfold orderCap
  split
  · rename_i hc
    rw [hc, Nat.mul_zero, Nat.add_zero, Nat.le_div_iff_mul_le hd]
    simp [hq]
  · rename_i hc
    rw [le_min_iff, Nat.le_div_iff_mul_le hd, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)]
    omega
def coordinateGain (s : Shape) (A h r d c v q j : ℕ) : ℕ :=
  let C := kept s.U v (orderCap s d c q j)
  ∑ i ∈ range (orderCap s d c q j + 1),
    (C i - C (i+1)) * (s.m*A+j-q*(131071-h)-2*h*(r+i))
def gain (s : Shape) (A h r d c v : ℕ) : ℕ :=
  shapeSum s (coordinateGain s A h r d c v)
def cutoffCount (s : Shape) (A h r : ℕ) : ℕ := s.m*A-2*h*r
private theorem layerCost_eq (s : Shape) (h N W d c v : ℕ) (hd : 0 < d) :
    layerCost s h N W d c v =
      shapeSum s fun q j =>
        if q*(131071-h) ≤ W+j then
          kept s.U v (orderCap s d c q j) (1+(N-1-W)/(2*h))
        else 0 := by
  classical
  let k := 1+(N-1-W)/(2*h)
  unfold layerCost eligiblePositions
  change (((range (s.B+1)).product (range (s.J+1))).filter (fun a =>
    a.2≤a.1 ∧ k*d≤a.2 ∧ a.1+k*c≤s.B ∧ a.1*(131071-h)≤W+a.2)).card *
    slots s.U (k*v) = _
  rw [← Nat.nsmul_eq_mul, ← sum_const, sum_filter]
  change (∑ a ∈ range (s.B+1) ×ˢ range (s.J+1),
    if a.2≤a.1 ∧ k*d≤a.2 ∧ a.1+k*c≤s.B ∧ a.1*(131071-h)≤W+a.2 then slots s.U (k*v) else 0) = _
  rw [sum_product (range (s.B+1)) (range (s.J+1)) (fun a : ℕ×ℕ =>
    if a.2≤a.1 ∧ k*d≤a.2 ∧ a.1+k*c≤s.B ∧ a.1*(131071-h)≤W+a.2 then slots s.U (k*v) else 0)]
  unfold shapeSum
  apply sum_congr rfl
  intro q hq
  have hqb : q ≤ s.B := Nat.le_of_lt_succ (mem_range.mp hq)
  rw [← sum_subset (s₁ := range (min q s.J+1)) (s₂ := range (s.J+1))
    (range_mono (Nat.succ_le_succ (min_le_right _ _)))]
  · apply sum_congr rfl
    intro j hj
    have hjq : j ≤ q := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _)
    change (if j≤q ∧ k*d≤j ∧ q+k*c≤s.B ∧ q*(131071-h)≤W+j then slots s.U (k*v) else 0) =
      if q*(131071-h)≤W+j then kept s.U v (orderCap s d c q j) k else 0
    simp only [kept, le_orderCap s hd hqb]
    by_cases hw : q*(131071-h) ≤ W+j
    · simp only [hjq, hw, true_and, and_true, ite_true]
    · simp only [hw, and_false, ite_false]
  · intro j hj hn
    have hq' : ¬ j≤q := by
      simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hj hn
      omega
    simp [hq']
private theorem coordinate_total (s : Shape) (A h r d c v q j : ℕ) (hh : 0<h)
    (hk : 1≤131071-h) (hj : j≤q) :
    let N := cutoffCount s A h r
    (∑ W ∈ range N, if q*(131071-h) ≤ W+j then
      kept s.U v (orderCap s d c q j) (1+(N-1-W)/(2*h)) else 0) +
    coordinateGain s A h r d c v q j = triangle s.U*(N+j-q*(131071-h)) := by
  dsimp only
  let N := cutoffCount s A h r
  let t := q*(131071-h)
  let g := orderCap s d c q j
  have hq : q ≤ t := by simpa [t] using Nat.mul_le_mul_left q hk
  have hjt : j ≤ t := hj.trans hq
  have he (i : ℕ) : N+0-(t-j)-2*h*(0+i) = s.m*A+j-t-2*h*(r+i) := by
    simp only [Nat.add_zero, Nat.zero_add]
    unfold N cutoffCount
    rw [Nat.mul_add]
    omega
  have eq := position_sum N (2*h) (t-j) 0 s.U v g (Nat.zero_le _) (by omega)
  simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add] at eq
  have hwidth : N-(t-j) = N+j-t := by omega
  have he' (i : ℕ) : N-(t-j)-2*h*i = s.m*A+j-t-2*h*(r+i) := by simpa using he i
  simp_rw [he'] at eq
  rw [hwidth] at eq
  have hsplit :
      coordinateGain s A h r d c v q j =
      (∑ a ∈ range g, (slots s.U (a*v) - slots s.U ((a+1)*v)) *
         (s.m*A+j-t-2*h*(r+a))) +
      slots s.U (g*v) * (s.m*A+j-t-2*h*(r+g)) := by
    unfold coordinateGain
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp only [kept, ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
      rfl
    · simp [kept, g, t]
  rw [hsplit]
  have hguard (W : ℕ) : t-j ≤ W ↔ t ≤ W+j := by omega
  simpa only [hguard] using eq
theorem cutoff_total (s : Shape) (A h r d c v : ℕ) (hh : 0 < h) (hk : 1 ≤ 131071-h)
    (hd : 0 < d) :
    let N := cutoffCount s A h r
    (∑ W ∈ range N, layerCost s h N W d c v) + gain s A h r d c v =
      triangle s.U * shapeSum s (fun q j => N+j-q*(131071-h)) := by
  dsimp only
  let N := cutoffCount s A h r
  have hswap (F : ℕ → ℕ → ℕ → ℕ) :
      (∑ W ∈ range N, shapeSum s (F W)) =
        shapeSum s (fun q j => ∑ W ∈ range N, F W q j) := by
    unfold shapeSum
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
  simp_rw [layerCost_eq s h (cutoffCount s A h r) _ d c v hd]
  rw [hswap]
  simp only [gain, shapeSum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  exact coordinate_total s A h r d c v q j hh hk
    ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _))
theorem crt_rank_floor {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (t : Bank) (hh : 0<h) (hk : h≤131070)
    (hnodes : nodeRows t.shape = t.nodeRows)
    (hmoment : groupedPoleMoment t.shape.B t.shape.J ≤ t.poleMoment)
    (small : t.shape.B<K1.p) (W : ℕ)
    (hW : K1_14_1.rawWidthCond h t.shape W) :
    K1_14_1.rawVolumeAt h t.shape W ≤ debit h t +
      ∑ w ∈ range (W+1), Module.finrank FX (evaluated Crt word t.shape w) := by
  have hlocal := P1_7_1_1.of_children P1_7_1_1_1.proof P1_7_1_1_2.proof
  have hvol := P0_10_1.ambient_bound (by omega : h ≤ 131071) t.shape W hW
  have hcontact := P0_10_1.physical_bound h word t.shape W
  have hpole := pole_bound hlocal hh (hk.trans_lt (by decide)) Crt word t.shape small W
  have hsum := P1_7_1.telescope hk Crt word t.shape W
  have hphys : K1_14_1.physicalDebit t.shape = triangle t.shape.U * t.nodeRows := by
    rw [← hnodes]
    unfold K1_14_1.physicalDebit nodeRows
    rw [Nat.mul_assoc]
  rw [hphys] at hcontact
  have hextra := Nat.mul_le_mul_left (2*h*(t.shape.U+1)) hmoment
  unfold debit
  omega
def WidthGuard (t : Bank) (A h r : ℕ) : Prop :=
  t.shape.B * (131071-h) < cutoffCount t.shape A h r
theorem crt_supply {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (t : Bank) (A r d c v : ℕ) (hh : 0<h) (hk : h≤131070) (hd : 0<d)
    (hnodes : nodeRows t.shape = t.nodeRows)
    (hmoment : groupedPoleMoment t.shape.B t.shape.J ≤ t.poleMoment)
    (small : t.shape.B<K1.p) (width : WidthGuard t A h r)
    (surplus : debit h t < gain t.shape A h r d c v) :
    let N := cutoffCount t.shape A h r
    (∑ W ∈ range N, layerCost t.shape h N W d c v) <
      ∑ W ∈ range N, Module.finrank FX (evaluated Crt word t.shape W) := by
  dsimp only
  let N := cutoffCount t.shape A h r
  have hw : t.shape.B*(131071-h)<N := width
  have hcomplete : N-1+1=N := by omega
  have hf := crt_rank_floor Crt word t hh hk hnodes hmoment small (N-1) (by
    intro q hq j _
    rw [hcomplete]
    exact (Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j)))
  unfold K1_14_1.rawVolumeAt at hf
  rw [hcomplete] at hf
  have ht := cutoff_total t.shape A h r d c v hh (by omega) hd
  dsimp only at ht
  change (∑ W ∈ range N, layerCost t.shape h N W d c v) + gain t.shape A h r d c v =
    triangle t.shape.U * shapeSum t.shape (fun q j => N+j-q*(131071-h)) at ht
  change (∑ W ∈ range N, layerCost t.shape h N W d c v) <
    ∑ W ∈ range N, Module.finrank FX (evaluated Crt word t.shape W)
  omega
theorem nonzero_of_supply {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (s : Shape) (N : ℕ) (supply : 0 < ∑ W ∈ range N, Module.finrank FX (evaluated Crt word s W)) :
    ∃ P ∈ evaluated Crt word s (N-1), P ≠ 0 := by
  by_contra! hz
  have hall : (∑ W ∈ range N, Module.finrank FX (evaluated Crt word s W)) = 0 := by
    apply sum_eq_zero
    intro W hW
    have hW' : W ≤ N-1 := by have := mem_range.mp hW; omega
    have hb : evaluated Crt word s W = ⊥ := by
      apply bot_unique
      intro P hP
      exact (Submodule.mem_bot FX).mpr
        (hz P (evaluated_mono Crt word rfl rfl rfl le_rfl hW' hP))
    rw [hb, finrank_bot]
  omega
theorem crt_avoiding_row {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (t : Bank) (A r d c v : ℕ) (hh : 0<h) (hk : h≤131070) (hd : 0<d)
    (hnodes : nodeRows t.shape = t.nodeRows)
    (hmoment : groupedPoleMoment t.shape.B t.shape.J ≤ t.poleMoment)
    (small : t.shape.B<K1.p) (smallSeed : t.shape.U<K1.p) (width : WidthGuard t A h r)
    (surplus : debit h t < gain t.shape A h r d c v)
    {G : Jet} (irr : Irreducible G) (seeded : UsesSeed G)
    (slope : d≤G.natDegree) (seed : v≤seedDegree G) (excess : G.natDegree+c≤jetDegree G) :
    ∃ Q ∈ evaluated Crt word t.shape (cutoffCount t.shape A h r-1), ¬ G∣Q := by
  by_contra! shared
  let N := cutoffCount t.shape A h r
  have supply := crt_supply Crt word t A r d c v hh hk hd hnodes hmoment small width surplus
  obtain ⟨P, hP, hnP⟩ := nonzero_of_supply Crt word t.shape N (lt_of_le_of_lt (Nat.zero_le _) supply)
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ t.shape.U := by
    by_cases hz : ((P.coeff j).coeff i)=0
    · simp [hz]
    · exact (evaluated_shape Crt word hP j i hz).2.2
  obtain ⟨Q, hQ, hAvoid⟩ := PowerLayers.avoiding_row t.shape h N d c v hh
    (evaluated Crt word t.shape) G P irr (hd.trans_le slope) seeded hnP (shared P hP)
    smallSeed hpc slope seed excess
    (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound hh hk Crt word t.shape W R hR hnR)
    (fun _ _ _ hR i a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR i a))
    supply
  exact hAvoid (shared Q hQ)
def signedWidth (s : Shape) (A h r q j i : ℕ) : ℤ :=
  (s.m : ℤ)*A+j-(131071-(h : ℤ))*q-2*(h : ℤ)*(r+i)
theorem width_cast (s : Shape) (A h r q j i : ℕ) (hk : h≤131071) :
    ((s.m*A+j-q*(131071-h)-2*h*(r+i) : ℕ) : ℤ) =
      max 0 (signedWidth s A h r q j i) := by
  rw [Nat.sub_sub]
  have he : (↑(s.m*A+j : ℕ) : ℤ) - (↑(q*(131071-h)+2*h*(r+i) : ℕ) : ℤ) =
      signedWidth s A h r q j i := by
    simp only [signedWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hk]
    ring
  generalize s.m*A+j = x at *
  generalize q*(131071-h)+2*h*(r+i) = y at *
  by_cases hxy : y≤x
  · rw [Int.ofNat_sub hxy, he, max_eq_right (by omega)]
  · have hz : x-y=0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hz, Int.ofNat_zero, max_eq_left (by omega)]
private theorem weighted_convex (s : Shape) (A h r q j i c : ℕ) (hk : h+2≤131071) :
    let f := fun h => ((c*(s.m*A+j-q*(131071-h)-2*h*(r+i)) : ℕ) : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  dsimp only
  simp only [Nat.cast_mul, width_cast s A h r q j i (by omega),
    width_cast s A (h+1) r q j i (by omega), width_cast s A (h+2) r q j i hk, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg c)
  by_cases hn : signedWidth s A (h+1) r q j i ≤ 0
  · rw [max_eq_left hn, zero_add]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · rw [max_eq_right (le_of_not_ge hn)]
    have hlin : signedWidth s A (h+1) r q j i + signedWidth s A (h+1) r q j i =
        signedWidth s A h r q j i + signedWidth s A (h+2) r q j i := by
      simp only [signedWidth, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hlin]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
def surplus (t : Bank) (A h r d c v : ℕ) : ℤ :=
  (gain t.shape A h r d c v : ℤ)-(debit h t : ℤ)
theorem surplus_convex (t : Bank) (A h r d c v : ℕ) (hk : h+2≤131071) :
    surplus t A (h+1) r d c v + surplus t A (h+1) r d c v ≤
      surplus t A h r d c v + surplus t A (h+2) r d c v := by
  have hg : (gain t.shape A (h+1) r d c v : ℤ) + gain t.shape A (h+1) r d c v ≤
      (gain t.shape A h r d c v : ℤ) + gain t.shape A (h+2) r d c v := by
    simp only [gain, shapeSum, coordinateGain, Nat.cast_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro q _
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro i _
    exact weighted_convex t.shape A h r q j i _ hk
  have hd : (debit (h+1) t : ℤ) + debit (h+1) t = (debit h t : ℤ) + debit (h+2) t := by
    simp only [debit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  unfold surplus
  omega
theorem surplus_positive (t : Bank) (A lo h r d c v : ℕ) (hl : lo≤h) (hk : h≤131070)
    (positive : 0<surplus t A lo r d c v)
    (increasing : surplus t A lo r d c v ≤ surplus t A (lo+1) r d c v) :
    debit h t < gain t.shape A h r d c v := by
  have inc := rise_of_convex (f := fun n => surplus t A n r d c v)
    (fun n hn => surplus_convex t A n r d c v (by omega)) hl increasing
  have hp := positive.trans_le inc.1
  unfold surplus at hp
  omega
theorem width_at_height (t : Bank) (A lo h r : ℕ) (hl : lo≤h) (hk : h≤131071)
    (hs : 2*r≤t.shape.B) (hw : WidthGuard t A lo r) :
    WidthGuard t A h r := by
  unfold WidthGuard cutoffCount at *
  have hl' : lo ≤ 131071 := hl.trans hk
  have z := Nat.mul_le_mul_left (h-lo) hs
  have hlip : t.shape.B*(131071-h) + 2*h*r ≤
      t.shape.B*(131071-lo) + 2*lo*r := by
    have h₁ : 131071-h+(h-lo)=131071-lo := by omega
    have h₂ : lo+(h-lo)=h := by omega
    have h₁' := congrArg (t.shape.B * ·) h₁
    have h₂' := congrArg (fun n : ℕ => 2*n*r) h₂
    simp only [Nat.mul_add, Nat.add_mul] at h₁' h₂'
    rw [Nat.mul_comm t.shape.B (h-lo)] at h₁'
    rw [Nat.mul_comm (2*(h-lo)) r, ←Nat.mul_assoc r 2 (h-lo),
      Nat.mul_comm r 2, Nat.mul_comm (2*r) (h-lo)] at h₂'
    omega
  omega
end Lower6960.HelperSource
end Merged_R6960HelperSource
section Merged_R6960HelperSourceArithmetic
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.HelperSource
open Finset
open K1_14 (Shape shapeSum slots)
open P1_7 (Bank debit)
open P1_7_5 (kept)
open P1_7_6 (linearEnd lt_linearEnd)
open P1_7_1_3 (evaluate evaluate_eq)
open P1_7_6 (slots_anti)
def clippedSum (base step bound cap : ℕ) : ℕ :=
  let len := linearEnd base step bound cap
  len*bound-(len*base+step*(len*(len-1)/2))
theorem clippedSum_eq (base step bound cap : ℕ) :
    clippedSum base step bound cap = ∑ a ∈ range cap, (bound-(base+step*a)) := by
  let len := linearEnd base step bound cap
  have hle : len ≤ cap := by
    by_contra! bad
    exact (lt_linearEnd base step bound cap cap).mp bad |>.1.false
  rw [← sum_subset (range_mono hle) (f := fun a => bound-(base+step*a)) (by
    intro a ha hna
    apply Nat.sub_eq_zero_of_le
    have hn := fun h => hna (mem_range.mpr ((lt_linearEnd base step bound cap a).mpr
      ⟨mem_range.mp ha,h⟩))
    exact Nat.le_of_not_gt hn)]
  have hadd : (∑ a ∈ range len, (bound-(base+step*a))) +
      (∑ a ∈ range len, (base+step*a)) = len*bound := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range len, bound := by
        apply sum_congr rfl
        intro a ha
        exact Nat.sub_add_cancel ((lt_linearEnd base step bound cap a).mp (mem_range.mp ha)).2.le
      _ = _ := by simp
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Finset.sum_range_id] at hadd
  change len*bound-(len*base+step*(len*(len-1)/2)) = _
  exact (Nat.eq_sub_of_add_eq hadd).symm
private def boxPhase (s : Shape) (A h r d c v δ q j : ℕ) : ℕ :=
  ∑ i ∈ range (s.J/d+1),
    if j≤q ∧ (i+δ)*d≤j ∧ q+(i+δ)*c≤s.B then
      slots s.U ((i+δ)*v)*(s.m*A+j-q*(131071-h)-2*h*(r+i))
    else 0
private theorem coordinate_phases (s : Shape) (A h r d c v q j : ℕ)
    (hd : 0<d) (hq : q≤s.B) (hjq : j≤q) (hj : j≤s.J) :
    coordinateGain s A h r d c v q j + boxPhase s A h r d c v 1 q j =
      boxPhase s A h r d c v 0 q j := by
  let K := orderCap s d c q j
  let C := kept s.U v K
  let w := fun i => s.m*A+j-q*(131071-h)-2*h*(r+i)
  have hphase (δ : ℕ) : boxPhase s A h r d c v δ q j =
      ∑ i ∈ range (s.J/d+1), C (i+δ)*w i := by
    apply sum_congr rfl
    intro i _
    simp only [C, K, w, kept, le_orderCap s hd hq, hjq, true_and, ite_mul, zero_mul]
  have hmono : Antitone C := by
    intro i l hi
    by_cases hl : l≤K
    · simp only [C, kept, ite_eq_left hl, ite_eq_left (hi.trans hl)]
      exact slots_anti _ (Nat.mul_le_mul_right _ hi)
    · simp [C, kept, hl]
  have hK : K ≤ s.J/d := by
    have h := ((le_orderCap s hd hq).mp (le_rfl (a := K))).1.trans hj
    exact (Nat.le_div_iff_mul_le hd).mpr h
  have hsum : coordinateGain s A h r d c v q j =
      ∑ i ∈ range (s.J/d+1), (C i-C (i+1))*w i := by
    apply sum_subset (range_mono (Nat.succ_le_succ hK))
    intro i _ hi
    have hi' : ¬ i≤K := by
      intro h
      exact hi (mem_range.mpr (Nat.lt_succ_of_le h))
    have hi'' : ¬ i+1≤K := by omega
    change (C i-C (i+1))*w i = 0
    simp only [C, kept, ite_eq_right hi', ite_eq_right hi'', Nat.sub_self, Nat.zero_mul]
  rw [hsum, hphase 1, hphase 0, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Nat.add_mul, Nat.sub_add_cancel (hmono (Nat.le_succ i)), Nat.add_zero]
def column (s : Shape) (A h r c i δ j : ℕ) : ℕ :=
  clippedSum (j*(131071-h)+2*h*(r+i)) (131071-h) (s.m*A+j)
    (s.B+1-(i+δ)*c-j)
theorem column_eq (s : Shape) (A h r c i δ j : ℕ) :
    column s A h r c i δ j =
      ∑ q ∈ Ico j (s.B+1-(i+δ)*c), (s.m*A+j-q*(131071-h)-2*h*(r+i)) := by
  rw [column, clippedSum_eq, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro a _
  have h := Nat.add_mul j a (131071-h)
  rw [Nat.sub_sub, h]
  congr 1
  ring
def phaseLayer (s : Shape) (A h r d c v δ i : ℕ) : ℕ :=
  slots s.U ((i+δ)*v) *
    evaluate (fun a => column s A h r c i δ ((i+δ)*d+a)) (s.J+1-(i+δ)*d)
def compressedPhase (s : Shape) (A h r d c v δ : ℕ) : ℕ :=
  evaluate (phaseLayer s A h r d c v δ) (s.J/d+1)
private theorem sum_boxPhase (s : Shape) (A h r d c v δ : ℕ) :
    (∑ q ∈ range (s.B+1), ∑ j ∈ range (s.J+1), boxPhase s A h r d c v δ q j) =
      compressedPhase s A h r d c v δ := by
  unfold boxPhase compressedPhase
  rw [evaluate_eq]
  conv_lhs =>
    enter [2, q]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, phaseLayer, evaluate_eq, ← sum_Ico_eq_sum_range, mul_sum]
  have hfilter : (range (s.J+1)).filter ((i+δ)*d ≤ ·) = Ico ((i+δ)*d) (s.J+1) := by
    ext j; simp [and_comm]
  rw [← hfilter, sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : (i+δ)*d≤j
  · rw [ite_eq_left hj, column_eq, mul_sum]
    have hqfilter :
        (range (s.B+1)).filter (fun q => j≤q ∧ q+(i+δ)*c≤s.B) =
          Ico j (s.B+1-(i+δ)*c) := by
      ext q
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    simp only [hj, true_and]
    rw [← sum_filter, hqfilter]
  · simp [hj]
theorem gain_eq_compressed (s : Shape) (A h r d c v : ℕ) (hd : 0<d) :
    gain s A h r d c v =
      compressedPhase s A h r d c v 0 - compressedPhase s A h r d c v 1 := by
  have hbox (δ q : ℕ) :
      (∑ j ∈ range (s.J+1), boxPhase s A h r d c v δ q j) =
        ∑ j ∈ range (min q s.J+1), boxPhase s A h r d c v δ q j := by
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
    intro j hj hnot
    have hn : ¬ j≤q := by
      simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hj hnot
      omega
    simp [boxPhase, hn]
  apply Nat.eq_sub_of_add_eq
  rw [← sum_boxPhase, ← sum_boxPhase]
  simp only [hbox, gain, shapeSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  exact coordinate_phases s A h r d c v q j hd (Nat.le_of_lt_succ (mem_range.mp hq))
    (hj'.trans (min_le_left _ _)) (hj'.trans (min_le_right _ _))
end Lower6960.HelperSource
end Merged_R6960HelperSourceArithmetic
end Merged_R6960HelperSourceArithmetic
section Merged_HighCore82258ScheduleData
section Merged_HighCore82268JointRankBase
namespace HighCore82268JointRank
open Finset
open K1_14_2 (Ambient)
open P1_7_4 (Mass dotQ massQ weightedBill bill_bound)
theorem fixed_fee_linear (L mu tau pivot : ℚ) (hL : 0 ≤ L) (hmu : 0 ≤ mu)
    (htau : 0 ≤ tau) (htau' : tau ≤ 1) {B J Bmax Jmax : ℕ}
    (hJB : J ≤ B) (hB : B ≤ Bmax) (hJ : J ≤ Jmax) :
    let a := mu + 2*L*(B-1 : ℕ)
    let v := min a (L*(2*J-1 : ℕ))
    ((((B-J : ℕ) : ℚ)*v + J*a).ceil.toNat + B^2 : ℕ) ≤
      ((4*L*Bmax*tau+mu-4*L*pivot)*J + (4*L*Jmax*(1-tau)+Bmax)*B+2*L*pivot^2+1 : ℚ) := by
  dsimp only
  let a := mu + 2*L*(B-1 : ℕ)
  let v := min a (L*(2*J-1 : ℕ))
  let q : ℚ := ((B-J : ℕ) : ℚ)*v + J*a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hv : 0 ≤ v := le_min ha (by positivity)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hb0 : (0 : ℚ) ≤ B := Nat.cast_nonneg _
  have hj0 : (0 : ℚ) ≤ J := Nat.cast_nonneg _
  have hb : (B : ℚ) ≤ Bmax := by exact_mod_cast hB
  have hj : (J : ℚ) ≤ Jmax := by exact_mod_cast hJ
  have hqceil : 0 ≤ q.ceil := by
    have h : (0 : ℚ) ≤ (q.ceil : ℚ) := hq.trans Rat.le_ceil
    exact_mod_cast h
  have hc : ((q.ceil.toNat : ℕ) : ℚ) ≤ q + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hqceil]
    exact Rat.ceil_lt.le
  have hva : v ≤ 2*L*J := by
    have hd : ((2*J-1 : ℕ) : ℚ) ≤ 2*J := by exact_mod_cast Nat.sub_le (2*J) 1
    exact (min_le_right _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_left hd hL])
  have haa : a ≤ mu + 2*L*B := by
    have hd : ((B-1 : ℕ) : ℚ) ≤ B := by exact_mod_cast Nat.sub_le B 1
    dsimp [a]
    nlinarith only [mul_le_mul_of_nonneg_left hd hL]
  have hfirst : ((B-J : ℕ) : ℚ)*v ≤ ((B : ℚ)-J)*(2*L*J) := by
    rw [Nat.cast_sub hJB]
    exact mul_le_mul_of_nonneg_left hva (sub_nonneg.mpr (by exact_mod_cast hJB))
  have hsecond := mul_le_mul_of_nonneg_left haa hj0
  have hq' : q ≤ 4*L*B*J + mu*J - 2*L*J^2 := by
    dsimp [q]
    linarith only [hfirst,hsecond]
  have hleft := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*L*tau*J by positivity)
  have hright := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ 4*L*(1-tau)*B by positivity)
  have hsq := mul_le_mul_of_nonneg_left hb hb0
  have htan : -2*L*(J : ℚ)^2 ≤ -4*L*pivot*J + 2*L*pivot^2 := by
    nlinarith only [mul_nonneg hL (sq_nonneg ((J : ℚ)-pivot))]
  change ((q.ceil.toNat + B^2 : ℕ) : ℚ) ≤ _
  push_cast
  nlinarith only [hq', hc, hleft, hright, hsq, htan]
end HighCore82268JointRank
end Merged_HighCore82268JointRankBase
section Merged_HighCore82258ScheduleData
set_option autoImplicit true
set_option maxRecDepth 18000
set_option autoImplicit true
set_option maxHeartbeats 2000000
section
namespace HighCore82258_3
noncomputable section
open Polynomial
open K1_14 (Shape Jet Seeds FX Banks atX jetAt seedHasse graphEval)
open K1_14_2 (Ambient ODE OnJet)
open K1_14_2_2 (Active Fits FixedPart ODECaps fixedOn mass sectionDegree weight dot)
open K1_14_2_2_4 (pairCap residualShape highCap highScale)
open scoped BigOperators Classical
export P1_7_4 (Mass massQ dotQ pairMinSeed cornerBound pairedCap PairedMass degreeVector introWeight introJump envelope running weightedBill ODEGuard)
end
end HighCore82258_3
end
end Merged_HighCore82258ScheduleData
end Merged_HighCore82258ScheduleData
section Merged_HighCore82258PrefixProcess
section Merged_HighCore82258UpperGeometry
set_option autoImplicit true
section
set_option autoImplicit false
namespace HighCore82258Upper_3
noncomputable section
open P1 (K I node)
open K1_14 (FX Equation Seeds atX graphEval seedEmbedding)
open K1_14_6_1 (Dx)
open Polynomial (eval₂RingHom)
abbrev JetRing := Polynomial Equation
instance jetCommRing : CommRing JetRing := @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
open scoped BigOperators
end
end HighCore82258Upper_3
end
end Merged_HighCore82258UpperGeometry
section Merged_HighCore82258PrefixProcess
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
namespace HighCore82258_3
noncomputable section
open Polynomial
open HighCore82258 (Stage)
open K1_14 (Shape Banks Jet Equation jetAt seedHasse seedEmbedding)
open K1_14_2 (Ambient OnJet jetMarkHom toJet eval_toJet CoordinateRing SeedField JetSeedSection JetYSection ODE)
open K1_14_2_2 (Active dual orderOn FixedPart ODECaps fixedOn RowCaps CutCover sectionDegree weight dot joinCuts joinCuts_cost sum_dot emptyCut mass)
open K1_14_2_2_3
open K1_14_2_2_7
open K1_14_2_2_3 (specialize_shiftedWord shift_word)
open scoped BigOperators Classical
theorem envelope_caps {s : Stage} {P : Jet}
    (hb : s.free.shape.J ≤ s.free.shape.B) (hc : s.moving.shape.J ≤ s.moving.shape.B)
    (hP : RowCaps P s.free.shape ∨ RowCaps P s.moving.shape) : RowCaps P (envelope s) := by
  have ha : s.free.shape.B ≤ (envelope s).B :=
    (Nat.sub_add_cancel hb).symm.trans_le
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  have hd : s.moving.shape.B ≤ (envelope s).B :=
    (Nat.sub_add_cancel hc).symm.trans_le
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
  intro j i h
  rcases hP with hp | hp
  · obtain ⟨hg, hj, hu⟩ := hp j i h
    exact ⟨hg.trans ha, hj.trans (le_max_left _ _), hu.trans (le_max_left _ _)⟩
  · obtain ⟨hg, hj, hu⟩ := hp j i h
    exact ⟨hg.trans hd, hj.trans (le_max_right _ _), hu.trans (le_max_right _ _)⟩
end
end HighCore82258_3
end
end Merged_HighCore82258PrefixProcess
end Merged_HighCore82258PrefixProcess
end
end UnitLegacyPart163

section UnitSummitRect7101
/- Adapted from eylonyogev’s 71.00 proof for the 178315 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeTerminal71 -/
section
section Z7000FarTerm0
set_option autoImplicit true
set_option autoImplicit true
set_option maxRecDepth 18000
section
namespace Lower6960.FarSummitTerminalArithmetic
abbrev agreement : ℕ := 178315
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open HighCore82258 (Bank)
open P1_7_6 (linearEnd Quad prefixProduct intervalProduct yStart)
structure RectArgs where
  U : Fin 2 → ℕ
  order : Fin 2 → ℕ
abbrev RectArgs.slots (v : RectArgs) (r : ℕ) := KoalaRect.rectSlots v.U v.order r
def RectArgs.Fits (v : RectArgs) (r : ℕ) : Prop :=
  r * v.order 0 ≤ v.U 0 ∧ r * v.order 1 ≤ v.U 1
theorem slots_eq_zero (v : RectArgs) (a : ℕ) (ha : ¬ v.Fits a) : v.slots a = 0 := by
  unfold RectArgs.Fits at ha
  unfold RectArgs.slots KoalaRect.rectSlots
  by_cases h₀ : a * v.order 0 ≤ v.U 0
  · have h₁ : v.U 1 + 1 ≤ a * v.order 1 := by omega
    rw [Nat.sub_eq_zero_of_le h₁, mul_zero]
  · have h₀' : v.U 0 + 1 ≤ a * v.order 0 := by omega
    rw [Nat.sub_eq_zero_of_le h₀', zero_mul]
def seedEnd (s : Shape) (v : RectArgs) (d R : ℕ) : ℕ :=
  P1_7_6.seedEnd {s with U := v.U 1} (v.order 1) d
    (P1_7_6.seedEnd {s with U := v.U 0} (v.order 0) d R)
open P1_7_6 (lt_seedEnd) in
theorem lt_rectEnd (s : Shape) (v : RectArgs) (d R a : ℕ) :
    a < seedEnd s v d R ↔ a < R ∧ v.Fits (a+d) := by
  unfold seedEnd RectArgs.Fits
  rw [lt_seedEnd, lt_seedEnd]
  tauto
def orderEnd (s : Shape) (E : ℕ) (v : RectArgs) : ℕ :=
  seedEnd s v 0 (s.B/E+1)
theorem orderEnd_pos (s : Shape) (E : ℕ) (v : RectArgs) : 0 < orderEnd s E v :=
  (lt_rectEnd s v 0 (s.B/E+1) 0).mpr ⟨Nat.succ_pos _, by simp [RectArgs.Fits]⟩
def seedQuad (_ : Shape) (v : RectArgs) (d : ℕ) : Quad :=
  let x : ℤ := (v.U 0 : ℤ) + 1 - d * (v.order 0 : ℤ)
  let y : ℤ := (v.U 1 : ℤ) + 1 - d * (v.order 1 : ℤ)
  Quad.ofLines (2*x) (-2*(v.order 0 : ℤ)) y (-(v.order 1 : ℤ))
theorem seedQuad_eq (s : Shape) (v : RectArgs) (d a : ℕ) (ha : v.Fits (a+d)) :
    (seedQuad s v d).eval a = 2*(v.slots (a+d) : ℤ) := by
  have h₀ : (a+d)*v.order 0 ≤ v.U 0 + 1 := ha.1.trans (Nat.le_succ _)
  have h₁ : (a+d)*v.order 1 ≤ v.U 1 + 1 := ha.2.trans (Nat.le_succ _)
  simp only [seedQuad, Quad.eval_ofLines, RectArgs.slots, KoalaRect.rectSlots, Nat.cast_mul,
    Nat.cast_sub h₀, Nat.cast_sub h₁, Nat.cast_add, Nat.cast_one]
  ring
def scaledDebit (v : RectArgs) (N P h : ℕ) : ℤ :=
  240*(KoalaRect.rectDebit h N P v.U : ℤ)
def width (s : Shape) (h q j t : ℕ) : ℤ :=
  (s.m*agreement : ℕ)+(j : ℤ)-(131071-(h : ℤ))*q-2*(h : ℤ)*t
def surplus (h : ℕ) (b : Bank) (E : ℕ) (v : RectArgs) : ℤ :=
  (rectGain agreement h b.shape E v.U v.order : ℤ) - (rectDebit h b.nodeRows b.poleMoment v.U : ℤ)
def colEnd (s : Shape) (h t : ℕ) : ℕ :=
  linearEnd (2*h*t) (131071-h) (s.m*agreement) (s.B+1)
def edgeShift (s : Shape) (h t : ℕ) : ℕ :=
  2*h*t + (131071-h)*colEnd s h t + 1 - s.m*agreement
def innerEnd (s : Shape) (h E : ℕ) (v : RectArgs) (d t R : ℕ) : ℕ :=
  linearEnd (yStart E d t) (E-1) (colEnd s h t) (seedEnd s v d R)
def outerEnd (s : Shape) (h E : ℕ) (v : RectArgs) (d t R : ℕ) : ℕ :=
  min (t+1-edgeShift s h t)
    (linearEnd (yStart E d t) (E-1) (colEnd s h t+1) (seedEnd s v d R))
def widthOrigin (s : Shape) (h t : ℕ) : ℤ :=
  (s.m*agreement : ℕ) + (t : ℤ) - 2*(h : ℤ)*t
def innerQuad (s : Shape) (h E d t : ℕ) : Quad :=
  let D : ℤ := (131071-h : ℕ)
  let k : ℤ := colEnd s h t
  let l : ℤ := yStart E d t
  let p : ℤ := (E-1 : ℕ)
  P1_7_6.Quad.ofLines (k-l) (-p) (2*widthOrigin s h t-D*(l+k-1)) (-2-D*p)
def outerQuad (s : Shape) (h t : ℕ) : Quad :=
  ⟨2*(widthOrigin s h t-((131071-h : ℕ) : ℤ)*colEnd s h t), -2, 0⟩
def phaseBlock (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ) : ℤ :=
  let L := t-s.J
  let R := min t (orderEnd s E v-1)+1
  let c := seedQuad s v d
  intervalProduct c (innerQuad s h E d t) L (innerEnd s h E v d t R) +
    if colEnd s h t < s.B+1 then
      intervalProduct c (outerQuad s h t) L (outerEnd s h E v d t R)
    else 0
def blockSurplus (s : Shape) (N P h E : ℕ) (v : RectArgs) : ℤ :=
  (∑ t ∈ range (s.J+orderEnd s E v), (phaseBlock s h E v 0 t - phaseBlock s h E v 1 t)) -
    scaledDebit v N P h
def BlockChecks (s : Shape) (N P h E : ℕ) (v : RectArgs) : Prop :=
  0 < blockSurplus s N P h E v ∧ blockSurplus s N P h E v ≤ blockSurplus s N P (h+1) E v
end Lower6960.FarSummitTerminalArithmetic
end
section
namespace Lower6960.FarSummitTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots)
open HighCore82258 (Bank)
open P1_7_6 (rise_of_convex)
theorem width_cast (s : Shape) (h q j t : ℕ) (hh : h ≤ 131071) :
    (↑(s.m * agreement + j - q * (131071-h) - 2*h*t : ℕ) : ℤ) =
      max 0 (width s h q j t) := by
  rw [Nat.sub_sub]
  have hd : (↑(131071-h : ℕ) : ℤ) = 131071 - h := Nat.cast_sub hh
  have he : (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(q*(131071-h)+2*h*t : ℕ) : ℤ) =
      width s h q j t := by
    simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hd]
    ring
  generalize s.m*agreement+j = x at *
  generalize q*(131071-h)+2*h*t = y at *
  by_cases hxy : y ≤ x
  · rw [Int.ofNat_sub hxy, he, max_eq_right (by omega)]
  · have hz : x-y = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hz, Int.ofNat_zero, max_eq_left (by omega)]
private theorem width_convex (s : Shape) (h q j t : ℕ) :
    max 0 (width s (h+1) q j t) + max 0 (width s (h+1) q j t) ≤
      max 0 (width s h q j t) + max 0 (width s (h+2) q j t) := by
  have hlin : width s (h+1) q j t + width s (h+1) q j t =
      width s h q j t + width s (h+2) q j t := by
    simp only [width, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  by_cases hn : width s (h+1) q j t ≤ 0
  · rw [max_eq_left hn, zero_add]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · rw [max_eq_right (le_of_not_ge hn), hlin]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
private theorem weighted_convex (s : Shape) (h q j t c : ℕ) (hh : h+2 ≤ 131071) :
    let f := fun h => (↑(c * (s.m * agreement + j - q*(131071-h) - 2*h*t) : ℕ) : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  dsimp only
  simp only [Nat.cast_mul, width_cast s h q j t (by omega),
    width_cast s (h+1) q j t (by omega), width_cast s (h+2) q j t hh, ← mul_add]
  exact mul_le_mul_of_nonneg_left (width_convex s h q j t) (Int.natCast_nonneg c)
private theorem gain_convex (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h+2 ≤ 131071) :
    let f := fun h => (rectGain agreement h s E v.U v.order : ℤ)
    f (h+1) + f (h+1) ≤ f h + f (h+2) := by
  simp only [rectGain, shapeSum, Nat.cast_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  let g := (q-j)/E
  let raw := fun k a => s.m*agreement+j-q*(131071-k)-2*k*(j+a)
  let A := fun k => (↑(∑ a ∈ range g, (v.slots a - v.slots (a+1))*raw k a : ℕ) : ℤ)
  let B := fun k => (↑(v.slots g*raw k g : ℕ) : ℤ)
  simp only [Nat.cast_add]
  change A (h+1) + B (h+1) + (A (h+1) + B (h+1)) ≤ A h + B h + (A (h+2) + B (h+2))
  rw [add_add_add_comm (A (h+1)), add_add_add_comm (A h)]
  apply add_le_add
  · simp only [A, Nat.cast_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    exact weighted_convex s h q j (j+a) (v.slots a - v.slots (a+1)) hh
  · exact weighted_convex s h q j (j+(q-j)/E) (v.slots ((q-j)/E)) hh
private theorem debit_affine (h : ℕ) (b : Bank) (v : RectArgs) :
    (rectDebit (h+1) b.nodeRows b.poleMoment v.U : ℤ) + (rectDebit (h+1) b.nodeRows b.poleMoment v.U : ℤ) =
      (rectDebit h b.nodeRows b.poleMoment v.U : ℤ) + (rectDebit (h+2) b.nodeRows b.poleMoment v.U : ℤ) := by
  simp only [rectDebit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring
private theorem surplus_convex (h : ℕ) (b : Bank) (E : ℕ) (v : RectArgs) (hh : h+2 ≤ 131071) :
    surplus (h+1) b E v + surplus (h+1) b E v ≤
      surplus h b E v + surplus (h+2) b E v := by
  have hg := gain_convex b.shape h E v hh
  have hd := debit_affine h b v
  dsimp only at hg
  unfold surplus
  omega
theorem strict_of_first_difference {lo h : ℕ} {b : Bank} {E : ℕ} {v : RectArgs}
    (hl : lo ≤ h) (hh : h < 131071)
    (hpos : 0 < surplus lo b E v) (hrise : surplus lo b E v ≤ surplus (lo+1) b E v) :
    rectDebit h b.nodeRows b.poleMoment v.U < rectGain agreement h b.shape E v.U v.order := by
  have hmon := rise_of_convex (f := fun h => surplus h b E v)
    (fun n hn => surplus_convex n b E v (by omega)) hl hrise
  have hsur := hpos.trans_le hmon.1
  unfold surplus at hsur
  omega
end Lower6960.FarSummitTerminalArithmetic
end
section
namespace Lower6960.FarSummitTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape shapeSum slots triangle)
open P1_7_6 (sum_range_guard diagonal)
def phase (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : ℤ :=
  ∑ t ∈ range (s.J + orderEnd s E v), ∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
    (v.slots (a+d) : ℤ) *
      ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)
private theorem position_phases (s : Shape) (h E : ℕ) (v : RectArgs) (q j : ℕ) (hh : h ≤ 131071)
    (he : 0 < E) (hq : q ≤ s.B) (hj : j ≤ q) :
    let c := fun a => v.slots a
    let x := s.m*agreement+j-q*(131071-h)
    let g := (q-j)/E
    let f := fun d a => (c (a+d) : ℤ)*max 0 (width s h q j (j+a))
    (↑((∑ a ∈ range g, (c a - c (a+1))*(x-2*h*(j+a))) + c g*(x-2*h*(j+g)) : ℕ) : ℤ) =
      (∑ a ∈ range (orderEnd s E v), if j+E*(a+0) ≤ q then f 0 a else 0) -
      (∑ a ∈ range (orderEnd s E v), if j+E*(a+1) ≤ q then f 1 a else 0) := by
  dsimp only
  let g := (q-j)/E
  let f := fun d a => (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a))
  have step (a : ℕ) : v.slots (a+1) ≤ v.slots a :=
    rectSlots_antitone v.U v.order (by omega)
  have hdiff :
      (↑((∑ a ∈ range g, (v.slots a - v.slots (a+1)) *
          (s.m*agreement+j-q*(131071-h)-2*h*(j+a))) +
        v.slots g*(s.m*agreement+j-q*(131071-h)-2*h*(j+g)) : ℕ) : ℤ) =
      (∑ a ∈ range (g+1), f 0 a) - ∑ a ∈ range g, f 1 a := by
    rw [sum_range_succ, Nat.cast_add, Nat.cast_sum]
    rw [show (∑ a ∈ range g, f 0 a) + f 0 g - (∑ a ∈ range g, f 1 a) =
        ((∑ a ∈ range g, f 0 a) - (∑ a ∈ range g, f 1 a)) + f 0 g by ring,
      ← sum_sub_distrib]
    simp only [Nat.cast_mul, width_cast s h _ _ _ hh, f, Nat.add_zero]
    have hs (a : ℕ) :
        (↑(v.slots a - v.slots (a+1) : ℕ) : ℤ) =
          (v.slots a : ℤ) - v.slots (a+1) := Int.ofNat_sub (step a)
    simp only [hs, sub_mul]
  rw [hdiff]
  have hz (d a : ℕ) (ha : orderEnd s E v ≤ a) (hg : a+d ≤ g) : f d a = 0 := by
    have hcap : g ≤ s.B/E := Nat.div_le_div_right (by omega)
    have hab : a < s.B/E+1 := by omega
    have hfit : ¬ v.Fits (a+d) := by
      intro h
      have hmono (i : Fin 2) : (a+0)*v.order i ≤ (a+d)*v.order i :=
        Nat.mul_le_mul_right _ (by omega)
      have hf : v.Fits (a+0) := ⟨(hmono 0).trans h.1, (hmono 1).trans h.2⟩
      exact (not_lt_of_ge ha) ((lt_rectEnd s v 0 (s.B/E+1) a).mpr ⟨hab,hf⟩)
    simp [f, slots_eq_zero v _ hfit]
  have hdiv (a d : ℕ) : j+E*(a+d) ≤ q ↔ a+d ≤ g := by
    rw [Nat.le_div_iff_mul_le he, Nat.mul_comm (a+d) E]
    omega
  rw [sum_range_guard (g+1) _ (fun a ha hb => hz 0 a ha (by omega)),
    sum_range_guard g _ (fun a ha hb => hz 1 a ha (by omega))]
  have hzero (a : ℕ) : j+E*a ≤ q ↔ a ≤ g := by simpa using hdiv a 0
  simp only [hzero, Nat.add_zero, Nat.lt_succ_iff, Nat.add_one_le_iff, f]
private def phaseQ (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : ℤ :=
  ∑ q ∈ range (s.B+1), ∑ j ∈ range (s.J+1), ∑ a ∈ range (orderEnd s E v),
    if j + E*(a+d) ≤ q then
      (v.slots (a+d) : ℤ) * max 0 (width s h q j (j+a)) else 0
private theorem phaseQ_expand (s : Shape) (h E : ℕ) (v : RectArgs) (d q : ℕ) :
    (∑ j ∈ range (min q s.J+1), ∑ a ∈ range (orderEnd s E v),
      if j+E*(a+d) ≤ q then (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a)) else 0) =
    ∑ j ∈ range (s.J+1), ∑ a ∈ range (orderEnd s E v),
      if j+E*(a+d) ≤ q then (v.slots (a+d) : ℤ)*max 0 (width s h q j (j+a)) else 0 := by
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
  intro j hj hnot
  simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hj hnot
  apply sum_eq_zero
  intro a _
  rw [ite_eq_right (by omega)]
private theorem gain_eq_phaseQ (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h ≤ 131071) (he : 0 < E) :
    (rectGain agreement h s E v.U v.order : ℤ) = phaseQ s h E v 0 - phaseQ s h E v 1 := by
  unfold rectGain shapeSum phaseQ
  push_cast only [Nat.cast_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← phaseQ_expand s h E v 0 q, ← phaseQ_expand s h E v 1 q, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mem_range, Nat.lt_succ_iff] at hq hj
  exact position_phases s h E v q j hh he hq (hj.trans (min_le_left _ _))
private theorem phaseQ_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d : ℕ) : phaseQ s h E v d = phase s h E v d := by
  have hR : orderEnd s E v-1+1 = orderEnd s E v := by
    exact Nat.sub_add_cancel (orderEnd_pos s E v)
  unfold phaseQ phase
  rw [sum_comm]
  conv_lhs =>
    enter [2, j]
    rw [sum_comm]
  conv_lhs =>
    rw [← hR]
    rw [diagonal]
  rw [Nat.add_assoc, hR]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro a ha
  have hta : t-a+a = t := Nat.sub_add_cancel (by have := (mem_Ico.mp ha).2; omega)
  rw [mul_sum, ← sum_filter]
  have hf : (range (s.B+1)).filter (fun q => t-a+E*(a+d) ≤ q) =
      Ico (t-a+E*(a+d)) (s.B+1) := by
    ext q
    simp only [mem_range, mem_filter, mem_Ico]
    tauto
  rw [hf, hta]
theorem gain_eq_phases (s : Shape) (h E : ℕ) (v : RectArgs) (hh : h ≤ 131071) (he : 0 < E) :
    (rectGain agreement h s E v.U v.order : ℤ) = phase s h E v 0 - phase s h E v 1 := by
  rw [gain_eq_phaseQ s h E v hh he, phaseQ_eq, phaseQ_eq]
end Lower6960.FarSummitTerminalArithmetic
end
section
namespace Lower6960.FarSummitTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
export P1_7_6 (lt_linearEnd)
open K1_14_2_1 (twice_sum_linear)
private theorem width_eq_cast (s : Shape) (h q j t : ℕ) (hh : h ≤ 131071) :
    width s h q j t = (↑(s.m*agreement+j : ℕ) : ℤ) -
      (↑(2*h*t+(131071-h)*q : ℕ) : ℤ) := by
  simp only [width, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hh, Nat.cast_ofNat]
  ring
theorem width_sum (s : Shape) (h t j l : ℕ) (hh : h ≤ 131071) (hj : j ≤ 131071-h) :
    (∑ q ∈ Ico l (s.B+1), max 0 (width s h q j t)) =
      (∑ q ∈ Ico l (colEnd s h t), width s h q j t) +
        if colEnd s h t < s.B+1 ∧ l ≤ colEnd s h t ∧ edgeShift s h t ≤ j then
          width s h (colEnd s h t) j t else 0 := by
  let k := colEnd s h t
  let D := 131071-h
  have hk (q : ℕ) : q < k ↔ q < s.B+1 ∧ 2*h*t + D*q < s.m*agreement :=
    lt_linearEnd _ _ _ _ _
  have hkB : k ≤ s.B+1 := by
    by_contra! h
    exact (Nat.lt_irrefl _) ((hk (s.B+1)).mp h).1
  have hpos (q : ℕ) (hq : q < k) : 0 ≤ width s h q j t := by
    have hp := ((hk q).mp hq).2
    rw [width_eq_cast s h q j t hh]
    change 2*h*t+D*q < s.m*agreement at hp
    change 0 ≤ (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*q : ℕ) : ℤ)
    omega
  have hsum : (∑ q ∈ Ico l k, max 0 (width s h q j t)) = ∑ q ∈ Ico l k, width s h q j t := by
    apply sum_congr rfl
    intro q hq
    exact max_eq_right (hpos q (mem_Ico.mp hq).2)
  by_cases hb : k < s.B+1
  · have hbase : s.m*agreement ≤ 2*h*t + D*k := by
      by_contra! he
      exact (Nat.lt_irrefl _) ((hk k).mpr ⟨hb,he⟩)
    have hzero (q : ℕ) (hq : k < q) : max 0 (width s h q j t) = 0 := by
      have hm : D*(k+1) ≤ D*q := Nat.mul_le_mul_left D (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      apply max_eq_left
      rw [width_eq_cast s h q j t hh]
      change j ≤ D at hj
      change (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*q : ℕ) : ℤ) ≤ 0
      omega
    have hrestrict :
        (∑ q ∈ Ico l (s.B+1), max 0 (width s h q j t)) =
          ∑ q ∈ Ico l (k+1), max 0 (width s h q j t) := by
      symm
      apply sum_subset
      · intro q hq
        obtain ⟨ha,he⟩ := mem_Ico.mp hq
        exact mem_Ico.mpr ⟨ha,by omega⟩
      · intro q hq hn
        obtain ⟨ha,he⟩ := mem_Ico.mp hq
        exact hzero q (by
          by_contra! hle
          exact hn (mem_Ico.mpr ⟨ha,by omega⟩))
    change _ = (∑ q ∈ Ico l k, _) + if k < s.B+1 ∧ l ≤ k ∧ edgeShift s h t ≤ j then _ else _
    rw [hrestrict]
    by_cases hl : l ≤ k
    · rw [sum_Ico_succ_top hl, hsum]
      simp only [hb, hl, true_and]
      congr 1
      have hsign : 0 < width s h k j t ↔ edgeShift s h t ≤ j := by
        rw [width_eq_cast s h k j t hh]
        change (0 : ℤ) < (↑(s.m*agreement+j : ℕ) : ℤ) - (↑(2*h*t+D*k : ℕ) : ℤ) ↔
          2*h*t+D*k+1-s.m*agreement ≤ j
        omega
      by_cases hw : edgeShift s h t ≤ j
      · rw [ite_eq_left hw, max_eq_right ((hsign.mpr hw).le)]
      · rw [ite_eq_right hw, max_eq_left (by have := mt hsign.mp hw; omega)]
    · have he : Ico l (k+1) = ∅ := Ico_eq_empty_of_le (by omega)
      have hf : Ico l k = ∅ := Ico_eq_empty_of_le (by omega)
      simp [he,hf,hl]
  · have he : k = s.B+1 := by omega
    change _ = (∑ q ∈ Ico l k, _) + if k < s.B+1 ∧ l ≤ k ∧ edgeShift s h t ≤ j then _ else _
    rw [← he, hsum]
    simp
theorem twice_width_interval (s : Shape) (h t j l k : ℕ) (hh : h ≤ 131071)
    (hl : l ≤ k) :
    2 * (∑ q ∈ Ico l k, width s h q j t) =
      ((k : ℤ)-l) * (2*((s.m*agreement : ℕ)+(j : ℤ)-2*(h : ℤ)*t) -
        ((131071-h : ℕ) : ℤ)*((l : ℤ)+k-1)) := by
  rw [sum_Ico_eq_sum_range]
  have hf (a : ℕ) : width s h (l+a) j t =
      width s h l j t + (-((131071-h : ℕ) : ℤ))*(a : ℤ) := by
    simp only [width, Nat.cast_add, Nat.cast_sub hh, Nat.cast_ofNat]
    ring
  simp_rw [hf]
  rw [twice_sum_linear]
  simp only [Nat.cast_sub hl, width, Nat.cast_sub hh, Nat.cast_ofNat]
  ring
end Lower6960.FarSummitTerminalArithmetic
end
section
namespace Lower6960.FarSummitTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape slots triangle)
open P1_7_6 (intervalProduct_eq)
open P1_7_6 (yStart_eq sum_clipped)
private theorem widthOrigin_eq (s : Shape) (h t a q : ℕ) (hh : h ≤ 131071) (ha : a ≤ t) :
    width s h q (t-a) t = widthOrigin s h t - a - ((131071-h : ℕ) : ℤ)*q := by
  simp only [width, widthOrigin, Nat.cast_sub hh, Nat.cast_sub ha, Nat.cast_ofNat]
  ring
private theorem innerQuad_eq (s : Shape) (h E d t a : ℕ) (hh : h ≤ 131071)
    (he : 0 < E) (ha : a ≤ t) (hl : t-a+E*(a+d) ≤ colEnd s h t) :
    2*(∑ q ∈ Ico (t-a+E*(a+d)) (colEnd s h t), width s h q (t-a) t) =
      (innerQuad s h E d t).eval a := by
  rw [twice_width_interval s h t (t-a) _ _ hh hl, innerQuad, P1_7_6.Quad.eval_ofLines,
    yStart_eq E d t a he ha]
  simp only [widthOrigin, Nat.cast_sub ha, Nat.cast_add, Nat.cast_mul]
  ring
private theorem outerQuad_eq (s : Shape) (h t a : ℕ) (hh : h ≤ 131071) (ha : a ≤ t) :
    2*width s h (colEnd s h t) (t-a) t = (outerQuad s h t).eval a := by
  rw [widthOrigin_eq s h t a _ hh ha]
  simp only [outerQuad, P1_7_6.Quad.eval]
  ring
theorem phaseBlock_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ)
    (hh : h ≤ 131071) (hj : s.J ≤ 131071-h) (he : 0 < E) :
    240*(∑ a ∈ Ico (t-s.J) (min t (orderEnd s E v-1)+1),
      (v.slots (a+d) : ℤ) *
        ∑ q ∈ Ico (t-a+E*(a+d)) (s.B+1), max 0 (width s h q (t-a) t)) =
      phaseBlock s h E v d t := by
  let L := t-s.J
  let R := min t (orderEnd s E v-1)+1
  let k := colEnd s h t
  let l := fun a => t-a+E*(a+d)
  let c := fun a => (v.slots (a+d) : ℤ)
  let inner := fun a => ∑ q ∈ Ico (l a) k, width s h q (t-a) t
  let outer := fun a =>
    if k < s.B+1 ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a then width s h k (t-a) t else 0
  let R₁ := innerEnd s h E v d t R
  let R₂ := outerEnd s h E v d t R
  have ht (a : ℕ) (ha : a < R) : a ≤ t :=
    (Nat.le_of_lt_succ ha).trans (min_le_left _ _)
  have hcore (a : ℕ) : a < R₁ ↔ a < R ∧ v.Fits (a+d) ∧ l a < k := by
    simp only [R₁, innerEnd, lt_linearEnd, lt_rectEnd]
    constructor
    · rintro ⟨⟨ha,hv⟩,hk⟩
      exact ⟨ha,hv,by simpa only [l,yStart_eq E d t a he (ht a ha)] using hk⟩
    · rintro ⟨ha,hv,hk⟩
      exact ⟨⟨ha,hv⟩,by simpa only [l,yStart_eq E d t a he (ht a ha)] using hk⟩
  have hedge (a : ℕ) :
      a < R₂ ↔ a < R ∧ v.Fits (a+d) ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a := by
    simp only [R₂, outerEnd, lt_min_iff, lt_linearEnd, lt_rectEnd]
    constructor
    · rintro ⟨hs,⟨ha,hv⟩,hk⟩
      refine ⟨ha,hv,?_,by omega⟩
      simpa only [l,yStart_eq E d t a he (ht a ha), Nat.lt_succ_iff] using hk
    · rintro ⟨ha,hv,hk,hs⟩
      refine ⟨by have := ht a ha; omega,⟨ha,hv⟩,?_⟩
      simpa only [l,yStart_eq E d t a he (ht a ha), Nat.lt_succ_iff] using hk
  have hw (a : ℕ) (ha : a ∈ Ico L R) :
      (∑ q ∈ Ico (l a) (s.B+1), max 0 (width s h q (t-a) t)) = inner a + outer a := by
    obtain ⟨ha₀,_⟩ := mem_Ico.mp ha
    exact width_sum s h t (t-a) (l a) hh ((by dsimp [L] at ha₀; omega : t-a ≤ s.J).trans hj)
  have hsplit :
      (∑ a ∈ Ico L R, c a * ∑ q ∈ Ico (l a) (s.B+1), max 0 (width s h q (t-a) t)) =
        (∑ a ∈ Ico L R, c a * inner a) + (∑ a ∈ Ico L R, c a * outer a) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun a ha => by rw [hw a ha, mul_add])
  have normalize (x y : ℤ) : 4*(x*y) = (2*x)*(2*y) := by ring
  have hi :
      4*(∑ a ∈ Ico L R, c a * inner a) =
        ∑ a ∈ Ico L R₁, (seedQuad s v d).eval a * (innerQuad s h E d t).eval a := by
    rw [mul_sum]
    apply sum_clipped (fun a ha => ((hcore a).mp ha).1)
    · intro a ha hn
      have haR := (mem_Ico.mp ha).2
      by_cases hv : v.Fits (a+d)
      · have hl : k ≤ l a := by
          by_contra! hl
          exact (Nat.not_lt_of_ge hn) ((hcore a).mpr ⟨haR,hv,hl⟩)
        simp [inner, Ico_eq_empty_of_le hl]
      · simp [c, slots_eq_zero v _ hv]
    · intro a ha
      obtain ⟨haR,hv,hl⟩ := (hcore a).mp (mem_Ico.mp ha).2
      rw [normalize, seedQuad_eq s v d a hv, ← innerQuad_eq s h E d t a hh he (ht a haR) hl.le]
  have ho :
      240*(∑ a ∈ Ico L R, c a * outer a) =
        if k < s.B+1 then intervalProduct (seedQuad s v d) (outerQuad s h t) L R₂ else 0 := by
    by_cases hk : k < s.B+1
    · rw [ite_eq_left hk, ← intervalProduct_eq, show (240 : ℤ) = 60*4 by decide, mul_assoc, mul_sum]
      congr 1
      apply sum_clipped (fun a ha => ((hedge a).mp ha).1)
      · intro a ha hn
        have haR := (mem_Ico.mp ha).2
        by_cases hv : v.Fits (a+d)
        · have hbound : ¬(k < s.B+1 ∧ l a ≤ k ∧ edgeShift s h t ≤ t-a) :=
            fun ⟨_,hl,hs⟩ => (Nat.not_lt_of_ge hn) ((hedge a).mpr ⟨haR,hv,hl,hs⟩)
          simp only [outer, ite_eq_right hbound, mul_zero]
        · simp [c, slots_eq_zero v _ hv]
      · intro a ha
        obtain ⟨haR,hv,hl,hs⟩ := (hedge a).mp (mem_Ico.mp ha).2
        rw [normalize, seedQuad_eq s v d a hv, ← outerQuad_eq s h t a hh (ht a haR)]
        simp only [outer, hk, hl, hs, and_self, ite_true]
        rfl
    · simp [outer, hk]
  change _ = intervalProduct _ _ L R₁ + if k < s.B+1 then intervalProduct _ _ L R₂ else 0
  rw [hsplit, mul_add, ho, ← intervalProduct_eq (seedQuad s v d) (innerQuad s h E d t), ← hi]
  ring
theorem blockSurplus_eq (b : HighCore82258.Bank) (h E : ℕ) (v : RectArgs)
    (hh : h ≤ 131071) (hj : b.shape.J ≤ 131071-h) (he : 0 < E) :
    blockSurplus b.shape b.nodeRows b.poleMoment h E v = 240*surplus h b E v := by
  unfold blockSurplus scaledDebit surplus
  rw [gain_eq_phases b.shape h E v hh he, mul_sub]
  congr 1
  unfold phase
  rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [phaseBlock_eq _ _ _ _ _ _ hh hj he, phaseBlock_eq _ _ _ _ _ _ hh hj he]
end Lower6960.FarSummitTerminalArithmetic
end
section
namespace Lower6960.FarSummitTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P1_7_6 (intervalProduct_eq)
open P1_7_6_4 (Core corePrefix diagonalCore)
def bankCore (s : Shape) (h E : ℕ) (v : RectArgs) (d k : ℕ) : Core :=
  let D : ℤ := (131071-h : ℕ)
  let p : ℤ := (E-1 : ℕ)
  let w : ℤ := (E*d : ℕ)
  ⟨k,E*d,E-1,seedEnd s v d (orderEnd s E v),seedQuad s v d,
    ⟨(k : ℤ)-w,-p⟩, ⟨2*(s.m*agreement : ℕ)-D*(w+k-1),-2-D*p⟩,
    2-4*(h : ℤ)-D⟩
def outerPart (s : Shape) (h E : ℕ) (v : RectArgs) (d t : ℕ) : ℤ :=
  if colEnd s h t < s.B+1 then
    intervalProduct (seedQuad s v d) (outerQuad s h t) (t-s.J)
      (outerEnd s h E v d t (min t (orderEnd s E v-1)+1))
  else 0
private theorem diagonal_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d t k : ℕ) (hk : colEnd s h t = k) :
    phaseBlock s h E v d t = 60*diagonalCore (bankCore s h E v d k) s.J t + outerPart s h E v d t := by
  let C := bankCore s h E v d k
  let R := min t (orderEnd s E v-1)+1
  change intervalProduct (seedQuad s v d) (innerQuad s h E d t) (t-s.J)
      (innerEnd s h E v d t R) + outerPart s h E v d t =
    60*diagonalCore C s.J t + outerPart s h E v d t
  rw [← intervalProduct_eq, diagonalCore, ← sum_filter]
  congr 2
  have hmem : Ico (t-s.J) (innerEnd s h E v d t R) =
      (range C.cap).filter (fun a => a ≤ t ∧ t < a+(s.J+1) ∧ t+(C.offset+C.step*a) < C.column) := by
    have hend := orderEnd_pos s E v
    have hp (a : ℕ) : a < R ↔ a ≤ t ∧ a < orderEnd s E v := by
      dsimp [R]
      omega
    ext a
    simp only [mem_Ico, mem_filter, mem_range, C, bankCore, innerEnd, lt_linearEnd, lt_rectEnd,
      hk, yStart]
    rw [hp]
    constructor
    · rintro ⟨hla,⟨⟨hat,haord⟩,hfit⟩,hcol⟩
      exact ⟨⟨haord,hfit⟩,hat,by omega,by omega⟩
    · rintro ⟨⟨haord,hfit⟩,hat,htj,hcol⟩
      exact ⟨by omega,⟨⟨hat,haord⟩,hfit⟩,by omega⟩
  apply sum_congr hmem
  intro a _
  have ht : (innerQuad s h E d t).eval a = C.term a t := by
    simp only [C, bankCore, Core.term, P1_7_6_4.Line.at, innerQuad, hk, P1_7_6.Quad.eval_ofLines,
      widthOrigin, yStart, Nat.cast_add]
    ring
  rw [ht]
  rfl
private theorem colEnd_lt (s : Shape) (h t q : ℕ) :
    q < colEnd s h t ↔ q < s.B+1 ∧ 2*h*t+(131071-h)*q < s.m*agreement :=
  lt_linearEnd _ _ _ _ _
private theorem outer_sum (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) (hJ : s.J < 2*h)
    (hk : ∀ t ∈ Ico l r, colEnd s h t = k) :
    (∑ t ∈ Ico l r, outerPart s h E v d t) = if l < r then outerPart s h E v d l else 0 := by
  by_cases hl : l < r
  · rw [ite_eq_left hl]
    have hkl := hk l (mem_Ico.mpr ⟨le_rfl,hl⟩)
    apply sum_eq_single l
    · intro t ht hne
      have hat : l+1 ≤ t := by have := (mem_Ico.mp ht).1; omega
      have hkt := hk t ht
      unfold outerPart
      rw [hkt]
      split
      next hb =>
        have htop : s.m*agreement ≤ 2*h*l+(131071-h)*k := by
          by_contra! hpos
          exact (Nat.lt_irrefl _) (hkl ▸ (colEnd_lt s h l k).mpr ⟨hb,hpos⟩)
        have hstep := Nat.mul_le_mul_left (2*h) hat
        rw [Nat.mul_add, Nat.mul_one] at hstep
        have he : s.J < edgeShift s h t := by unfold edgeShift; rw [hkt]; omega
        have hz : outerEnd s h E v d t (min t (orderEnd s E v-1)+1) ≤ t-s.J :=
          (min_le_left _ _).trans (by omega)
        exact ite_eq_right (not_lt_of_ge hz)
      next => rfl
    · exact fun h => (h (mem_Ico.mpr ⟨le_rfl,hl⟩)).elim
  · simp [hl, Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
def groupValue (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) : ℤ :=
  if l < r then
    let C := bankCore s h E v d k
    corePrefix C s.J r - corePrefix C s.J l + 6*outerPart s h E v d l
  else 0
theorem groupValue_eq (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) (hJ : s.J < 2*h)
    (hk : ∀ t ∈ Ico l r, colEnd s h t = k) :
    groupValue s h E v d l r k = 6*(∑ t ∈ Ico l r, phaseBlock s h E v d t) := by
  unfold groupValue
  by_cases hl : l < r
  · rw [ite_eq_left hl]
    let C := bankCore s h E v d k
    change corePrefix C s.J r - corePrefix C s.J l + 6*outerPart s h E v d l = _
    have hs : (∑ t ∈ Ico l r, phaseBlock s h E v d t) =
        ∑ t ∈ Ico l r, (60*diagonalCore C s.J t + outerPart s h E v d t) :=
      sum_congr rfl fun t ht => diagonal_eq s h E v d t k (hk t ht)
    rw [hs, sum_add_distrib, ← mul_sum, outer_sum s h E v d l r k hJ hk, ite_eq_left hl]
    simp only [corePrefix, Core.prefix_eq, diagonalCore]
    rw [sum_Ico_eq_sub _ hl.le]
    ring
  · simp [hl, Ico_eq_empty_of_le (Nat.le_of_not_gt hl)]
end Lower6960.FarSummitTerminalArithmetic
end
section
namespace Lower6960.FarSummitTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open Finset
open K1_14 (Shape)
open P0_10_5 (Row scan)
open P0_10_5 (scan_sum)
def boundary (s : Shape) (h n i : ℕ) : ℕ :=
  if i = 0 then 0
  else linearEnd ((131071-h)*(s.B+1-i)) (2*h) (s.m*agreement) n
private theorem lt_boundary (s : Shape) (h n i t : ℕ) (hi : 0 < i) (hB : i ≤ s.B+1) :
    t < boundary s h n i ↔ t < n ∧ s.B+1-i < colEnd s h t := by
  have hb : s.B+1-i < s.B+1 := by omega
  simp only [boundary, ite_eq_right (Nat.ne_of_gt hi), colEnd, lt_linearEnd, hb, true_and, add_comm]
private theorem boundary_step (s : Shape) (h n i : ℕ) (hi : i+1 ≤ s.B+1) :
    boundary s h n i ≤ boundary s h n (i+1) := by
  by_cases hz : i = 0
  · simp [hz,boundary]
  by_contra! hn
  let t := boundary s h n (i+1)
  obtain ⟨ht,hk⟩ := (lt_boundary s h n i t (by omega) (by omega)).mp hn
  exact (Nat.lt_irrefl _) ((lt_boundary s h n (i+1) t (by omega) hi).mpr ⟨ht,by omega⟩)
private theorem group_column (s : Shape) (h n i t : ℕ) (hi : i+1 ≤ s.B+1)
    (ht : t ∈ Ico (boundary s h n i) (boundary s h n (i+1))) :
    colEnd s h t = s.B+1-i := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp ht
  obtain ⟨htn,hq⟩ := (lt_boundary s h n (i+1) t (by omega) hi).mp hr
  have hu : colEnd s h t ≤ s.B+1-i := by
    by_contra! hh
    by_cases hz : i = 0
    · subst i
      have he : s.B+1 < colEnd s h t := by simpa using hh
      exact (Nat.lt_irrefl _) ((lt_linearEnd _ _ _ _ _).mp he).1
    · exact (not_lt_of_ge hl) ((lt_boundary s h n i t (by omega) (by omega)).mpr ⟨htn,hh⟩)
  omega
private theorem sum_groups (s : Shape) (h n count : ℕ) (hc : count ≤ s.B+1) (f : ℕ → ℤ) :
    (∑ i ∈ range count, ∑ t ∈ Ico (boundary s h n i) (boundary s h n (i+1)), f t) =
      ∑ t ∈ range (boundary s h n count), f t := by
  induction count with
  | zero => simp [boundary]
  | succ i ih =>
    rw [sum_range_succ, ih (by omega : i ≤ s.B+1), sum_range_add_sum_Ico f (boundary_step s h n i hc)]
def runValue (s : Shape) (h E : ℕ) (v : RectArgs) (n i : ℕ) : ℤ :=
  let l := boundary s h n i
  let r := boundary s h n (i+1)
  let k := s.B+1-i
  groupValue s h E v 0 l r k - groupValue s h E v 1 l r k
def runRow (s : Shape) (h E : ℕ) (v : RectArgs) (n i : ℕ) : Row :=
  ⟨true,runValue s h E v n i,runValue s (h+1) E v n i⟩
private theorem run_sum (s : Shape) (h E : ℕ) (v : RectArgs) (n count : ℕ) (hc : count ≤ s.B+1)
    (hJ : s.J < 2*h) (hb : boundary s h n count = n) :
    (∑ i ∈ range count, runValue s h E v n i) =
      6*(∑ t ∈ range n, (phaseBlock s h E v 0 t - phaseBlock s h E v 1 t)) := by
  conv_rhs => rw [← hb, ← sum_groups s h n count hc, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hc' : i+1 ≤ s.B+1 := Nat.le_trans (mem_range.mp hi) hc
  have hk := fun t ht => group_column s h n i t hc' ht
  rw [runValue, groupValue_eq _ _ _ _ _ _ _ _ hJ hk,
    groupValue_eq _ _ _ _ _ _ _ _ hJ hk, sum_sub_distrib]
  ring
theorem checks_of_runs (s : Shape) (N P h E : ℕ) (v : RectArgs) (n count : ℕ) (left next cost costNext : ℤ)
    (hn : s.J+orderEnd s E v = n) (hc : count ≤ s.B+1) (hJ : s.J < 2*h)
    (hb : boundary s h n count = n) (hbNext : boundary s (h+1) n count = n)
    (hs : scan (runRow s h E v n) 0 count = ⟨true,left,next⟩)
    (hl : 6*scaledDebit v N P h = cost) (hr : 6*scaledDebit v N P (h+1) = costNext)
    (hp : cost < left) (hd : left+costNext ≤ next+cost) :
    BlockChecks s N P h E v := by
  have hbase := scan_sum (runRow s h E v n) 0 count false
  have hnext := scan_sum (runRow s h E v n) 0 count true
  rw [hs] at hbase hnext
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_add, runRow] at hbase hnext
  rw [run_sum s h E v n count hc hJ hb] at hbase
  rw [run_sum s (h+1) E v n count hc (by omega) hbNext] at hnext
  unfold BlockChecks blockSurplus
  rw [hn]
  omega
end Lower6960.FarSummitTerminalArithmetic
end
section
namespace Lower6960.FarSummitTerminalArithmetic
open P1_7_6 (Quad linearEnd intervalProduct yStart prefixProduct)
open P1_7_6_4 (Line Cubic Core windowCubic prefixCubic cubicInterval corePrefix)
open KoalaRect (rectGain rectDebit rectSlots_antitone)
open K1_14 (Shape)
open P0_10_5 (Row scan)
private abbrev ZN := ℕ × ℕ
private def znVal (x : ZN) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)
private def znNat (n : ℕ) : ZN := (n, 0)
private def znAdd (a b : ZN) : ZN := (Nat.add a.1 b.1, Nat.add a.2 b.2)
private def znSub (a b : ZN) : ZN := (Nat.add a.1 b.2, Nat.add a.2 b.1)
private def znMul (a b : ZN) : ZN :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
private def znScale (k : ℕ) (a : ZN) : ZN := (Nat.mul k a.1, Nat.mul k a.2)
private def znBeq (a : ZN) (z : ℕ) : Bool := Nat.beq a.1 (Nat.add a.2 z)
private theorem znAdd_val (a b : ZN) : znVal (znAdd a b) = znVal a + znVal b := by
  unfold znVal znAdd; simp only [Nat.add_eq, Nat.cast_add]; ring
private theorem znSub_val (a b : ZN) : znVal (znSub a b) = znVal a - znVal b := by
  unfold znVal znSub; simp only [Nat.add_eq, Nat.cast_add]; ring
private theorem znMul_val (a b : ZN) : znVal (znMul a b) = znVal a * znVal b := by
  unfold znVal znMul; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]; ring
private theorem znScale_val (k : ℕ) (a : ZN) : znVal (znScale k a) = (k : ℤ) * znVal a := by
  unfold znVal znScale; simp only [Nat.mul_eq, Nat.cast_mul]; ring
private theorem znBeq_eq {a : ZN} {z : ℕ} (h : znBeq a z = true) : znVal a = (z : ℤ) := by
  unfold znBeq at h; have he := Nat.eq_of_beq_eq_true h
  unfold znVal; simp only [Nat.add_eq] at he; omega
private def mnN (x y : ℕ) : ℕ := Nat.sub x (Nat.sub x y)
private theorem mnN_eq (x y : ℕ) : mnN x y = min x y := by unfold mnN; simp only [Nat.sub_eq]; omega
private def linEndN (base step bound cap : ℕ) : ℕ :=
  cond (Nat.blt base bound)
    (cond (Nat.beq step 0) cap (mnN cap (Nat.add (Nat.div (Nat.sub (Nat.sub bound 1) base) step) 1)))
    0
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem linEndN_eq (base step bound cap : ℕ) :
    linEndN base step bound cap = linearEnd base step bound cap := by
  unfold linEndN linearEnd
  by_cases h1 : base < bound
  · rw [Nat.blt_eq.mpr h1, Bool.cond_true, ite_eq_left h1]
    by_cases h2 : step = 0
    · subst h2; simp
    · have hb : Nat.beq step 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using h2
      rw [hb, Bool.cond_false, ite_eq_right h2, mnN_eq]; rfl
  · have hb : Nat.blt base bound = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h1
    rw [hb, Bool.cond_false, ite_eq_right h1]
private def seedEnd1N (U v d R : ℕ) : ℕ :=
  cond (Nat.beq v 0) R (mnN R (Nat.sub (Nat.add (Nat.div U v) 1) d))
private theorem seedEnd1N_eq (s : Shape) (v d R : ℕ) :
    seedEnd1N s.U v d R = P1_7_6.seedEnd s v d R := by
  unfold seedEnd1N P1_7_6.seedEnd
  by_cases hv : v = 0
  · subst hv; simp
  · have hb : Nat.beq v 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using hv
    rw [hb, Bool.cond_false, ite_eq_right hv, mnN_eq]; rfl
private def seedEndN (U0 U1 o0 o1 d R : ℕ) : ℕ :=
  seedEnd1N U1 o1 d (seedEnd1N U0 o0 d R)
private theorem seedEndN_eq (s : Shape) (v : RectArgs) (d R : ℕ) :
    seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d R = seedEnd s v d R := by
  unfold seedEndN seedEnd
  rw [← seedEnd1N_eq {s with U := v.U 0}, ← seedEnd1N_eq {s with U := v.U 1}]
private structure ZLine where
  b : ZN
  s : ZN
private structure ZQuad where
  c : ZN
  l : ZN
  q : ZN
private structure ZCubic where
  c0 : ZN
  c1 : ZN
  c2 : ZN
  c3 : ZN
private def zLineVal (l : ZLine) : Line := ⟨znVal l.b, znVal l.s⟩
private def zQuadVal (q : ZQuad) : Quad := ⟨znVal q.c, znVal q.l, znVal q.q⟩
private def zCubicVal (p : ZCubic) : Cubic := ⟨znVal p.c0, znVal p.c1, znVal p.c2, znVal p.c3⟩
private def zQuadOfLines (x y z w : ZN) : ZQuad :=
  ⟨znMul x z, znAdd (znMul x w) (znMul y z), znMul y w⟩
private theorem zQuadOfLines_val (x y z w : ZN) :
    zQuadVal (zQuadOfLines x y z w) = Quad.ofLines (znVal x) (znVal y) (znVal z) (znVal w) := by
  simp only [zQuadVal, zQuadOfLines, Quad.ofLines, znMul_val, znAdd_val]
private def zLineSub (l r : ZLine) : ZLine := ⟨znSub l.b r.b, znSub l.s r.s⟩
private def zLineAddC (l : ZLine) (c : ZN) : ZLine := ⟨znAdd l.b c, l.s⟩
private def zLineScale (l : ZLine) (c : ZN) : ZLine := ⟨znMul c l.b, znMul c l.s⟩
private def zLineShift (l r : ZLine) (c : ZN) : ZLine :=
  ⟨znAdd l.b (znMul c r.b), znAdd l.s (znMul c r.s)⟩
private def zCubicLines (x y z : ZLine) : ZCubic :=
  let q := zQuadOfLines x.b x.s y.b y.s
  ⟨znMul q.c z.b, znAdd (znMul q.c z.s) (znMul q.l z.b),
   znAdd (znMul q.l z.s) (znMul q.q z.b), znMul q.q z.s⟩
private theorem zCubicLines_val (x y z : ZLine) :
    zCubicVal (zCubicLines x y z) = Cubic.lines (zLineVal x) (zLineVal y) (zLineVal z) := by
  simp only [zCubicVal, zCubicLines, Cubic.lines, zQuadOfLines, Quad.ofLines, zLineVal,
    znMul_val, znAdd_val]
private def zWindowCubic (L R xLine yLine : ZLine) (b d : ZN) : ZCubic :=
  let n := zLineSub R L
  let x := zLineShift xLine L b
  let y := zLineShift yLine L d
  let m := zLineAddC n (0, 1)
  let w := zLineAddC (zLineScale n (2, 0)) (0, 1)
  let f := zCubicLines n x y
  let g := zCubicLines n m (zLineShift (zLineScale x d) y b)
  let k := zCubicLines n m w
  let bd := znMul b d
  ⟨znAdd (znAdd (znScale 6 f.c0) (znScale 3 g.c0)) (znMul bd k.c0),
   znAdd (znAdd (znScale 6 f.c1) (znScale 3 g.c1)) (znMul bd k.c1),
   znAdd (znAdd (znScale 6 f.c2) (znScale 3 g.c2)) (znMul bd k.c2),
   znAdd (znAdd (znScale 6 f.c3) (znScale 3 g.c3)) (znMul bd k.c3)⟩
private theorem zWindowCubic_val (L R xLine yLine : ZLine) (b d : ZN) :
    zCubicVal (zWindowCubic L R xLine yLine b d) =
      windowCubic (zLineVal L) (zLineVal R) (zLineVal xLine) (zLineVal yLine) (znVal b) (znVal d) := by
  unfold zWindowCubic windowCubic
  have hsub : zLineVal (zLineSub R L) = (zLineVal R).sub (zLineVal L) := by
    simp [zLineVal, zLineSub, Line.sub, znSub_val]
  have hshx : zLineVal (zLineShift xLine L b) = (zLineVal xLine).shift (zLineVal L) (znVal b) := by
    simp [zLineVal, zLineShift, Line.shift, znAdd_val, znMul_val]
  have hshy : zLineVal (zLineShift yLine L d) = (zLineVal yLine).shift (zLineVal L) (znVal d) := by
    simp [zLineVal, zLineShift, Line.shift, znAdd_val, znMul_val]
  have hm : zLineVal (zLineAddC (zLineSub R L) (0, 1)) = ((zLineVal R).sub (zLineVal L)).addConst (-1) := by
    rw [← hsub]
    simp only [zLineVal, zLineAddC, Line.addConst, znAdd_val]
    congr 1
  have hw : zLineVal (zLineAddC (zLineScale (zLineSub R L) (2, 0)) (0, 1)) =
      (((zLineVal R).sub (zLineVal L)).scale 2).addConst (-1) := by
    rw [← hsub]
    simp only [zLineVal, zLineAddC, zLineScale, Line.addConst, Line.scale, znAdd_val, znMul_val]
    congr 1 <;> (simp only [znVal]; norm_num)
  have hxy : zLineVal (zLineShift (zLineScale (zLineShift xLine L b) d) (zLineShift yLine L d) b) =
      (((zLineVal xLine).shift (zLineVal L) (znVal b)).scale (znVal d)).shift
        ((zLineVal yLine).shift (zLineVal L) (znVal d)) (znVal b) := by
    rw [← hshx, ← hshy]; simp [zLineVal, zLineShift, zLineScale, Line.shift, Line.scale, znAdd_val, znMul_val]
  have hf := zCubicLines_val (zLineSub R L) (zLineShift xLine L b) (zLineShift yLine L d)
  have hg := zCubicLines_val (zLineSub R L) (zLineAddC (zLineSub R L) (0, 1))
    (zLineShift (zLineScale (zLineShift xLine L b) d) (zLineShift yLine L d) b)
  have hk := zCubicLines_val (zLineSub R L) (zLineAddC (zLineSub R L) (0, 1))
    (zLineAddC (zLineScale (zLineSub R L) (2, 0)) (0, 1))
  rw [hsub, hshx, hshy] at hf
  rw [hsub, hm, hxy] at hg
  rw [hsub, hm, hw] at hk
  dsimp only [zCubicVal] at hf hg hk ⊢
  have hf0 := congrArg Cubic.c0 hf; have hf1 := congrArg Cubic.c1 hf
  have hf2 := congrArg Cubic.c2 hf; have hf3 := congrArg Cubic.c3 hf
  have hg0 := congrArg Cubic.c0 hg; have hg1 := congrArg Cubic.c1 hg
  have hg2 := congrArg Cubic.c2 hg; have hg3 := congrArg Cubic.c3 hg
  have hk0 := congrArg Cubic.c0 hk; have hk1 := congrArg Cubic.c1 hk
  have hk2 := congrArg Cubic.c2 hk; have hk3 := congrArg Cubic.c3 hk
  dsimp only at hf0 hf1 hf2 hf3 hg0 hg1 hg2 hg3 hk0 hk1 hk2 hk3
  simp only [znAdd_val, znScale_val, znMul_val, Nat.cast_ofNat]
  rw [hf0, hf1, hf2, hf3, hg0, hg1, hg2, hg3, hk0, hk1, hk2, hk3]
private def zPrefixCubic (p : ZQuad) (q : ZCubic) (n : ℕ) : ZN :=
  cond (Nat.beq n 0) (0, 0)
    (let m := Nat.sub n 1
     let t := Nat.mul n m
     let u := Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
     let tt := Nat.mul t t
     let t0 := znScale (Nat.mul 60 n) (znMul p.c q.c0)
     let t1 := znScale (Nat.mul 30 t) (znAdd (znMul p.c q.c1) (znMul p.l q.c0))
     let t2 := znScale (Nat.mul 10 u) (znAdd (znAdd (znMul p.c q.c2) (znMul p.l q.c1)) (znMul p.q q.c0))
     let t3 := znScale (Nat.mul 15 tt) (znAdd (znMul p.c q.c3) (znAdd (znMul p.l q.c2) (znMul p.q q.c1)))
     let t4 := znMul (znScale (Nat.mul 2 u) (Nat.mul 3 t, 1)) (znAdd (znMul p.l q.c3) (znMul p.q q.c2))
     let t5 := znMul (znScale (Nat.mul 5 tt) (Nat.mul 2 t, 1)) (znMul p.q q.c3)
     znAdd (znAdd (znAdd (znAdd (znAdd t0 t1) t2) t3) t4) t5)
private theorem zPrefixCubic_val (p : ZQuad) (q : ZCubic) (n : ℕ) :
    znVal (zPrefixCubic p q n) = prefixCubic (zQuadVal p) (zCubicVal q) n := by
  cases n with
  | zero => simp [zPrefixCubic, prefixCubic, znVal]
  | succ k =>
    have hne : Nat.beq (k + 1) 0 = false := rfl
    unfold zPrefixCubic prefixCubic zQuadVal zCubicVal
    rw [hne]; simp only [Bool.cond_false, znAdd_val, znScale_val, znMul_val]
    have h1 : 1 ≤ k + 1 := by omega
    have h2 : 1 ≤ 2 * (k + 1) := by omega
    simp only [znVal, Nat.sub_eq, Nat.mul_eq]
    have h1' : k + 1 - 1 = k := by omega
    rw [h1']
    push_cast; rw [Nat.cast_sub h2]; push_cast; ring
private def zPrefixProduct (p q : ZQuad) (n : ℕ) : ZN :=
  cond (Nat.beq n 0) (0, 0)
    (let m := Nat.sub n 1
     let t := Nat.mul n m
     let u := Nat.mul t (Nat.sub (Nat.mul 2 n) 1)
     let tt := Nat.mul t t
     let t0 := znScale (Nat.mul 60 n) (znMul p.c q.c)
     let t1 := znScale (Nat.mul 30 t) (znAdd (znMul p.c q.l) (znMul p.l q.c))
     let t2 := znScale (Nat.mul 10 u) (znAdd (znAdd (znMul p.c q.q) (znMul p.l q.l)) (znMul p.q q.c))
     let t3 := znScale (Nat.mul 15 tt) (znAdd (znMul p.l q.q) (znMul p.q q.l))
     let t4 := znMul (znScale (Nat.mul 2 u) (Nat.mul 3 t, 1)) (znMul p.q q.q)
     znAdd (znAdd (znAdd (znAdd t0 t1) t2) t3) t4)
private theorem zPrefixProduct_val (p q : ZQuad) (n : ℕ) :
    znVal (zPrefixProduct p q n) = prefixProduct (zQuadVal p) (zQuadVal q) n := by
  cases n with
  | zero => simp [zPrefixProduct, prefixProduct, znVal]
  | succ k =>
    have hne : Nat.beq (k + 1) 0 = false := rfl
    unfold zPrefixProduct prefixProduct zQuadVal
    rw [hne]; simp only [Bool.cond_false, znAdd_val, znScale_val, znMul_val]
    have h1 : 1 ≤ k + 1 := by omega
    have h2 : 1 ≤ 2 * (k + 1) := by omega
    simp only [znVal, Nat.sub_eq, Nat.mul_eq]
    have h1' : k + 1 - 1 = k := by omega
    rw [h1']
    push_cast; rw [Nat.cast_sub h2]; push_cast; ring
private def zCubicInterval (p : ZQuad) (q : ZCubic) (l r : ℕ) : ZN :=
  cond (Nat.blt l r)
    (cond (Nat.beq l 0) (zPrefixCubic p q r) (znSub (zPrefixCubic p q r) (zPrefixCubic p q l)))
    (0, 0)
private theorem zCubicInterval_val (p : ZQuad) (q : ZCubic) (l r : ℕ) :
    znVal (zCubicInterval p q l r) = cubicInterval (zQuadVal p) (zCubicVal q) l r := by
  unfold zCubicInterval cubicInterval
  by_cases h : l < r
  · rw [Nat.blt_eq.mpr h, Bool.cond_true, ite_eq_left h]
    by_cases hl : l = 0
    · subst hl; simp [zPrefixCubic_val]
    · have hb : Nat.beq l 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using hl
      rw [hb, Bool.cond_false, ite_eq_right hl, znSub_val, zPrefixCubic_val, zPrefixCubic_val]
  · have hb : Nat.blt l r = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    rw [hb, Bool.cond_false, ite_eq_right h]; simp [znVal]
private def zIntervalProduct (p q : ZQuad) (l r : ℕ) : ZN :=
  cond (Nat.blt l r) (znSub (zPrefixProduct p q r) (zPrefixProduct p q l)) (0, 0)
private theorem zIntervalProduct_val (p q : ZQuad) (l r : ℕ) :
    znVal (zIntervalProduct p q l r) = intervalProduct (zQuadVal p) (zQuadVal q) l r := by
  unfold zIntervalProduct intervalProduct
  by_cases h : l < r
  · rw [Nat.blt_eq.mpr h, Bool.cond_true, ite_eq_left h, znSub_val, zPrefixProduct_val, zPrefixProduct_val]
  · have hb : Nat.blt l r = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using h
    rw [hb, Bool.cond_false, ite_eq_right h]; simp [znVal]
private def zSeedQuad (U0 U1 o0 o1 d : ℕ) : ZQuad :=
  let x : ZN := (Nat.add U0 1, Nat.mul d o0)
  let y : ZN := (Nat.add U1 1, Nat.mul d o1)
  zQuadOfLines (znScale 2 x) (0, Nat.mul 2 o0) y (0, o1)
private theorem zSeedQuad_val (s : Shape) (v : RectArgs) (d : ℕ) :
    zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d) = seedQuad s v d := by
  unfold zSeedQuad seedQuad
  rw [zQuadOfLines_val]
  congr 1 <;> (simp [znScale, znVal, Nat.add_eq, Nat.mul_eq]; try ring)
private def zCoreWindow (col off step cap : ℕ) (sd : ZQuad) (cl wl : ZLine) (ws : ZN) (x c : ℕ) : ZN :=
  let n := linEndN (Nat.add c off) (Nat.add step 1) col (mnN cap (Nat.sub x c))
  let b := linEndN (Nat.add x off) step (Nat.add col 1) n
  let L : ZLine := ⟨znNat c, (1, 0)⟩
  let fixed : ZLine := ⟨znNat x, (0, 0)⟩
  let falling : ZLine := ⟨(col, off), (0, step)⟩
  znAdd
    (zCubicInterval sd (zWindowCubic L fixed cl wl (0, 1) ws) 0 b)
    (zCubicInterval sd (zWindowCubic L falling cl wl (0, 1) ws) b n)
private theorem zCoreWindow_val (col off step cap : ℕ) (sd : ZQuad) (cl wl : ZLine) (ws : ZN) (x c : ℕ) :
    znVal (zCoreWindow col off step cap sd cl wl ws x c) =
      Core.window ⟨col, off, step, cap, zQuadVal sd, zLineVal cl, zLineVal wl, znVal ws⟩ x c := by
  unfold zCoreWindow Core.window Core.switchEnd Core.nonemptyEnd
  rw [znAdd_val, zCubicInterval_val, zCubicInterval_val, zWindowCubic_val, zWindowCubic_val]
  simp only [linEndN_eq, mnN_eq, Nat.add_eq, Nat.sub_eq]
  congr 2 <;> simp [zLineVal, znNat, znVal]
private def zGroupValue (m B J h E U0 U1 o0 o1 d l r k : ℕ) : ZN :=
  cond (Nat.blt l r)
    (let D := Nat.sub 131071 h
     let p := Nat.sub E 1
     let w := Nat.mul E d
     let oe := seedEndN U0 U1 o0 o1 0 (Nat.add (Nat.div B E) 1)
     let cap := seedEndN U0 U1 o0 o1 d oe
     let sd := zSeedQuad U0 U1 o0 o1 d
     let cl : ZLine := ⟨(k, w), (0, p)⟩
     let wl : ZLine := ⟨(Nat.mul 2 (Nat.mul m agreement), Nat.mul D (Nat.sub (Nat.add w k) 1)), (0, Nat.add 2 (Nat.mul D p))⟩
     let ws : ZN := (2, Nat.add (Nat.mul 4 h) D)
     let wr0 := zCoreWindow k w p cap sd cl wl ws r 0
     let wrJ := zCoreWindow k w p cap sd cl wl ws r (Nat.add J 1)
     let wl0 := zCoreWindow k w p cap sd cl wl ws l 0
     let wlJ := zCoreWindow k w p cap sd cl wl ws l (Nat.add J 1)
     let cpDiff := znSub (znSub wr0 wrJ) (znSub wl0 wlJ)
     let ce := linEndN (Nat.mul (Nat.mul 2 h) l) D (Nat.mul m agreement) (Nat.add B 1)
     let out :=
       cond (Nat.blt ce (Nat.add B 1))
         (let es := Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce)) 1) (Nat.mul m agreement)
          let oq : ZQuad := ⟨(Nat.mul 2 (Nat.add (Nat.mul m agreement) l),
              Nat.mul 2 (Nat.add (Nat.mul (Nat.mul 2 h) l) (Nat.mul D ce))), (0, 2), (0, 0)⟩
          let R := Nat.add (mnN l (Nat.sub oe 1)) 1
          let oEnd := mnN (Nat.sub (Nat.add l 1) es)
            (linEndN (Nat.add l w) p (Nat.add ce 1) (seedEndN U0 U1 o0 o1 d R))
          zIntervalProduct sd oq (Nat.sub l J) oEnd)
         (0, 0)
     znAdd cpDiff (znScale 6 out))
    (0, 0)
private theorem zGroupValue_val (s : Shape) (h E : ℕ) (v : RectArgs) (d l r k : ℕ) (hk : 1 ≤ E * d + k) :
    znVal (zGroupValue s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) d l r k) =
      groupValue s h E v d l r k := by
  unfold zGroupValue groupValue
  by_cases hlr : l < r
  · rw [Nat.blt_eq.mpr hlr, Bool.cond_true, ite_eq_left hlr]
    rw [znAdd_val, znSub_val, znSub_val, znSub_val, znScale_val,
      zCoreWindow_val, zCoreWindow_val, zCoreWindow_val, zCoreWindow_val]
    have hC : (⟨k, E * d, E - 1, seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d
        (seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) 0 (s.B / E + 1)),
        zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d),
        zLineVal ⟨(k, E * d), (0, E - 1)⟩,
        zLineVal ⟨(2 * (s.m * agreement), (131071 - h) * (E * d + k - 1)), (0, 2 + (131071 - h) * (E - 1))⟩,
        znVal (2, 4 * h + (131071 - h))⟩ : Core) = bankCore s h E v d k := by
      unfold bankCore orderEnd
      rw [seedEndN_eq s v 0, seedEndN_eq s v d, zSeedQuad_val s v d]
      congr 1
      · simp [zLineVal, znVal]
      · simp only [zLineVal, znVal]; congr 1
        · push_cast; rw [Nat.cast_sub hk]; push_cast; ring
        · push_cast; ring
      · simp [znVal]; ring
    have hCoreEq : ∀ x c,
        Core.window ⟨k, Nat.mul E d, Nat.sub E 1,
          seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) d
            (seedEndN (v.U 0) (v.U 1) (v.order 0) (v.order 1) 0 (Nat.add (Nat.div s.B E) 1)),
          zQuadVal (zSeedQuad (v.U 0) (v.U 1) (v.order 0) (v.order 1) d),
          zLineVal ⟨(k, Nat.mul E d), (0, Nat.sub E 1)⟩,
          zLineVal ⟨(Nat.mul 2 (Nat.mul s.m agreement),
            Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add (Nat.mul E d) k) 1)),
            (0, Nat.add 2 (Nat.mul (Nat.sub 131071 h) (Nat.sub E 1)))⟩,
          znVal (2, Nat.add (Nat.mul 4 h) (Nat.sub 131071 h))⟩ x c =
        Core.window (bankCore s h E v d k) x c := by
      intro x c
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
      rw [hC]
    rw [hCoreEq, hCoreEq, hCoreEq, hCoreEq]
    unfold corePrefix outerPart
    congr 1
    congr 1
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, linEndN_eq]
    have hce : linearEnd (2 * h * l) (131071 - h) (s.m * agreement) (s.B + 1) = colEnd s h l := rfl
    rw [hce]
    by_cases hlt : colEnd s h l < s.B + 1
    · rw [Nat.blt_eq.mpr hlt, Bool.cond_true, ite_eq_left hlt, zIntervalProduct_val, zSeedQuad_val s v d]
      simp only [mnN_eq, linEndN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
      rw [seedEndN_eq s v 0, seedEndN_eq s v d]
      congr 1
      · unfold zQuadVal outerQuad widthOrigin
        simp only [znVal, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        congr 1; ring
    · have hb : Nat.blt (colEnd s h l) (s.B + 1) = false := by
        simpa [Bool.eq_false_iff, Nat.blt_eq] using hlt
      rw [hb, Bool.cond_false, ite_eq_right hlt]; simp [znVal]
  · have hb : Nat.blt l r = false := by simpa [Bool.eq_false_iff, Nat.blt_eq] using hlr
    rw [hb, Bool.cond_false, ite_eq_right hlr]; simp [znVal]
private def zBoundary (m B h n i : ℕ) : ℕ :=
  cond (Nat.beq i 0) 0
    (linEndN (Nat.mul (Nat.sub 131071 h) (Nat.sub (Nat.add B 1) i)) (Nat.mul 2 h) (Nat.mul m agreement) n)
private theorem zBoundary_eq (s : Shape) (h n i : ℕ) :
    zBoundary s.m s.B h n i = boundary s h n i := by
  unfold zBoundary boundary
  by_cases hi : i = 0
  · subst hi; simp
  · have hb : Nat.beq i 0 = false := by simpa [Bool.eq_false_iff, Nat.beq_eq] using hi
    rw [hb, Bool.cond_false, ite_eq_right hi, linEndN_eq]; rfl
private def zRunValue (m B J h E U0 U1 o0 o1 n i : ℕ) : ZN :=
  let l := zBoundary m B h n i
  let r := zBoundary m B h n (Nat.add i 1)
  let k := Nat.sub (Nat.add B 1) i
  znSub (zGroupValue m B J h E U0 U1 o0 o1 0 l r k) (zGroupValue m B J h E U0 U1 o0 o1 1 l r k)
private theorem zRunValue_val (s : Shape) (h E : ℕ) (v : RectArgs) (n i : ℕ) (hi : i < s.B + 1) :
    znVal (zRunValue s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n i) =
      runValue s h E v n i := by
  unfold zRunValue runValue
  rw [znSub_val, zBoundary_eq, zBoundary_eq, Nat.add_eq, Nat.sub_eq, Nat.add_eq,
    zGroupValue_val s h E v 0 _ _ _ (by omega),
    zGroupValue_val s h E v 1 _ _ _ (by omega)]
private def zScanLoop (m B J h E U0 U1 o0 o1 n : ℕ) : ℕ → ZN × ZN
  | 0 => ((0, 0), (0, 0))
  | k + 1 =>
    let prev := zScanLoop m B J h E U0 U1 o0 o1 n k
    (znAdd prev.1 (zRunValue m B J h E U0 U1 o0 o1 n k),
     znAdd prev.2 (zRunValue m B J (Nat.add h 1) E U0 U1 o0 o1 n k))
private theorem zScanLoop_val (s : Shape) (h E : ℕ) (v : RectArgs) (n count : ℕ) (hc : count ≤ s.B + 1) :
    znVal (zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count).1 =
      (scan (runRow s h E v n) 0 count).base ∧
    znVal (zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count).2 =
      (scan (runRow s h E v n) 0 count).slope ∧
    (scan (runRow s h E v n) 0 count).ok = true := by
  induction count with
  | zero => simp [zScanLoop, scan, znVal]
  | succ k ih =>
    obtain ⟨hb, hs, hok⟩ := ih (by omega)
    unfold zScanLoop scan P0_10_5.Row.add
    simp only [Nat.zero_add, runRow, znAdd_val, hb, hs, hok, Bool.and_self]
    exact ⟨by rw [zRunValue_val s h E v n k (by omega)],
           by rw [Nat.add_eq, zRunValue_val s (h + 1) E v n k (by omega)], trivial⟩
def checkScanN (s : Shape) (h E : ℕ) (v : RectArgs) (n count left next : ℕ) : Bool :=
  let res := zScanLoop s.m s.B s.J h E (v.U 0) (v.U 1) (v.order 0) (v.order 1) n count
  znBeq res.1 left && znBeq res.2 next
theorem checks_of_runs_fast (s : Shape) (N P h E : ℕ) (v : RectArgs) (n count left next cost costNext : ℕ)
    (hn : s.J+orderEnd s E v = n) (hc : count ≤ s.B+1) (hJ : s.J < 2*h)
    (hb : boundary s h n count = n) (hbNext : boundary s (h+1) n count = n)
    (hs : checkScanN s h E v n count left next = true)
    (hl : 6*scaledDebit v N P h = (cost : ℤ)) (hr : 6*scaledDebit v N P (h+1) = (costNext : ℤ))
    (hp : cost < left) (hd : left+costNext ≤ next+cost) :
    BlockChecks s N P h E v := by
  unfold checkScanN at hs
  rw [Bool.and_eq_true] at hs
  have hval := zScanLoop_val s h E v n count hc
  have hscan : scan (runRow s h E v n) 0 count = ⟨true, (left : ℤ), (next : ℤ)⟩ := by
    cases hsc : scan (runRow s h E v n) 0 count with
    | mk ok base slope =>
      rw [hsc] at hval
      dsimp only at hval
      rw [hval.2.2, ← hval.1, ← hval.2.1, znBeq_eq hs.1, znBeq_eq hs.2]
  exact checks_of_runs s N P h E v n count (left : ℤ) (next : ℤ) (cost : ℤ) (costNext : ℤ)
    hn hc hJ hb hbNext hscan hl hr (by exact_mod_cast hp) (by exact_mod_cast hd)
end Lower6960.FarSummitTerminalArithmetic
end
namespace Lower6960.FarSummitTerminalArithmetic
open HighCore82258 (Bank)
open KoalaRect (rectGain rectDebit)
theorem strict_of_checks {lo h E : ℕ} {b : Bank} {v : RectArgs}
    (hl : lo ≤ h) (hh : h < 131071) (hf : lo+1 ≤ 131071)
    (hj : b.shape.J ≤ 131071 - (lo+1)) (he : 0 < E)
    (hc : BlockChecks b.shape b.nodeRows b.poleMoment lo E v) :
    rectDebit h b.nodeRows b.poleMoment v.U < rectGain agreement h b.shape E v.U v.order := by
  unfold BlockChecks at hc
  rw [blockSurplus_eq b lo E v (by omega) (by omega) he,
    blockSurplus_eq b (lo+1) E v hf hj he] at hc
  exact strict_of_first_difference hl hh (by omega) (by omega)
end Lower6960.FarSummitTerminalArithmetic
end Z7000FarTerm0
section Z7000FarTerm1
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 0
namespace Lower6960.FarSummitTerminal
open FarSummitTerminalArithmetic
open P1_7_1_3 (blockEstimate block_append momentEstimate)
def terminalBank : P1_7.Bank := ⟨⟨2407,3400,663,550000⟩,391075862675456,3380937551023⟩
private theorem momentBlock0 : blockEstimate 3400 663 663 63 = 146480880 := by decide +kernel
private theorem momentBlock1 : blockEstimate 3400 663 726 63 = 982193520 := by decide +kernel
private theorem momentBlock2 : blockEstimate 3400 663 663 126 = 1128674400 :=
  block_append momentBlock0 momentBlock1 rfl rfl rfl
private theorem momentBlock3 : blockEstimate 3400 663 789 63 = 2596802565 := by decide +kernel
private theorem momentBlock4 : blockEstimate 3400 663 852 64 = 5044197520 := by decide +kernel
private theorem momentBlock5 : blockEstimate 3400 663 789 127 = 7641000085 :=
  block_append momentBlock3 momentBlock4 rfl rfl rfl
private theorem momentBlock6 : blockEstimate 3400 663 663 253 = 8769674485 :=
  block_append momentBlock2 momentBlock5 rfl rfl rfl
private theorem momentBlock7 : blockEstimate 3400 663 916 63 = 8027041260 := by decide +kernel
private theorem momentBlock8 : blockEstimate 3400 663 979 64 = 11923208400 := by decide +kernel
private theorem momentBlock9 : blockEstimate 3400 663 916 127 = 19950249660 :=
  block_append momentBlock7 momentBlock8 rfl rfl rfl
private theorem momentBlock10 : blockEstimate 3400 663 1043 63 = 16043323170 := by decide +kernel
private theorem momentBlock11 : blockEstimate 3400 663 1106 64 = 21232666032 := by decide +kernel
private theorem momentBlock12 : blockEstimate 3400 663 1043 127 = 37275989202 :=
  block_append momentBlock10 momentBlock11 rfl rfl rfl
private theorem momentBlock13 : blockEstimate 3400 663 916 254 = 57226238862 :=
  block_append momentBlock9 momentBlock12 rfl rfl rfl
private theorem momentBlock14 : blockEstimate 3400 663 663 507 = 65995913347 :=
  block_append momentBlock6 momentBlock13 rfl rfl rfl
private theorem momentBlock15 : blockEstimate 3400 663 1170 63 = 26258503908 := by decide +kernel
private theorem momentBlock16 : blockEstimate 3400 663 1233 64 = 32579280880 := by decide +kernel
private theorem momentBlock17 : blockEstimate 3400 663 1170 127 = 58837784788 :=
  block_append momentBlock15 momentBlock16 rfl rfl rfl
private theorem momentBlock18 : blockEstimate 3400 663 1297 63 = 38267689047 := by decide +kernel
private theorem momentBlock19 : blockEstimate 3400 663 1360 64 = 45169667712 := by decide +kernel
private theorem momentBlock20 : blockEstimate 3400 663 1297 127 = 83437356759 :=
  block_append momentBlock18 momentBlock19 rfl rfl rfl
private theorem momentBlock21 : blockEstimate 3400 663 1170 254 = 142275141547 :=
  block_append momentBlock17 momentBlock20 rfl rfl rfl
private theorem momentBlock22 : blockEstimate 3400 663 1424 63 = 50334828096 := by decide +kernel
private theorem momentBlock23 : blockEstimate 3400 663 1487 64 = 56754311040 := by decide +kernel
private theorem momentBlock24 : blockEstimate 3400 663 1424 127 = 107089139136 :=
  block_append momentBlock22 momentBlock23 rfl rfl rfl
private theorem momentBlock25 : blockEstimate 3400 663 1551 63 = 61063753044 := by decide +kernel
private theorem momentBlock26 : blockEstimate 3400 663 1614 64 = 66968118400 := by decide +kernel
private theorem momentBlock27 : blockEstimate 3400 663 1551 127 = 128031871444 :=
  block_append momentBlock25 momentBlock26 rfl rfl rfl
private theorem momentBlock28 : blockEstimate 3400 663 1424 254 = 235121010580 :=
  block_append momentBlock24 momentBlock27 rfl rfl rfl
private theorem momentBlock29 : blockEstimate 3400 663 1170 508 = 377396152127 :=
  block_append momentBlock21 momentBlock28 rfl rfl rfl
private theorem momentBlock30 : blockEstimate 3400 663 663 1015 = 443392065474 :=
  block_append momentBlock14 momentBlock29 rfl rfl rfl
private theorem momentBlock31 : blockEstimate 3400 663 1678 63 = 70443261336 := by decide +kernel
private theorem momentBlock32 : blockEstimate 3400 663 1741 64 = 75811089792 := by decide +kernel
private theorem momentBlock33 : blockEstimate 3400 663 1678 127 = 146254351128 :=
  block_append momentBlock31 momentBlock32 rfl rfl rfl
private theorem momentBlock34 : blockEstimate 3400 663 1805 63 = 78473352972 := by decide +kernel
private theorem momentBlock35 : blockEstimate 3400 663 1868 64 = 83283225216 := by decide +kernel
private theorem momentBlock36 : blockEstimate 3400 663 1805 127 = 161756578188 :=
  block_append momentBlock34 momentBlock35 rfl rfl rfl
private theorem momentBlock37 : blockEstimate 3400 663 1678 254 = 308010929316 :=
  block_append momentBlock33 momentBlock36 rfl rfl rfl
private theorem momentBlock38 : blockEstimate 3400 663 1932 63 = 85154027952 := by decide +kernel
private theorem momentBlock39 : blockEstimate 3400 663 1995 64 = 89384524672 := by decide +kernel
private theorem momentBlock40 : blockEstimate 3400 663 1932 127 = 174538552624 :=
  block_append momentBlock38 momentBlock39 rfl rfl rfl
private theorem momentBlock41 : blockEstimate 3400 663 2059 63 = 90485286276 := by decide +kernel
private theorem momentBlock42 : blockEstimate 3400 663 2122 64 = 94114988160 := by decide +kernel
private theorem momentBlock43 : blockEstimate 3400 663 2059 127 = 184600274436 :=
  block_append momentBlock41 momentBlock42 rfl rfl rfl
private theorem momentBlock44 : blockEstimate 3400 663 1932 254 = 359138827060 :=
  block_append momentBlock40 momentBlock43 rfl rfl rfl
private theorem momentBlock45 : blockEstimate 3400 663 1678 508 = 667149756376 :=
  block_append momentBlock37 momentBlock44 rfl rfl rfl
private theorem momentBlock46 : blockEstimate 3400 663 2186 63 = 94467127944 := by decide +kernel
private theorem momentBlock47 : blockEstimate 3400 663 2249 64 = 97474615680 := by decide +kernel
private theorem momentBlock48 : blockEstimate 3400 663 2186 127 = 191941743624 :=
  block_append momentBlock46 momentBlock47 rfl rfl rfl
private theorem momentBlock49 : blockEstimate 3400 663 2313 63 = 97099552956 := by decide +kernel
private theorem momentBlock50 : blockEstimate 3400 663 2376 64 = 99463407232 := by decide +kernel
private theorem momentBlock51 : blockEstimate 3400 663 2313 127 = 196562960188 :=
  block_append momentBlock49 momentBlock50 rfl rfl rfl
private theorem momentBlock52 : blockEstimate 3400 663 2186 254 = 388504703812 :=
  block_append momentBlock48 momentBlock51 rfl rfl rfl
private theorem momentBlock53 : blockEstimate 3400 663 2440 63 = 98382561312 := by decide +kernel
private theorem momentBlock54 : blockEstimate 3400 663 2503 64 = 100081362816 := by decide +kernel
private theorem momentBlock55 : blockEstimate 3400 663 2440 127 = 198463924128 :=
  block_append momentBlock53 momentBlock54 rfl rfl rfl
private theorem momentBlock56 : blockEstimate 3400 663 2567 63 = 98316153012 := by decide +kernel
private theorem momentBlock57 : blockEstimate 3400 663 2630 64 = 99328482432 := by decide +kernel
private theorem momentBlock58 : blockEstimate 3400 663 2567 127 = 197644635444 :=
  block_append momentBlock56 momentBlock57 rfl rfl rfl
private theorem momentBlock59 : blockEstimate 3400 663 2440 254 = 396108559572 :=
  block_append momentBlock55 momentBlock58 rfl rfl rfl
private theorem momentBlock60 : blockEstimate 3400 663 2186 508 = 784613263384 :=
  block_append momentBlock52 momentBlock59 rfl rfl rfl
private theorem momentBlock61 : blockEstimate 3400 663 1678 1016 = 1451763019760 :=
  block_append momentBlock45 momentBlock60 rfl rfl rfl
private theorem momentBlock62 : blockEstimate 3400 663 663 2031 = 1895155085234 :=
  block_append momentBlock30 momentBlock61 rfl rfl rfl
private theorem momentBlock63 : blockEstimate 3400 663 2694 63 = 96900328056 := by decide +kernel
private theorem momentBlock64 : blockEstimate 3400 663 2757 64 = 97204766080 := by decide +kernel
private theorem momentBlock65 : blockEstimate 3400 663 2694 127 = 194105094136 :=
  block_append momentBlock63 momentBlock64 rfl rfl rfl
private theorem momentBlock66 : blockEstimate 3400 663 2821 63 = 94135086444 := by decide +kernel
private theorem momentBlock67 : blockEstimate 3400 663 2884 64 = 93710213760 := by decide +kernel
private theorem momentBlock68 : blockEstimate 3400 663 2821 127 = 187845300204 :=
  block_append momentBlock66 momentBlock67 rfl rfl rfl
private theorem momentBlock69 : blockEstimate 3400 663 2694 254 = 381950394340 :=
  block_append momentBlock65 momentBlock68 rfl rfl rfl
private theorem momentBlock70 : blockEstimate 3400 663 2948 63 = 90020428176 := by decide +kernel
private theorem momentBlock71 : blockEstimate 3400 663 3011 64 = 88844825472 := by decide +kernel
private theorem momentBlock72 : blockEstimate 3400 663 2948 127 = 178865253648 :=
  block_append momentBlock70 momentBlock71 rfl rfl rfl
private theorem momentBlock73 : blockEstimate 3400 663 3075 63 = 84556353252 := by decide +kernel
private theorem momentBlock74 : blockEstimate 3400 663 3138 64 = 82608601216 := by decide +kernel
private theorem momentBlock75 : blockEstimate 3400 663 3075 127 = 167164954468 :=
  block_append momentBlock73 momentBlock74 rfl rfl rfl
private theorem momentBlock76 : blockEstimate 3400 663 2948 254 = 346030208116 :=
  block_append momentBlock72 momentBlock75 rfl rfl rfl
private theorem momentBlock77 : blockEstimate 3400 663 2694 508 = 727980602456 :=
  block_append momentBlock69 momentBlock76 rfl rfl rfl
private theorem momentBlock78 : blockEstimate 3400 663 3202 63 = 77742861672 := by decide +kernel
private theorem momentBlock79 : blockEstimate 3400 663 3265 64 = 75001540992 := by decide +kernel
private theorem momentBlock80 : blockEstimate 3400 663 3202 127 = 152744402664 :=
  block_append momentBlock78 momentBlock79 rfl rfl rfl
private theorem momentBlock81 : blockEstimate 3400 663 3329 63 = 69579953436 := by decide +kernel
private theorem momentBlock82 : blockEstimate 3400 663 3392 64 = 66055739991 := by decide +kernel
private theorem momentBlock83 : blockEstimate 3400 663 3329 127 = 135635693427 :=
  block_append momentBlock81 momentBlock82 rfl rfl rfl
private theorem momentBlock84 : blockEstimate 3400 663 3202 254 = 288380096091 :=
  block_append momentBlock80 momentBlock83 rfl rfl rfl
private theorem momentBlock85 : blockEstimate 3400 663 3456 63 = 60349244989 := by decide +kernel
private theorem momentBlock86 : blockEstimate 3400 663 3519 64 = 56533123636 := by decide +kernel
private theorem momentBlock87 : blockEstimate 3400 663 3456 127 = 116882368625 :=
  block_append momentBlock85 momentBlock86 rfl rfl rfl
private theorem momentBlock88 : blockEstimate 3400 663 3583 63 = 50959487483 := by decide +kernel
private theorem momentBlock89 : blockEstimate 3400 663 3646 64 = 47046517501 := by decide +kernel
private theorem momentBlock90 : blockEstimate 3400 663 3583 127 = 98006004984 :=
  block_append momentBlock88 momentBlock89 rfl rfl rfl
private theorem momentBlock91 : blockEstimate 3400 663 3456 254 = 214888373609 :=
  block_append momentBlock87 momentBlock90 rfl rfl rfl
private theorem momentBlock92 : blockEstimate 3400 663 3202 508 = 503268469700 :=
  block_append momentBlock84 momentBlock91 rfl rfl rfl
private theorem momentBlock93 : blockEstimate 3400 663 2694 1016 = 1231249072156 :=
  block_append momentBlock77 momentBlock92 rfl rfl rfl
private theorem momentBlock94 : blockEstimate 3400 663 3710 63 = 41737073874 := by decide +kernel
private theorem momentBlock95 : blockEstimate 3400 663 3773 64 = 37859121173 := by decide +kernel
private theorem momentBlock96 : blockEstimate 3400 663 3710 127 = 79596195047 :=
  block_append momentBlock94 momentBlock95 rfl rfl rfl
private theorem momentBlock97 : blockEstimate 3400 663 3837 63 = 32931770162 := by decide +kernel
private theorem momentBlock98 : blockEstimate 3400 663 3900 64 = 29215260012 := by decide +kernel
private theorem momentBlock99 : blockEstimate 3400 663 3837 127 = 62147030174 :=
  block_append momentBlock97 momentBlock98 rfl rfl rfl
private theorem momentBlock100 : blockEstimate 3400 663 3710 254 = 141743225221 :=
  block_append momentBlock96 momentBlock99 rfl rfl rfl
private theorem momentBlock101 : blockEstimate 3400 663 3964 63 = 24774825508 := by decide +kernel
private theorem momentBlock102 : blockEstimate 3400 663 4027 64 = 21335292954 := by decide +kernel
private theorem momentBlock103 : blockEstimate 3400 663 3964 127 = 46110118462 :=
  block_append momentBlock101 momentBlock102 rfl rfl rfl
private theorem momentBlock104 : blockEstimate 3400 663 4091 63 = 17440494585 := by decide +kernel
private theorem momentBlock105 : blockEstimate 3400 663 4154 64 = 14382942960 := by decide +kernel
private theorem momentBlock106 : blockEstimate 3400 663 4091 127 = 31823437545 :=
  block_append momentBlock104 momentBlock105 rfl rfl rfl
private theorem momentBlock107 : blockEstimate 3400 663 3964 254 = 77933556007 :=
  block_append momentBlock103 momentBlock106 rfl rfl rfl
private theorem momentBlock108 : blockEstimate 3400 663 3710 508 = 219676781228 :=
  block_append momentBlock100 momentBlock107 rfl rfl rfl
private theorem momentBlock109 : blockEstimate 3400 663 4218 63 = 11178196749 := by decide +kernel
private theorem momentBlock110 : blockEstimate 3400 663 4281 64 = 8652404376 := by decide +kernel
private theorem momentBlock111 : blockEstimate 3400 663 4218 127 = 19830601125 :=
  block_append momentBlock109 momentBlock110 rfl rfl rfl
private theorem momentBlock112 : blockEstimate 3400 663 4345 63 = 6188663000 := by decide +kernel
private theorem momentBlock113 : blockEstimate 3400 663 4408 64 = 4276282456 := by decide +kernel
private theorem momentBlock114 : blockEstimate 3400 663 4345 127 = 10464945456 :=
  block_append momentBlock112 momentBlock113 rfl rfl rfl
private theorem momentBlock115 : blockEstimate 3400 663 4218 254 = 30295546581 :=
  block_append momentBlock111 momentBlock114 rfl rfl rfl
private theorem momentBlock116 : blockEstimate 3400 663 4472 63 = 2592872944 := by decide +kernel
private theorem momentBlock117 : blockEstimate 3400 663 4535 64 = 1377480144 := by decide +kernel
private theorem momentBlock118 : blockEstimate 3400 663 4472 127 = 3970353088 :=
  block_append momentBlock116 momentBlock117 rfl rfl rfl
private theorem momentBlock119 : blockEstimate 3400 663 4599 63 = 511812288 := by decide +kernel
private theorem momentBlock120 : blockEstimate 3400 663 4662 64 = 78900448 := by decide +kernel
private theorem momentBlock121 : blockEstimate 3400 663 4599 127 = 590712736 :=
  block_append momentBlock119 momentBlock120 rfl rfl rfl
private theorem momentBlock122 : blockEstimate 3400 663 4472 254 = 4561065824 :=
  block_append momentBlock118 momentBlock121 rfl rfl rfl
private theorem momentBlock123 : blockEstimate 3400 663 4218 508 = 34856612405 :=
  block_append momentBlock115 momentBlock122 rfl rfl rfl
private theorem momentBlock124 : blockEstimate 3400 663 3710 1016 = 254533393633 :=
  block_append momentBlock108 momentBlock123 rfl rfl rfl
private theorem momentBlock125 : blockEstimate 3400 663 2694 2032 = 1485782465789 :=
  block_append momentBlock93 momentBlock124 rfl rfl rfl
private theorem momentBlock126 : blockEstimate 3400 663 663 4063 = 3380937551023 :=
  block_append momentBlock62 momentBlock125 rfl rfl rfl
private theorem momentChecked : momentEstimate 3400 663 = 3380937551023 := momentBlock126
theorem bank_checked : P3_7_1.BankOK terminalBank :=
  P3_7_1.checked terminalBank rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) momentChecked
def witness : ℕ → RectArgs
  | 1 => ⟨![327381,222619],![0,1129321]⟩
  | 2 => ⟨![327381,222619],![0,1095099]⟩
  | 3 => ⟨![327381,222619],![0,1062890]⟩
  | 4 => ⟨![329406,220594],![0,564661]⟩
  | 5 => ⟨![331252,218748],![0,350857]⟩
  | 6 => ⟨![336654,213346],![0,239327]⟩
  | 7 => ⟨![337745,212255],![0,173742]⟩
  | 8 => ⟨![342893,207107],![0,131892]⟩
  | 9 => ⟨![348098,201902],![0,103548]⟩
  | 10 => ⟨![352330,197670],![0,83461]⟩
  | 11 => ⟨![358759,191241],![0,68704]⟩
  | 12 => ⟨![364357,185643],![0,57545]⟩
  | 13 => ⟨![370263,179737],![0,48902]⟩
  | 14 => ⟨![376597,173403],![0,42071]⟩
  | 15 => ⟨![383485,166515],![0,36578]⟩
  | 16 => ⟨![392566,157434],![0,32095]⟩
  | 17 => ⟨![401332,148668],![0,28389]⟩
  | 18 => ⟨![409516,140484],![0,25290]⟩
  | 19 => ⟨![420634,129366],![0,22672]⟩
  | 20 => ⟨![429772,120228],![0,20441]⟩
  | 21 => ⟨![435878,114122],![0,18523]⟩
  | 22 => ⟨![446193,103807],![0,16864]⟩
  | 23 => ⟨![452580,97420],![0,15418]⟩
  | 24 => ⟨![459787,90213],![0,14150]⟩
  | 25 => ⟨![467478,82522],![0,13033]⟩
  | 26 => ⟨![474449,75551],![0,12043]⟩
  | 27 => ⟨![480689,69311],![0,11161]⟩
  | 28 => ⟨![457502,92498],![0,10373]⟩
  | 29 => ⟨![462954,87046],![0,9666]⟩
  | 30 => ⟨![467984,82016],![0,9028]⟩
  | 31 => ⟨![472596,77404],![0,8452]⟩
  | 32 => ⟨![463704,86296],![0,7929]⟩
  | 33 => ⟨![467637,82363],![0,7453]⟩
  | 34 => ⟨![469414,80586],![0,7019]⟩
  | 35 => ⟨![472871,77129],![0,6622]⟩
  | 36 => ⟨![462922,87078],![0,6257]⟩
  | 37 => ⟨![464495,85505],![0,5922]⟩
  | 38 => ⟨![465878,84122],![0,5613]⟩
  | 39 => ⟨![467298,82702],![0,5327]⟩
  | 40 => ⟨![467266,82734],![0,5063]⟩
  | 41 => ⟨![465941,84059],![0,4818]⟩
  | 42 => ⟨![471804,78196],![0,4591]⟩
  | 43 => ⟨![461037,88963],![0,4379]⟩
  | 44 => ⟨![427874,122126],![0,4181]⟩
  | 45 => ⟨![406056,143944],![0,3997]⟩
  | 46 => ⟨![390710,159290],![0,3824]⟩
  | 47 => ⟨![379431,170569],![0,3663]⟩
  | 48 => ⟨![370927,179073],![0,3511]⟩
  | 49 => ⟨![364256,185744],![0,3369]⟩
  | 50 => ⟨![358962,191038],![0,3235]⟩
  | 51 => ⟨![400859,149141],![0,3109]⟩
  | 52 => ⟨![398171,151829],![0,2990]⟩
  | 53 => ⟨![395955,154045],![0,2878]⟩
  | 54 => ⟨![394089,155911],![0,2772]⟩
  | 55 => ⟨![392504,157496],![0,2672]⟩
  | 56 => ⟨![391148,158852],![0,2577]⟩
  | 57 => ⟨![390002,159998],![0,2487]⟩
  | 58 => ⟨![388992,161008],![0,2402]⟩
  | 59 => ⟨![380000,170000],![0,2321]⟩
  | 60 => ⟨![367351,182649],![0,2244]⟩
  | 61 => ⟨![356682,193318],![0,2171]⟩
  | 62 => ⟨![356082,193918],![0,2101]⟩
  | 63 => ⟨![345567,204433],![0,2035]⟩
  | 64 => ⟨![345088,204912],![0,1972]⟩
  | 65 => ⟨![281125,268875],![0,1911]⟩
  | 66 => ⟨![280635,269365],![0,1854]⟩
  | 67 => ⟨![280188,269812],![0,1799]⟩
  | 68 => ⟨![279804,270196],![0,1746]⟩
  | 69 => ⟨![279438,270562],![0,1696]⟩
  | 70 => ⟨![279115,270885],![0,1647]⟩
  | 71 => ⟨![278816,271184],![0,1601]⟩
  | 72 => ⟨![278551,271449],![0,1557]⟩
  | 73 => ⟨![278306,271694],![0,1515]⟩
  | 74 => ⟨![275000,275000],![0,0]⟩
  | _ => ⟨![0,0],![0,0]⟩
private theorem receipt1 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 1 (witness 1) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41106245614867723786299302400 41106504404903626263185740800 41058063137870161202632775040 41058065815582438712995721280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt2 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 2 (witness 2) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41106245614867723786299302400 41106504404903626263185740800 41058063137870161202632775040 41058065815582438712995721280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt3 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 3 (witness 3) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 664 41 41106245614867723786299302400 41106504404903626263185740800 41058063137870161202632775040 41058065815582438712995721280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt4 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 4 (witness 4) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40984281448861326415309454400 40984539471055008628831324800 40936285676151981452286023040 40936288353864258962648969280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt5 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 5 (witness 5) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40869067954090421745681433920 40869325250941665061595456640 40821248551656368445032027520 40821251229368645955394973760
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt6 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 6 (witness 6) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 664 41 40509832391790040668334017600 40510087427024279692885699200 40462562911699228999066899840 40462565589411506509429846080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt7 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 7 (witness 7) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 665 42 40432867467619789208932335360 40433121943182385767445248000 40386132685676824836471838080 40386135363389102346834784320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt8 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 8 (witness 8) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 665 42 40053145159891589427939110400 40053397171077565422450785280 40007401065904820467186062720 40007403743617097977549008960
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt9 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 9 (witness 9) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 665 42 39638969236045954414192734720 39639218591027681760981824640 39594129401995637821507163520 39594132079707915331870109760
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt10 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 10 (witness 10) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 666 42 39279374061696594060769306080 39279621055915896819860098080 39235622233043756118473758080 39235624910756033628836704320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt11 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 11 (witness 11) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 666 42 38694869859451949038398758400 38695113103750386696652377600 38652401686717959695436666240 38652404364430237205799612480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt12 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 12 (witness 12) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 667 42 38147842522733246744073914880 38148082243813548435236739840 38106651859364262238665102720 38106654537076539749028048960
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt13 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 13 (witness 13) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 667 42 37532421373489215262692272640 37532657140707064770460546560 37492613230367989859478721920 37492615908080267369841668160
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt14 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 14 (witness 14) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 668 42 36828775460150266660241264640 36829006730467306598163720960 36790416110405669375202088320 36790418788117946885565034560
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt15 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 15 (witness 15) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 668 42 36012233866316331541125150720 36012459925767960353232506880 35975513918769634422062110080 35975516596481911932425056320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt16 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 16 (witness 16) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 668 42 34854257040042145987539014400 34854475775240313778804545600 34819498538127339968727930240 34819501215839617479090876480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt17 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 17 (witness 17) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 669 42 33648200388606662715284997120 33648411496316323967528351040 33615479901034437523192206720 33615482578746715033555152960
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt18 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 18 (witness 18) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 669 42 32444008131499896919632811200 32444211631146412833267278400 32413280143637535429167994240 32413282821349812939530940480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt19 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 19 (witness 19) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 669 42 30687381674450654108327323200 30687574134442794086328494400 30659234862544020447103866240 30659237540256297957466812480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt20 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 20 (witness 20) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 669 42 29139186874471467485106827520 29139369602321430846570680640 29113328230375651394999080320 29113330908087928905362026560
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt21 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 21 (witness 21) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 670 42 28052064125762097735247324320 28052239997219038129722630240 28027937526291737571250984320 28027940204004015081613930560
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt22 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 22 (witness 22) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 670 42 26120432982832993227371397120 26120596745326738801317212160 26098975463463332328159630720 26098978141175609838522576960
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt23 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 23 (witness 23) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 670 42 24864095390231538142908873120 24864251254845619209597482400 24844496805445629532208158080 24844499483157907042571104320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt24 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 24 (witness 24) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 670 42 23391317188170268081471238400 23391463814055267691120899840 23373788087970305266805953920 23373790765682582777168900160
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt25 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 25 (witness 25) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 670 42 21755086677823599594111330720 21755223052558884796318518240 21739785155096157797241640320 21739787832808435307604586560
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt26 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 26 (witness 26) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 670 42 20214402540534508928961888000 20214529263888309721145232000 20201192092016641436434093440 20201194769728918946797039680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt27 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 27 (witness 27) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 670 42 18788792808895478672010220800 18788910601890913398078998400 18777516387920238968140256640 18777519065632516478503202880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt28 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 28 (witness 28) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 672 42 23862977172789709630657798080 23863126463447271790055523840 23846414110826532037428827520 23846416788538809547791773760
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt29 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 29 (witness 29) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 673 42 22724032133441591116897363200 22724174290779588878785612800 22709006881295827720250643840 22709009559008105230613590080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt30 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 30 (witness 30) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 673 42 21643511140683548061514934400 21643646530329187464110169600 21629946402688257869155194240 21629949080400535379518140480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt31 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 31 (witness 31) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 673 42 20627712421037446073191862400 20627841449451125982087936000 20615514721936193257514259840 20615517399648470767877206080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt32 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 32 (witness 32) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 674 42 22563624385350377425262469600 22563765338420724923621239200 22549920880829526861718803840 22549923558541804372081750080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt33 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 33 (witness 33) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 675 42 21717854226929774581147745280 21717989881216889417606373120 21705301677047766831197377920 21705304354760044341560324160
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt34 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 34 (witness 34) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 675 42 21329797613179563662441493600 21329930800067596667193117600 21317973469773479481012704640 21317976147485756991375650880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt35 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 35 (witness 35) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 675 42 20565062631277203289470082560 20565191028661922773442327040 20554270313055062132565267840 20554272990767339642928214080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt36 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 36 (witness 36) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 677 43 22727954037057812263409775840 22728095702593599911015033280 22715780458402418426401576320 22715783136114695936764522560
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt37 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 37 (witness 37) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 678 43 22392941211972545304275850240 22393080737306566173339217920 22381451738935393283243038080 22381454416647670793605984320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt38 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 38 (witness 38) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 678 43 22096064976058170258262731360 22096202600815928602697036160 22085203780556972899455784320 22085206458269250409818730560
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt39 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 39 (witness 39) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 679 43 21789010984595172602466883680 21789146645569360584041639040 21778788691406819275277915520 21778791369119096785640861760
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt40 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 40 (witness 40) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 680 43 21795529969320308771076505440 21795665595024177431980499520 21785718833013144096017274240 21785721510725421606380220480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt41 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 41 (witness 41) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 681 43 22081218008807116919487121920 22081355308486567686614791680 22071657452483729871801210240 22071660130196007382164156480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt42 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 42 (witness 42) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 681 43 20799804874455681882838293600 20799934248302713674141076800 20791422722362595898336531840 20791425400074873408699478080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt43 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 43 (witness 43) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 684 43 23121948001672914669508216320 23122091498667556831814073600 23112751519708931334466753920 23112754197421208844829700160
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt44 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 44 (witness 44) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 693 44 29452259742532164179128620000 29452441499115510705739560000 29442157891538002802261677440 29442160569250280312624623680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt45 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 45 (witness 45) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 700 45 32939538291573258186173463840 32939740792174850359339880160 32930746223787323380193351040 32930748901499600890556297280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt46 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 46 (witness 46) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 705 45 35070332372482642964637157440 35070547365719491559148904320 35063319778219256204262430080 35063322455931533714625376320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt47 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 47 (witness 47) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 710 45 36466884409129471518931365120 36467107483185793293872866560 36461602643162928185333831040 36461605320875205695696777280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt48 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 48 (witness 48) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 715 46 37424868571622837051586915840 37425097121210293573514511360 37421121343960136338605659520 37421124021672413848968605760
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt49 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 49 (witness 49) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 719 46 38119269423158954038693522080 38119501905080330668674271680 38116811022700516088469575040 38116813700412793598832521280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt50 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 50 (witness 50) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 723 47 38634656684436984601781952480 38634892067274507549001448640 38633227940043808557100225920 38633230617756086067463172160
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt51 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 51 (witness 51) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 711 46 33686681932406104319518300800 33686888040611948798245670400 33682655914705978015812474240 33682658592418255526175420480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt52 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 52 (witness 52) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 714 46 34062904579432431202288070400 34063112808670850083166054400 34059623872691483391075603840 34059626550403760901438550080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt53 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 53 (witness 53) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 717 46 34366928613755344036711776000 34367138549628397487995299840 34364278160853288664726558080 34364280838565566175089504320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt54 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 54 (witness 54) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 720 46 34618661552056297114525363200 34618872900608393218272633600 34616525154309104326504928640 34616527832021381836867874880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt55 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 55 (witness 55) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 722 47 34829446306779268207024017600 34829658843339223078397654400 34827706066654672552502547840 34827708744366950062865494080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt56 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 56 (witness 56) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 724 47 35007579624666537122115515040 35007793172936313381211966560 35006129830448781393364571520 35006132508161058903727517760
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt57 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 57 (witness 57) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 723 47 35156561087848396079995133760 35156775490652846516640281280 35155306882108101406721627520 35155309559820378917084573760
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt58 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 58 (witness 58) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 722 47 35286693505482531784369420800 35286908664968047629535767840 35285554257664310309887989120 35285556935376587820250935360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt59 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 59 (witness 59) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 721 46 36395386914407990589170403840 36395608689009717353965224000 36394494265967979205786654080 36394496943680256716149600320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt60 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 60 (witness 60) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 720 46 37800980411722947483087375360 37801210596503158024666698240 37800279664165592514838189440 37800282341877870025201135680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt61 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 61 (witness 61) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 719 46 38846590431230426576436885600 38846826894253885444280748960 38845911568274642405865870720 38845914245986919916228816960
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt62 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 62 (witness 62) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 718 46 38901810877107111472597138080 38902047710693060166381108000 38900907822234249249077646720 38900910499946526759440592960
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt63 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 63 (witness 63) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 717 46 39799944733829584240660838400 39800186990090751582669312000 39798899541628742677372917120 39798902219341020187735863360
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt64 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 64 (witness 64) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 717 46 39838198124074766151851307360 39838440666031000168254665760 39836841015073216391408833920 39836843692785493901771780160
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt65 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 65 (witness 65) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 716 46 42582896539587149284468275840 42583155474210769483036764480 42582087766012133840026654080 42582090443724411350389600320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt66 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 66 (witness 66) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 715 46 42586620315682143152427575040 42586879359563412331273850880 42585332857205690548648990080 42585335534917968059011936320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt67 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 67 (witness 67) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 714 46 42589825532687009600367533280 42590084683565238541219985760 42588057306224949073407169920 42588059983937226583770116160
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt68 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 68 (witness 68) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 714 46 42592468814849983880774800800 42592728069568821947839452000 42590218069320727074743571840 42590220747033004585106518080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt69 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 69 (witness 69) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 713 46 42594859059469110861082596000 42595118416973352823957170720 42592122962179392128019649920 42592125639891669638382596160
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt70 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 70 (witness 70) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 712 46 42596896789189326013260842880 42597156247056876609982851840 42593678728975874920053790080 42593681406688152430416736320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt71 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 71 (witness 71) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 711 46 42598715822306032563978471360 42598975379518221437558030400 42595014163631326360177530240 42595016841343603870540476480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt72 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 72 (witness 72) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 711 46 42600297087805257355925214720 42600556743149909011783576320 42596113574555260320366253440 42596116252267537830729199680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt73 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 73 (witness 73) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 710 45 42601722582942881289203414400 42601982334532729890892992000 42597059645572021304678471040 42597062323284298815041417280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt74 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5506 74 (witness 74) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 709 45 42604563203906090800008494880 42604822342907157200646993120 42603214661803518661786654080 42603217339515796172149600320
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
theorem checked (i : Fin 75) (pos : 0 < i.val) :
    BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment 5506 i.val (witness i.val) := by
  fin_cases i
  · change 0 < 0 at pos; omega
  · exact receipt1
  · exact receipt2
  · exact receipt3
  · exact receipt4
  · exact receipt5
  · exact receipt6
  · exact receipt7
  · exact receipt8
  · exact receipt9
  · exact receipt10
  · exact receipt11
  · exact receipt12
  · exact receipt13
  · exact receipt14
  · exact receipt15
  · exact receipt16
  · exact receipt17
  · exact receipt18
  · exact receipt19
  · exact receipt20
  · exact receipt21
  · exact receipt22
  · exact receipt23
  · exact receipt24
  · exact receipt25
  · exact receipt26
  · exact receipt27
  · exact receipt28
  · exact receipt29
  · exact receipt30
  · exact receipt31
  · exact receipt32
  · exact receipt33
  · exact receipt34
  · exact receipt35
  · exact receipt36
  · exact receipt37
  · exact receipt38
  · exact receipt39
  · exact receipt40
  · exact receipt41
  · exact receipt42
  · exact receipt43
  · exact receipt44
  · exact receipt45
  · exact receipt46
  · exact receipt47
  · exact receipt48
  · exact receipt49
  · exact receipt50
  · exact receipt51
  · exact receipt52
  · exact receipt53
  · exact receipt54
  · exact receipt55
  · exact receipt56
  · exact receipt57
  · exact receipt58
  · exact receipt59
  · exact receipt60
  · exact receipt61
  · exact receipt62
  · exact receipt63
  · exact receipt64
  · exact receipt65
  · exact receipt66
  · exact receipt67
  · exact receipt68
  · exact receipt69
  · exact receipt70
  · exact receipt71
  · exact receipt72
  · exact receipt73
  · exact receipt74
theorem positive {h : ℕ} (lo : 5506 ≤ h) (hi : h ≤ 11304) (i : Fin 75) (pos : 0 < i.val) :
    KoalaRect.rectDebit h terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
      KoalaRect.rectGain 178315 h terminalBank.shape i.val (witness i.val).U (witness i.val).order :=
  strict_of_checks lo (by omega) (by decide) (by decide) pos (checked i pos)
end Lower6960.FarSummitTerminal
end Z7000FarTerm1
end
end UnitSummitRect7101
