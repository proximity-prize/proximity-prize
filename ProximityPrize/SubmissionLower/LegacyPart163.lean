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
/- Adapted from eylonyogev’s 71.00 proof for the 178344 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeTerminal71 -/
section
section Z7000FarTerm0
set_option autoImplicit true
set_option autoImplicit true
set_option maxRecDepth 18000
section
namespace Lower6960.FarSummitTerminalArithmetic
abbrev agreement : ℕ := 178344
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
def terminalBank : P1_7.Bank := ⟨⟨2407,3400,663,420000⟩,391075862675456,3380937551023⟩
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
  | 1 => ⟨![250000,170000],![0,3906]⟩
  | 2 => ⟨![250000,170000],![0,3887]⟩
  | 3 => ⟨![250000,170000],![0,3868]⟩
  | 4 => ⟨![251546,168454],![0,3818]⟩
  | 5 => ⟨![252956,167044],![0,3771]⟩
  | 6 => ⟨![257081,162919],![0,3672]⟩
  | 7 => ⟨![257914,162086],![0,3638]⟩
  | 8 => ⟨![261845,158155],![0,3544]⟩
  | 9 => ⟨![265820,154180],![0,3452]⟩
  | 10 => ⟨![269052,150948],![0,3374]⟩
  | 11 => ⟨![273961,146039],![0,3268]⟩
  | 12 => ⟨![278236,141764],![0,3175]⟩
  | 13 => ⟨![282746,137254],![0,3080]⟩
  | 14 => ⟨![287583,132417],![0,2981]⟩
  | 15 => ⟨![292843,127157],![0,2878]⟩
  | 16 => ⟨![299777,120223],![0,2751]⟩
  | 17 => ⟨![306471,113529],![0,2633]⟩
  | 18 => ⟨![312721,107279],![0,2527]⟩
  | 19 => ⟨![321211,98789],![0,2395]⟩
  | 20 => ⟨![328189,91811],![0,2292]⟩
  | 21 => ⟨![332852,87148],![0,2225]⟩
  | 22 => ⟨![340729,79271],![0,2132]⟩
  | 23 => ⟨![345606,74394],![0,2080]⟩
  | 24 => ⟨![351110,68890],![0,2036]⟩
  | 25 => ⟨![356983,63017],![0,2011]⟩
  | 26 => ⟨![362306,57694],![0,2017]⟩
  | 27 => ⟨![367071,52929],![0,2061]⟩
  | 28 => ⟨![349365,70635],![0,2007]⟩
  | 29 => ⟨![353528,66472],![0,1981]⟩
  | 30 => ⟨![357369,62631],![0,1969]⟩
  | 31 => ⟨![360891,59109],![0,1970]⟩
  | 32 => ⟨![354101,65899],![0,1952]⟩
  | 33 => ⟨![357104,62896],![0,1942]⟩
  | 34 => ⟨![358461,61539],![0,1936]⟩
  | 35 => ⟨![361101,58899],![0,1938]⟩
  | 36 => ⟨![353504,66496],![0,1914]⟩
  | 37 => ⟨![354705,65295],![0,1903]⟩
  | 38 => ⟨![355761,64239],![0,1894]⟩
  | 39 => ⟨![356845,63155],![0,1886]⟩
  | 40 => ⟨![356821,63179],![0,1876]⟩
  | 41 => ⟨![355809,64191],![0,1864]⟩
  | 42 => ⟨![360286,59714],![0,1872]⟩
  | 43 => ⟨![352064,67936],![0,1841]⟩
  | 44 => ⟨![326740,93260],![0,1952]⟩
  | 45 => ⟨![310079,109921],![0,2070]⟩
  | 46 => ⟨![298360,121640],![0,2150]⟩
  | 47 => ⟨![289747,130253],![0,2198]⟩
  | 48 => ⟨![283253,136747],![0,2220]⟩
  | 49 => ⟨![278159,141841],![0,2221]⟩
  | 50 => ⟨![274116,145884],![0,2206]⟩
  | 51 => ⟨![270859,149141],![0,2176]⟩
  | 52 => ⟨![268171,151829],![0,2135]⟩
  | 53 => ⟨![265955,154045],![0,2082]⟩
  | 54 => ⟨![264089,155911],![0,2021]⟩
  | 55 => ⟨![262504,157496],![0,1951]⟩
  | 56 => ⟨![261148,158852],![0,1873]⟩
  | 57 => ⟨![260002,159998],![0,1789]⟩
  | 58 => ⟨![258992,161008],![0,1697]⟩
  | 59 => ⟨![238115,181885],![0,1678]⟩
  | 60 => ⟨![237351,182649],![0,1558]⟩
  | 61 => ⟨![226682,193318],![0,1474]⟩
  | 62 => ⟨![226082,193918],![0,1334]⟩
  | 63 => ⟨![215567,204433],![0,1228]⟩
  | 64 => ⟨![215088,204912],![0,1067]⟩
  | 65 => ⟨![214677,205323],![0,900]⟩
  | 66 => ⟨![214303,205697],![0,725]⟩
  | 67 => ⟨![213961,206039],![0,545]⟩
  | 68 => ⟨![213668,206332],![0,358]⟩
  | 69 => ⟨![213389,206611],![0,165]⟩
  | 70 => ⟨![213142,206858],![0,1]⟩
  | 71 => ⟨![212914,207086],![0,1]⟩
  | 72 => ⟨![212711,207289],![0,1]⟩
  | 73 => ⟨![212524,207476],![0,1]⟩
  | 74 => ⟨![210000,210000],![0,0]⟩
  | _ => ⟨![0,0],![0,0]⟩
private theorem receipt1 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 1 (witness 1) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 707 50 23945855837247869945852460960 23946001352825648877728256960 23945272558386609343154774400 23945274603187377302012120640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt2 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 2 (witness 2) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 707 50 23945855370269698723199191200 23946000885070784279113910400 23945272558386609343154774400 23945274603187377302012120640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt3 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 3 (witness 3) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 707 50 23945857631514345868808004000 23946003146037134617699947840 23945272558386609343154774400 23945274603187377302012120640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt4 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 4 (witness 4) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 23874857162823638940831187200 23875002250761106697980360320 23874276268090504819241804160 23874278312891272778099150400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt5 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 5 (witness 5) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 23807754951565760222403542400 23807899636245591244110930240 23807178263541448891377279360 23807180308342216850234625600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt6 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 6 (witness 6) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 23598594713775132764391168000 23598738144478193218842055680 23598023156702051302057599360 23598025201502819260914945600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt7 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 7 (witness 7) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 23554037758809239026115500800 23554180922998736979720662400 23553460686932981301166104960 23553462731733749260023451200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt8 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 8 (witness 8) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 23333186201614925916590069760 23333328040751284540636154880 23332620231064244117555798400 23332622275865012076413144640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt9 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 9 (witness 9) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 23092174523962369884604815360 23092314919080921171794269440 23091610164974893315902038400 23091612209775661274759384640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt10 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 10 (witness 10) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 22883087668474349376619633920 22883226809466930494654067840 22882531827203348850988179840 22882533872004116809845526080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt11 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 11 (witness 11) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 22543012114169511965527987200 22543149217245892349770206720 22542462434191306165370904960 22542464478992074124228251200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt12 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 12 (witness 12) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 22224744976607571044975356800 22224880172070192358101096000 22224203046575037892313112960 22224205091375805851170459200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt13 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 13 (witness 13) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 21866671214780306595674457600 21866804264428932403262707200 21866136528389637079036748160 21866138573190405037894094400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt14 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 14 (witness 14) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 21457169310197881112454328320 21457299905162154986695649280 21456647415174130716929581440 21456649459974898675786927680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt15 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 15 (witness 15) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 708 50 20981951625397797098381214720 20982079372911732694426775040 20981439130598224825812935040 20981441175398992784670281280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt16 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 16 (witness 16) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 707 50 20307872051766267739157675520 20307995759472971523775148160 20307379289479694838322323840 20307381334280462797179670080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt17 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 17 (witness 17) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 707 50 19605754051142910687558074880 19605873552125537819122813440 19605276287523933556044620160 19605278332324701514901966400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt18 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 18 (witness 18) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 706 50 18904647646923931588272903360 18904762947541640611828435200 18904183638381488672076620160 18904185683182256630933966400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt19 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 19 (witness 19) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 705 50 17881783643755963020853929600 17881892815691891705939136000 17881345423422864232857624960 17881347468223632191714971200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt20 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 20 (witness 20) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 704 50 16980296177797769884941734400 16980399948006901826035084800 16979882471809348907876376960 16979884516610116866733723200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt21 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 21 (witness 21) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 703 50 16347315931372529998413786720 16347415909069738017022032000 16346917262341350081352851840 16346919307142118040210198080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt22 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 22 (witness 22) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 701 50 15222423366483281889083769600 15222516604980576854646528000 15222050563947942217511756160 15222052608748710176369102400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt23 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 23 (witness 23) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 699 50 14490920464638867497942215200 14491009320166485499917268800 14490567118243685127104127360 14490569163044453085961473600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt24 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 24 (witness 24) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 697 50 13633199408715776365411117440 13633283125734762809653584480 13632865557165284641196630400 13632867601966052600053976640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt25 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 25 (witness 25) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 695 50 12680344497464666398190384640 12680422505839041261738186240 12680033827315850400263725440 12680035872116618359121071680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt26 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 26 (witness 26) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 692 50 11783161256572788854363190720 11783233889894388131376328800 11782872126831722255558271360 11782874171632490214415617600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt27 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 27 (witness 27) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 689 50 10952957522425257213063782400 10953025182010627006655139840 10952687985663015525020492160 10952690030463783483877838400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt28 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 28 (witness 28) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 699 50 13908828354788285427649121280 13908913721939613250724561280 13908487057258104846273110400 13908489102058872805130456640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt29 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 29 (witness 29) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 697 50 13245598136653453574439765120 13245679529968812344878188960 13245275453393842997272928640 13245277498194610956130274880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt30 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 30 (witness 30) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 695 50 12616359615416100679784812800 12616437239629447518585532800 12616048882494206561166975360 12616050927294974520024321600
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt31 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 31 (witness 31) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 694 50 12024772578686469245347065600 12024846658710233508673497600 12024476529368361665976754560 12024478574169129624834100800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt32 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 32 (witness 32) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 697 50 13152783434254738504470051840 13152864270901697569863417600 13152462028795706384420069760 13152464073596474343277416000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt33 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 33 (witness 33) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 696 50 12660303861118556495773401600 12660381747404343742615912800 12659994427899881199235916160 12659996472700649158093262400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt34 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 34 (witness 34) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 695 50 12434431744143138452116343040 12434508277556686654525470720 12434125569647727633285144960 12434127614448495592142491200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt35 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 35 (witness 35) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 694 50 11989054990062935298080179200 11989128854799203583817797120 11988762550515425166331109760 11988764595316193125188456000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt36 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 36 (witness 36) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 698 50 13249478174085970373466540000 13249559588638885695793094400 13249154857873097346249548160 13249156902673865305106894400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt37 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 37 (witness 37) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 698 50 13054544137013130970758460800 13054624383362602851669576960 13054226937240661849262678400 13054228982041429808120024640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt38 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 38 (witness 38) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 697 50 12881806846030364648465157120 12881886057929780960131641600 12881490989803692716507160960 12881493034604460675364507200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt39 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 39 (witness 39) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 697 50 12703179488321505041843927040 12703257629877288566222484480 12702868551462111076403798400 12702870596262879035261144640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt40 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 40 (witness 40) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 697 50 12707147727697496723652326400 12707225892555653483133753600 12706837618311119924360012160 12706839663111887883217358400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt41 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 41 (witness 41) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 698 50 12873922993507034613248640000 12874002156839393198296012800 12873609513424639575873970560 12873611558225407534731316800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt42 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 42 (witness 42) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 695 50 12127387592928696016128973920 12127462285129523997707773440 12127089126965388329140248960 12127091171766156287997595200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt43 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 43 (witness 43) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 700 50 13481061731629282054126598400 13481144530851141454547160000 13480731917921810924224536960 13480733962722578883081883200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt44 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 44 (witness 44) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 711 50 17172002721240019894010794560 17172107622403731349847445600 17171585299804118572583510400 17171587344604886531440856640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt45 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 45 (witness 45) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 717 50 19206384497850281224331059200 19206501578367716101935513600 19205917650822280693412684160 19205919695623048652270030400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt46 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 46 (witness 46) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 720 50 20450024969790181537807650720 20450149493261988344708435040 20449529493855362677983830400 20449531538656130636841176640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt47 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 47 (witness 47) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 723 50 21265432927412607328038186240 21265562329501867243752280320 21264916430280397661643104640 21264918475081165620500450880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt48 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 48 (witness 48) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 725 50 21824982261122610039101176320 21825115009313803734140513280 21824451380696276751327584640 21824453425497044710184930880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt49 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 49 (witness 49) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 727 50 22230653235656953348932825600 22230788407315134042124108800 22230117473624110827198898560 22230119518424878786056244800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt50 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 50 (witness 50) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 730 50 22531826642162088933508020480 22531963612744389274845868800 22531282832038807172176306560 22531284876839575131033652800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt51 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 51 (witness 51) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 730 50 22761055953815584172945990400 22761194292333726685353619200 22760509112863869584169394560 22760511157664637543026740800
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt52 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 52 (witness 52) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 729 50 22941244200731563895259859200 22941383614724996767161244800 22940690199636606623150924160 22940692244437374582008270400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt53 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 53 (witness 53) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 728 50 23083666070133160788683351040 23083806332448424296462562560 23083112454090266571950678400 23083114498891034530808024640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt54 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 54 (witness 54) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 726 50 23199309334658484683093376000 23199450286382212026311395200 23198750704360432785997848960 23198752749161200744855195200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt55 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 55 (witness 55) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 725 50 23294454938719643781100836000 23294596456622582111862180000 23293894715339841111323468160 23293896760140609070180814400
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt56 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 56 (witness 56) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 724 50 23373606744959302374876385920 23373748733334512457757024800 23373046530709651639686291840 23373048575510419598543638080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt57 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 57 (witness 57) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 723 50 23438890712577739988741192640 23439033089527949539398738720 23438325608258170866816147840 23438327653058938825673494080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt58 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 58 (witness 58) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 722 50 23495195722580643502556962560 23495338433464103968152320160 23494631488306605953150509440 23494633533107373912007855680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt59 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 59 (witness 59) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 721 50 24401753960710402812690639360 24401902093097593702633701120 24401168211295941261249110400 24401170256096709220106456640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt60 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 60 (witness 60) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 720 50 24425616774621557458823754240 24425765046876854028863139840 24425032237101221653089509760 24425034281901989611946856000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt61 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 61 (witness 61) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 719 50 24690185256541475290914146880 24690335109509740249857248640 24689593036683104364136391040 24689595081483872322993737280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt62 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 62 (witness 62) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 718 50 24701256442354014697096802880 24701406359306125906884398400 24700663649747003989428167040 24700665694547771948285513280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt63 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 63 (witness 63) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 717 50 24829452763036657450805606400 24829603444370939096251146240 24828858512444228423675437440 24828860557244996382532783680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt64 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 64 (witness 64) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 717 50 24832326585736040908466381760 24832477282211866406648305440 24831732682573629208738554240 24831734727374397167595900480
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt65 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 65 (witness 65) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 716 50 24834588223986388013511075840 24834738932056036581973090560 24833992834189724654687379840 24833994878990492613544726080
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt66 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 66 (witness 66) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 715 50 24836477243191045663963207680 24836627959850961053646105600 24835884182182815047065952640 24835886226983583005923298880
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt67 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 67 (witness 67) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 714 50 24838070045465649841711617600 24838220769812558455380768000 24837475804128402823495704960 24837477848929170782353051200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt68 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 68 (witness 68) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 714 50 24839328652655110727051219040 24839479382701609745601026400 24838734609940162460125127040 24838736654740930418982473280
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt69 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 69 (witness 69) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 713 50 24840437830553767982888289600 24840588565477355737761864000 24839843396172681442541592960 24839845440973449401398939200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt70 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 70 (witness 70) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 712 50 24841423816757080806482002080 24841574570578682826535096800 24840751844314866011369005440 24840753889115633970226351680
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt71 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 71 (witness 71) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 711 50 24842636365541289413965416000 24842787207605311687518283200 24841529422767792727572504960 24841531467568560686429851200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt72 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 72 (witness 72) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 711 50 24843702286296792877600604160 24843853213748274547989400320 24842172468808789979873304960 24842174513609557938730651200
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt73 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 73 (witness 73) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 710 50 24844664831651524569798180000 24844815841308140778873876000 24842723760943747006827749760 24842725805744514965685096000
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
private theorem receipt74 : BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment
    5474 74 (witness 74) := by
  apply checks_of_runs_fast _ _ _ _ _ _ 709 50 24848652275410005293007667680 24848803383499830302611132320 24846311345990859967154774400 24846313390791627926012120640
  · decide +kernel
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  all_goals decide +kernel
theorem checked (i : Fin 75) (pos : 0 < i.val) :
    BlockChecks terminalBank.shape terminalBank.nodeRows terminalBank.poleMoment 5474 i.val (witness i.val) := by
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
theorem positive {h : ℕ} (lo : 5474 ≤ h) (hi : h ≤ 11304) (i : Fin 75) (pos : 0 < i.val) :
    KoalaRect.rectDebit h terminalBank.nodeRows terminalBank.poleMoment (witness i.val).U <
      KoalaRect.rectGain 178344 h terminalBank.shape i.val (witness i.val).U (witness i.val).order :=
  strict_of_checks lo (by omega) (by decide) (by decide) pos (checked i pos)
end Lower6960.FarSummitTerminal
end Z7000FarTerm1
end
end UnitSummitRect7101
