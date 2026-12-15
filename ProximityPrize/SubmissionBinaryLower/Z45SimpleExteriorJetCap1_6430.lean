import ProximityPrize.SubmissionBinaryLower.Z45SimpleExteriorSurplus6433

namespace ProximityPrize.SubmissionBinaryLower.B6445Simple

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430 allowance6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

attribute [local irreducible] rankKerD localMoment

private theorem ext_tail_at6430 {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (mid : (f.F.coeff 1).coeff 2 = 0) (i : I) (hi : i ∈ exceptionalSites f) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 (tailDegree f i) H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 =
        (X : Fibre K) ^ (tailPower f i) * L := by
  obtain ⟨ord, ex⟩ := (Finset.mem_filter.mp hi).2
  rcases ord with one | two
  · obtain ⟨L, n, cap, eq⟩ := exceptional_fibre f height i ex
    have h1 : 5 - (2 * f.k i - 1) = tailDegree f i := by simp [tailDegree, one]
    have h2 : 2 * f.k i - 1 = tailPower f i := by simp [tailPower, one]
    rw [h1] at cap
    rw [h2] at eq
    exact ⟨L, n, cap, eq⟩
  · obtain ⟨L, n, cap, eq⟩ := exceptional_two_of_zero_middle f height mid i two ex
    have h1 : 1 = tailDegree f i := by unfold tailDegree; rw [ite_eq_right (fun h => by omega)]
    have h2 : 4 = tailPower f i := by unfold tailPower; rw [ite_eq_right (fun h => by omega)]
    rw [h1] at cap
    rw [h2] at eq
    exact ⟨L, n, cap, eq⟩

private theorem ext_regular_sum_gen {u₀ u₁ : I → K} {q : ℕ} (p : Plan) (hr : p.r = 0)
    (f : Model u₀ u₁ q) (T H : ℕ) :
    (∑ r : ↥(regular f), Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (T + p.s * H))) =
      (∑ i : ↥(regularSites f), Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (T + p.s * H))) := by
  classical
  rw [Finset.sum_coe_sort (regular f) (fun i : I => Fintype.card (B6402RegularSystem.Tests (primary p f i) p.s p.b p.J (T + p.s * H)))]
  rw [Finset.sum_coe_sort (regularSites f) (fun i : I => Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T + p.s * H)))]
  have sub : regular f ⊆ regularSites f := fun i hi => by
    obtain ⟨_, hk, hreg⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hk, hreg⟩
  calc
    _ = ∑ i ∈ regular f, Fintype.card (B6402RegularSystem.Tests (primaryTest p f i) p.s (missed p f i) p.J (T + p.s * H)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨_, hk, hreg⟩ := Finset.mem_filter.mp hi
      simp [primaryTest, missed, hk, hreg]
    _ = _ := by
      apply Finset.sum_subset sub
      intro i hi hnot
      obtain ⟨_, h12, hreg⟩ := Finset.mem_filter.mp hi
      rcases h12 with h1 | h2
      · have hm : missed p f i = 0 := by simp [missed, h1, hreg, hr]
        rw [hm]; simp [B6402RegularSystem.Tests, B6402RegularSystem.Slice]
      · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hreg⟩)).elim

private theorem model_exterior_capture_gen {u₀ u₁ : I → K} {q : ℕ}
    (p : Plan) (hr : p.r = 0) (hs : 1 ≤ p.s) (room : 4 ≤ p.J + p.s) (old depthE : ℕ)
    (f : Model u₀ u₁ q)
    (mid : (f.F.coeff 1).coeff 2 = 0) (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (hH : mixed q f.F ≤ q * p.seed) (wf : wY - 1 ≤ f.WF)
    (rho : K[X]) (pn : rho ≠ 0) (away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0)
    (jetFactor : ∀ u : Global K wY (old + 2 * depthE * rho.natDegree) p.s q (q * p.seed),
      (changedOrdinate (shearRatio d) (source q (q * p.seed) u)).natDegree ≤ p.J →
      exteriorTests2 f.F rho depthE p.J (q * p.seed + p.s * mixed q f.F) u = 0 →
      spatialEmbed6411 (rho ^ (2 * depthE)) ∣ resultant f.F (source q (q * p.seed) u) 1 p.s)
    (test :
      (∑ i, Fintype.card (Seeds (primary p f i) p.s q (q * p.seed))) +
        (∑ i : ↥(regularSites f), Fintype.card (B6402RegularSystem.Tests (primaryTest p f i.val) p.s (missed p f i.val) p.J (q * p.seed + p.s * mixed q f.F))) +
        Fintype.card (ExceptionalRows (↥(exceptionalSites f)) p.s (p.J + p.s) (q * p.seed) (mixed q f.F) (fun e => missed p f e.val)) +
        Fintype.card (ExteriorTests2 depthE p.J p.s (q * p.seed + p.s * mixed q f.F) rho.natDegree) +
        Fintype.card (GradedSlots wY (old + 2 * depthE * rho.natDegree - f.WF) (p.s - 1) q (q * p.seed - mixed q f.F) (p.J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots wY (old + 2 * depthE * rho.natDegree) p.s q (q * p.seed) p.J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (primary p f i - f.k i) (p.s - 1) q (q * p.seed - mixed q f.F))) +
        Fintype.card (ExceptionalColumns (↥(exceptionalSites f)) p.s (p.J + p.s) (q * p.seed) (mixed q f.F) (fun e => missed p f e.val) (fun e => tailDegree f e.val))) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ p.J + 4 * p.s ∧
      E.card ≤ 2097152 * mixed q f.F ∧
      (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ q * p.seed + p.s * mixed q f.F) ∧
      weightedSupportDegree Q wY + 2 * p.b * (regular f).card ≤
        old + p.s * (f.WF - (wY - 1)) ∧
      (∀ i, resultantOrder (primary p f i) (f.k i) p.s ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2 * p.b else 0)) ∧
      ∀ z ∉ E, ∀ (P : K[X]) (fits : Finset I), P.natDegree ≤ wY → evalContact (evalZContact f.F z) P = 0 →
        (∀ i, i ∈ fits ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
        IsCoprime rho (((evalZContact f.F z).coeff 1).eval P) →
        old < (∑ i, if i ∈ fits then 2 * primary p f i else 2 * missed p f i) →
        BCHKSSubstitutionVanish.triEval Q z P = 0 := by
  classical
  let R := ↥(regular f)
  let E := ↥(exceptionalSites f)
  let reg : R → I := Subtype.val
  let ex : E → I := Subtype.val
  choose L Ln Lb Lf using fun e : E => ext_tail_at6430 f le_rfl mid e.val e.property
  have cover (i : I) (hi : i ∈ regular f) : ∃ r : R, reg r = i ∧ p.b = p.b := ⟨⟨i, hi⟩, rfl, rfl⟩
  have mark (i : I) (n : missed p f i ≠ 0) :
      (∃ r : R, reg r = i ∧ p.b = missed p f i) ∨
        (∃ e : E, ex e = i ∧ missed p f (ex e) = missed p f i) := by
    rcases missed_site p f i n with r | e
    · obtain ⟨_, h12, hreg⟩ := Finset.mem_filter.mp r
      rcases h12 with h1 | h2
      · exact (n (by simp [missed, h1, hreg, hr])).elim
      · have hm : missed p f i = p.b := by simp [missed, h2, hreg]
        exact Or.inl ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hreg⟩⟩, rfl, hm.symm⟩
    · exact Or.inr ⟨⟨i, e⟩, rfl, rfl⟩
  have budget : (∑ i, Fintype.card (Seeds (primary p f i) p.s q (q * p.seed))) +
      (∑ r : R, Fintype.card (B6402RegularSystem.Tests (primary p f r.val) p.s p.b p.J (q * p.seed + p.s * mixed q f.F))) +
      Fintype.card (ExceptionalRows E p.s (p.J + p.s) (q * p.seed) (mixed q f.F) (fun e => missed p f e.val)) +
      Fintype.card (ExteriorTests2 depthE p.J p.s (q * p.seed + p.s * mixed q f.F) rho.natDegree) +
      Fintype.card (GradedSlots wY (old + 2 * depthE * rho.natDegree - wdeg wY f.F) (p.s - 1) q (q * p.seed - mixed q f.F) (p.J - 4) d.natDegree (seedDegree d)) <
    Fintype.card (GradedSlots wY (old + 2 * depthE * rho.natDegree) p.s q (q * p.seed) p.J d.natDegree (seedDegree d)) +
      (∑ i, Fintype.card (Seeds (primary p f i - f.k i) (p.s - 1) q (q * p.seed - mixed q f.F))) +
      Fintype.card (ExceptionalColumns E p.s (p.J + p.s) (q * p.seed) (mixed q f.F) (fun e => missed p f e.val) (fun e => tailDegree f e.val)) := by
    rw [ext_regular_sum_gen p hr f (q * p.seed) (mixed q f.F), f.fw]
    exact test
  have cap := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, drop, qn, qd, loss, seed, wt, ord, capture⟩ := interpolate_cleared_exterior6419
    (w := wY) (W := old + 2 * depthE * rho.natDegree) (WF := f.WF) (s := p.s) (T := q * p.seed)
    (H := mixed q f.F) (J := p.J) (JB := p.J + p.s) (by decide) hs hH (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) reg ex
    (regular f) p.b f.k (primary p f) (missed p f) (fun _ => p.b) (fun e => missed p f e.val)
    (fun e => tailPower f e.val) cover mark f.fc f.F f.eq le_rfl f.irreducible
    f.slope f.invariant f.fw.le wf f.quartic f.ord f.degree f.lifted f.exactOrd
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) d red.1 red.2.1 cap
    (fun r => (Finset.mem_filter.mp r.property).2.1) (fun r => (Finset.mem_filter.mp r.property).2.2)
    L (fun e => tailDegree f e.val)
    (fun e => (show tailDegree f e.val ≤ 4 by unfold tailDegree; split_ifs <;> decide).trans room)
    Ln (fun e => by unfold tailPower; split_ifs <;> decide) Lb Lf rho pn away depthE old
    rfl jetFactor budget
  have card : Fintype.card R ≤ 2097152 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  exact ⟨Q, drop, qn, qd, loss.trans (Nat.mul_le_mul_right _ card), seed, wt, ord, capture⟩

/-- Priced `JetCap1` certificate at `A = 1,479,141` (`4,600,0,0,0,0,0 * q` via
`jetcap1_allowance_receipt`). -/
def JetCap1Certificate6430 (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 14666 ∧
    E.card ≤ 2097152 * (41 * q) + 10000000000000000 * q ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 620217740 * q) ∧
    weightedSupportDegree Q wY ≤ 15463000000 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (1989 : ℤ) * ((Az z).card - (A6430 : ℤ)) ≤ 154496000)

private theorem native_load6430 {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (agreement : A6430 ≤ Az.card) :
    spatialCap6430 f < ∑ i, if i ∈ Az then 2 * primary plan6430 f i else 2 * missed plan6430 f i := by
  have hsub : three f ⊆ Az := B6407BetaMarked.all_three_fits d
  have hsplit (i : I) :
      (if i ∈ Az then 2 * primary plan6430 f i else 2 * missed plan6430 f i) =
      (if i ∈ Az then 2 * plan6430.base else 0) + 2 * missed plan6430 f i +
        (if i ∈ three f then 2 * (plan6430.b + plan6430.boost) else 0) := by
    by_cases hf : i ∈ Az
    · unfold B6407ZeroMiddleHybrid.primary
      have h3 : (f.k i = 3) ↔ i ∈ three f := by simp [three]
      simp only [hf, ite_true, h3]
      split_ifs <;> ring
    · have n3 : i ∉ three f := fun h => hf (hsub h)
      simp [hf, n3]
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  unfold spatialCap6430
  have hbase : 0 < plan6430.base * A6430 := by decide
  have hmul : plan6430.base * A6430 ≤ plan6430.base * Az.card := Nat.mul_le_mul_left _ agreement
  rw [← Finset.mul_sum]
  dsimp only [plan6430, Plan.base, A6430] at hbase hmul ⊢
  omega

private theorem jetcap1_wmax_aux (w reg ex3 ex2 wf : ℕ) (hwf : wf ≤ 5511771)
    (hev : ex2 + 3 * ex3 ≤ 54000) (hv : ex3 ≤ 18000)
    (h : w + 2 * 770 * reg ≤
      2 * (1989 * 1479141 + (770 * reg + 202 * ex2) + (770 + 0) * ex3) - 1 +
      2140 * (wf - 1048574)) : w ≤ 15463000000 := by omega

private theorem jetcap1_wtZ_aux (w reg ex3 ex2 wf : ℕ) (hwf : 1048574 ≤ wf)
    (h : w + 2 * 770 * reg ≤
      2 * (1989 * 1479141 + (770 * reg + 202 * ex2) + (770 + 0) * ex3) - 1 +
      2140 * (wf - 1048574)) :
    (w : ℤ) + 1540 * (reg : ℤ) ≤
      2 * (1989 * (1479141 : ℤ) + 770 * (reg : ℤ) + 202 * (ex2 : ℤ) + 770 * (ex3 : ℤ)) - 1 +
      2140 * ((wf : ℤ) - 1048574) := by
  have hx : 1 ≤ 2 * (1989 * 1479141 + (770 * reg + 202 * ex2) + (770 + 0) * ex3) := by
    exact Nat.succ_le_of_lt (Nat.mul_pos (by decide)
      (Nat.add_pos_left (Nat.add_pos_left (by decide) _) _))
  zify [hwf, hx] at h
  linarith only [h]

/-- Core `64.47` single `JetCap1` payer: given ANY exterior locator package `(rho, bad, units, jetFactor)`
and the fourth normal form at anchor `d`, produces the full `JetCap1Certificate6430` at `A = 1,479,141`
with ZERO `ZeroMiddleCases`, ZERO `Witness`/`Remaining`, ZERO tangent/PM bounds. -/
theorem exterior_jetcap1_certificate_6430 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5511771)
    (height : mixed q f.F ≤ 41 * q) (kcap : ∀ i, f.k i ≤ 3)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 468999)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (evCap : B6407H16Total.exceptionalCount f + 3 * (three f).card ≤ 54000)
    (vCap : (three f).card ≤ 18000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 ≤ (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 62001)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z))
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1 = 0) (mzero : (f.F.coeff 1).coeff 2 = 0)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (band : ∀ outside : Finset (AlgebraicClosure K),
      (∀ x ∈ outside, (∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
        ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0 ∧ ((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
      20*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+160*(d.D.n0:ℤ)+7*(d.D.n1:ℤ) ≤ 1080000 ∧ 2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ) ≤ 23000+2*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (rho : K[X]) (pn : rho ≠ 0) (away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0)
    (supply : ExteriorLoss6430 d.D rho.natDegree)
    (bad : Finset K) (badCard : bad.card ≤ 10000000000000000 * q)
    (units : ∀ t ∈ S, t ∉ bad → IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
    (jetFactor : NativeExteriorFactor6430 f den rho) :
    JetCap1Certificate6430 u₀ u₁ q S P Az := by
  have dcap : ∀ i, d.D.k i ≤ 3 := fun i => d.orders.symm ▸ kcap i
  obtain ⟨c0, c1, _, c3⟩ := same_counts d kcap
  have hExEq : B6407H16Total.exceptionalCount f = exceptional d.D := B6407H16Total.exceptional_eq_native d
  have h3eq : (three f).card = count f.k 3 := by
    unfold three count; congr 1
  have hPlaneD : (d.D.W_F - 5242874) + 2 * (d.D.n0 + d.D.n1) ≤ 468999 := by
    rw [d.weight, c0, c1]; exact plane
  have hEvD : exceptional d.D + 3 * d.D.n3 ≤ 54000 := by
    rw [← hExEq, c3, ← h3eq]; exact evCap
  obtain ⟨B,_,countB,common⟩ := supply
  have hZ := B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
  have hwD : 5242874 ≤ d.D.W_F := by rw [d.weight]; exact wfLo
  have taxB : tax d.D ≤ rho.natDegree + d.D.n0 + finiteOnes d.D + exceptional d.D + d.D.n3 + B.card := countB
  have hDegG2 : (d.D.gj 2).natDegree ≤ d.D.W_F - 5242874 := by
    have h := d.D.natDegree_gj_le 2
    have hw5 : (2 * ((2 : Fin 3) : ℕ) + 1) * wY = 5242875 := by decide
    rw [hw5] at h
    have hsub : d.D.W_F + 1 - 5242875 = d.D.W_F - 5242874 := Nat.succ_sub_succ d.D.W_F 5242874
    exact hsub ▸ h
  have hzt : tax d.D ≤ d.D.W_F - 5242874 := by
    have hden : (denominator (d.D.gj 2)).natDegree ≤ (d.D.gj 2).natDegree := by
      obtain ⟨g, gn, _, fact⟩ := B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
      have hdn : denominator (d.D.gj 2) ≠ 0 := fun h => d.D.g2_ne_zero (by simpa [h] using fact.symm)
      have hd := congrArg Polynomial.natDegree fact
      rw [Polynomial.natDegree_mul gn hdn] at hd
      omega
    exact hden.trans hDegG2
  have hpass : ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree := by
    apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
    · exact Int.natCast_nonneg _
    · simp only [nativeProfile,d.weight]; omega
    · simp only [nativeProfile]; rw [d.weight]; omega
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _
    · simp only [nativeProfile]; exact_mod_cast finiteOnes_le d.D
    · simp only [nativeProfile]; omega
    · simp only [nativeProfile, ← stable]; rw [d.weight] at hzt ⊢; omega
    · simp only [nativeProfile, ← stable]; unfold exceptional finiteOnes at taxB; omega
    · simp only [nativeProfile]
      have hw : 5242874 ≤ d.D.W_F := by rw [d.weight]; exact wfLo
      have h1 : ((d.D.W_F - 5242874 : ℕ) : ℤ) + 2 * ((d.D.n0 : ℤ) + d.D.n1) ≤ 468999 := by
        exact_mod_cast hPlaneD
      rwa [Nat.cast_sub hw] at h1
    · unfold B6407SmallGateOrdinary.DerivativeGate at deriv
      simp only [nativeProfile, d.weight, c0, c1]
      omega
    · exact band B common
    · simp only [nativeProfile]; unfold exceptional at hEvD; exact_mod_cast hEvD
  have hsurp := surplus_of_exterior_pass6430 hq f height d kcap den red rho hpass
  have hH : mixed q f.F ≤ q * plan6430.seed :=
    height.trans (by simpa only [Nat.mul_comm 41 q] using Nat.mul_le_mul_left q (by decide : 41 ≤ plan6430.seed))
  have hwf : wY - 1 ≤ f.WF := (by decide : wY - 1 ≤ 5242874).trans wfLo
  obtain ⟨Q, Eold, qn, qd, lossOld, seed, wt, ord, capture⟩ :=
    model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 1070
      f mzero den red hH hwf rho pn away jetFactor
      (by rw [show 2 * 1070 = 2140 by decide]; exact hsurp)
  have qd' : Q.natDegree ≤ 14666 := qd.trans (by decide : plan6430.J + 4 * plan6430.s ≤ 14666)
  let E := Eold ∪ bad
  have hLoss : E.card ≤ 2097152 * (41 * q) + 10000000000000000 * q :=
    (Finset.card_union_le Eold bad).trans
      (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
  have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 620217740 * q := by
    intro j a
    have h2 : q * plan6430.seed + plan6430.s * mixed q f.F ≤ 620217740 * q := by
      change q * 620130000 + 2140 * mixed q f.F ≤ 620217740 * q; omega
    exact (seed j a).trans h2
  have hEx2Eq : (ex2 f).card = B6407H16Total.exceptionalCount f := by
    have h1 := (class_counts f kcap).2.2.2.2.1
    have h2 : ex2 f = classSites f 4 := by
      unfold ex2 classSites
      apply Finset.filter_congr
      intro i _
      have hk := kcap i
      interval_cases h : f.k i <;> by_cases e : B6407LabelFibre.exceptional f i <;>
        simp [pointClass, h, e]
    rw [h2]; exact h1
  have hms : (∑ i, missed plan6430 f i) = 770 * (regular f).card + 202 * (ex2 f).card := by
    simpa only [plan6430, Nat.zero_mul, Nat.add_zero] using missed_sum_r0 plan6430 rfl f kcap
  have hbase3000 : plan6430.base = 1989 := by decide
  have hw1 : wY - 1 = 1048574 := by decide
  have hWmax : weightedSupportDegree Q wY ≤ 15463000000 := by
    unfold spatialCap6430 at wt
    rw [hms, hbase3000, hw1] at wt
    dsimp only [plan6430, A6430] at wt
    have hev' : (ex2 f).card + 3 * (three f).card ≤ 54000 := by rw [hEx2Eq]; exact evCap
    exact jetcap1_wmax_aux _ _ _ _ _ wfHi hev' vCap wt
  have hRoot : ∀ t ∈ S, t ∉ E → BCHKSSubstitutionVanish.triEval Q t (P t) = 0 := by
    intro t ht he
    obtain ⟨b⟩ := native t ht
    have pd : (P t).natDegree ≤ wY := b.message ▸ b.D.hPdeg
    have eq : evalContact (evalZContact f.F t) (P t) = 0 := by
      rw [← b.message, ← b.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact b.D.hFvan
    have fit (i : I) : i ∈ Az t ↔ (P t).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval t := by
      rw [eval_linePow, ← b.fitSet, b.fullFits, b.message, b.received]
    exact capture t (fun h => he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
      (units t ht (fun h => he (Finset.mem_union_right _ h))) (native_load6430 b (agreement t ht))
  have hDef : ∀ t ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az t, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (1989 : ℤ) * ((Az t).card - (A6430 : ℤ)) ≤ 154496000 := by
    intro t ht
    obtain ⟨b⟩ := native t ht
    have hg : G_val f.WF f.k (Az t) ≤ 62000 := by have := gap t ht; omega
    have hcharge := B6407BetaMarked.charge_identity b kcap
    have hord := order_sum_zm plan6430 rfl rfl b kcap
      (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
    unfold spatialCap6430 at wt
    rw [hms, hbase3000, hw1] at wt
    dsimp only [plan6430, A6430] at wt
    have hfl : 1048574 ≤ f.WF := by omega
    have hwtZ : (weightedSupportDegree Q wY : ℤ) + 1540 * ((regular f).card : ℤ) ≤
        2 * (1989 * (A6430 : ℤ) + 770 * ((regular f).card : ℤ) + 202 * ((ex2 f).card : ℤ) +
          770 * ((three f).card : ℤ)) - 1 + 2140 * ((f.WF : ℤ) - 1048574) :=
      jetcap1_wtZ_aux _ _ _ _ _ hfl wt
    have hE2le : ((ex2 f).card : ℤ) ≤ 54000 := by rw [hEx2Eq]; omega
    change (2 * (1989 : ℤ)) * ((Az t).card : ℤ) + 2 * (770 : ℤ) * ((three f).card : ℤ) +
      (2140 : ℤ) * _ ≤ _ at hord
    linarith only [hwtZ, hord, hcharge, hg, hE2le]
  exact ⟨Q, E, qn, qd', hLoss, hSeed, hWmax, hRoot, hDef⟩

/-- End-to-end native `JetCap1` certificate using `native_exterior_family6430` +
`native_exterior_units6411` + `native_exterior_factor_jetcap1` + `ZeroMiddleDirect6430`. -/
theorem native_jetcap1_certificate_6430 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5511771)
    (height : mixed q f.F ≤ 41 * q)
    (plane : (f.WF - 5242874) + 2 * (count f.k 0 + count f.k 1) ≤ 468999)
    (deriv : B6407SmallGateOrdinary.DerivativeGate f)
    (evCap : B6407H16Total.exceptionalCount f + 3 * (three f).card ≤ 54000)
    (vCap : (three f).card ≤ 18000)
    (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    (agreement : ∀ t ∈ S, A6430 ≤ (Az t).card)
    (gap : ∀ t ∈ S, G_val f.WF f.k (Az t) < 62001)
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (mid : d.D.gj 1 = 0) (clean : MiddleStable f z)
    (R T : FractionRing K[X])
    (normal : (d.D.f1.map planeMap).eval (planeValue s) / planeMap (d.D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (band : ∀ outside : Finset (AlgebraicClosure K),
      (∀ x ∈ outside, (∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
        ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0 ∧ ((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
      20*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)+160*(d.D.n0:ℤ)+7*(d.D.n1:ℤ) ≤ 1080000 ∧ 2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ) ≤ 23000+2*(8*(((d.D.W_F:ℤ) - 5242874))+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (stable : tax d.D = den.natDegree)
    (large : 1000000 < S.card) :
    JetCap1Certificate6430 u₀ u₁ q S P Az := by
  let use (t : K) (ht : t ∈ S) : NativeAt f t (P t) (Az t) :=
    if eq : t = z then eq ▸ d else (native t ht).some
  have anchor : use z hz = d := by simp [use]
  have low' : LowRepresentative (use z hz) := anchor.symm ▸ low
  have mid' : (use z hz).D.gj 1 = 0 := anchor.symm ▸ mid
  obtain ⟨z₁, h₁, sep⟩ := Finset.exists_mem_ne (s := S) (by omega) z
  have big : 2 * (f.WF - 5242874) < S.card := by omega
  have many : mixed q f.F + (f.WF - 5242874) / 3 < S.card := by rcases hq with rfl | rfl <;> omega
  obtain ⟨rho, mon, degree, simple, countSup, points⟩ :=
    native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
  rw [anchor] at degree countSup points
  have mzero := d.generic_middle_zero clean mid
  obtain ⟨bad, price, units⟩ := native_exterior_units6411 S P Az use z d mzero rho mon
    (fun x hx => ⟨(points x hx).2.1, (points x hx).2.2.2.1⟩)
  have dmax := d.D.natDegree_gj_le 2
  change (d.D.gj 2).natDegree ≤ d.D.W_F + 1 - 5242875 at dmax
  rw [d.weight] at dmax
  have dr : rho.natDegree ≤ 268897 := by omega
  have cm : rho.natDegree * mixed q f.F ≤ 268897 * (41 * q) := Nat.mul_le_mul dr height
  have reserve : 268897 * (41 * q) ≤ 10000000000000000 * q := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right q (by decide)
  have away : ∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0 := by
    intro i zeros
    have mapped : (rho.map (algebraMap K (AlgebraicClosure K))).eval
        (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i)) = 0 := by
      rw [eval_map_apply, zeros, map_zero]
    exact (points _ mapped).1 i rfl
  have jfac : NativeExteriorFactor6430 f den rho := by
    intro u capU tests
    exact native_exterior_factor_jetcap1 f den red mzero
      (spatialCap6430 f + 2 * 1070 * rho.natDegree) plan6430.s (q * plan6430.seed) plan6430.J 1070
      rho mon simple (fun x hx => (points x hx).2.2) u capU tests
  have kcap : ∀ i, f.k i ≤ 3 := fun i => d.orders ▸ low.orderCap i
  exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap S P Az
    native agreement gap hz d s mid mzero R T normal band den red stable rho mon.ne_zero away
    countSup bad (price.trans (cm.trans reserve)) units jfac

end ProximityPrize.SubmissionBinaryLower.B6445Simple
