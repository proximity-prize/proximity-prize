import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Band78A1_ClassCert
import ProximityPrize.SubmissionLower.Band78A1_DegreeIntro

namespace Band78A1


/-!
# C15 - kernel-checkable certificate for the degree-split loss cell (`C15.DegreePointwise`)

Fork of the last part of `C10_ClassCert` (generator).  Reused unchanged from C10: the grid
lemmas, `gridOK` / `grid_sound`, `class_cost`, `tail_bound`, `Tied`, `billA` / `billB`.

Changes with respect to `C10.classPointwise_of_grid`:
* the stage bill is the bill of the base tier (`Tier.base`), with its own affine majorant `αN + β·r`;
* the surcharge bill of the first class has its own affine majorant `αSN + βS·rA`
  (`rA = headMass − headExit`), so the first class is priced with slopes `β + βS` (`gridGD`), the later
  classes with `β` (the shipped `Tied` data);
* `tierValid_of_fast`: the side conditions `TierValid` from Boolean checks.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace C15
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.WideData (freeShape reserve introIndices)
open Koala6978.Band78A1.WideShrink
open Koala6978.Band2429.ExactRank (rank)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open K1_14 (Shape)
open K1_14_2_2_2 (ordinaryBudget)
open P1_7_4 (Mass running weightedBill degreeVector introWeight dotQ dotQ_mono_mass)
open P1_7_4_3 (mix)
open C10

/-! ## Tier side conditions from Boolean checks -/

/-- A dummy profile with zero history: `rate_spec_of_fast` on it yields `RateOK` for arbitrary rate lists
(the soundness lemma of `checkRateOKListNear` is private in `Band78_WideShrink`). -/
def rateProf (rs hs : List ℕ) : Profile :=
  ⟨fun _ => ⟨0, 0, 0, 0⟩, List.replicate 25 (fun _ => 0), rs, hs, fun _ => 0, 0, 0, 0, 0⟩

theorem rateProf_history (rs hs : List ℕ) (i : ℕ) (hi : i < 25) :
    (rateProf rs hs).history i = fun _ => 0 := by
  interval_cases i <;> rfl

theorem rateOK_of_fast (rs hs : List ℕ) (h : checkRateOKListNear rs hs 25 = true) (i : Fin 25) :
    Band.near.RateOK ((rs.getD i.val 0 : ℕ) : ℚ) ((hs.getD i.val 0 : ℕ) : ℚ) :=
  (rate_spec_of_fast (rateProf rs hs) _ rfl h (List.all_eq_true.mpr fun j hj => decide_eq_true (by
    refine (min_le_right _ _).trans ?_
    rw [rateProf_history rs hs j (List.mem_range.mp hj)]
    unfold dot4
    simp only [mul_zero, add_zero]
    exact Nat.cast_nonneg _)) i).1

theorem tierValid_of_fast (prof : Profile) (t : Tier) (i1 : Fin 25) (is : List (Fin 25))
    (cA cB : Fin 4 → ℕ) (hint : introIndices = i1 :: is)
    (hcA : ∀ k, capA i1 k ≤ cA k) (hcB : ∀ k, capB (prof.movingShape 0) i1 is k ≤ cB k)
    (hmono : (List.range 25).all (fun i => Nat.ble (t.aB i) (t.aA i)) = true)
    (hrB : checkRateOKListNear t.rateB t.height 25 = true)
    (hrA : checkRateOKListNear t.rateA t.height 25 = true)
    (hdB : (List.range 25).all (fun i => decide (dot4 (prof.cutWeight 0 i)
      (fun k => min (prof.history i k) ((cB k : ℕ) : ℚ)) ≤ ((t.aB i : ℕ) : ℚ))) = true)
    (hdA : (List.range 25).all (fun i => decide (dot4 (prof.cutWeight 0 i)
      (fun k => min (prof.history i k) ((cA k : ℕ) : ℚ)) ≤ ((t.aA i : ℕ) : ℚ))) = true) :
    TierValid prof t i1 is where
  intro := hint
  mono i := Nat.le_of_ble_eq_true (List.all_eq_true.mp hmono i.val (List.mem_range.mpr i.isLt))
  okB i := rateOK_of_fast _ _ hrB i
  okA i := rateOK_of_fast _ _ hrA i
  specB i := by
    have h := of_decide_eq_true (List.all_eq_true.mp hdB i.val (List.mem_range.mpr i.isLt))
    rw [← dotQ_eq_dot4] at h
    exact (dotQ_mono_mass (fun _ => Nat.cast_nonneg _)
      (fun k => min_le_min le_rfl ((Nat.cast_le (α := ℚ)).mpr (hcB k)))).trans h
  specA i := by
    have h := of_decide_eq_true (List.all_eq_true.mp hdA i.val (List.mem_range.mpr i.isLt))
    rw [← dotQ_eq_dot4] at h
    exact (dotQ_mono_mass (fun _ => Nat.cast_nonneg _)
      (fun k => min_le_min le_rfl ((Nat.cast_le (α := ℚ)).mpr (hcA k)))).trans h

/-! ## Affine majorant of a stage bill with arbitrary weights -/

theorem bill_le_gen (prof : Profile) (v : ℕ → Mass) (tab : ℕ → Mass)
    (htab : ∀ i ≤ 25, ∀ k : Fin 4, running v i k = tab i k)
    (θ : Fin 4 → ℚ) (caps : ℕ → Mass) (r : Fin 4 → ℚ)
    (hcap : ∀ i k, caps i k ≤ prof.history i k ∧ caps i k ≤ r k) :
    weightedBill 25 v caps ≤
      billA prof tab θ + (billB prof tab θ 0 * r 0 + billB prof tab θ 1 * r 1 +
        billB prof tab θ 2 * r 2 + billB prof tab θ 3 * r 3) := by
  rw [weightedBill_eq_of_table 25 v caps tab htab]
  have dpos : ∀ i < 25, ∀ k : Fin 4, 0 ≤ tab (i + 1) k - tab i k := by
    intro i hi k
    rw [← htab (i + 1) hi, ← htab i hi.le, running]
    exact sub_nonneg.mpr (le_max_left _ _)
  unfold billA billB
  have main : ∀ n ≤ 25,
      sumN (fun i => dot4 (fun k => tab (i + 1) k - tab i k) (caps i)) n ≤
      sumN (fun i =>
        (if θ 0 < prof.history i 0 then 0 else (tab (i + 1) 0 - tab i 0) * prof.history i 0) +
        (if θ 1 < prof.history i 1 then 0 else (tab (i + 1) 1 - tab i 1) * prof.history i 1) +
        (if θ 2 < prof.history i 2 then 0 else (tab (i + 1) 2 - tab i 2) * prof.history i 2) +
        (if θ 3 < prof.history i 3 then 0 else (tab (i + 1) 3 - tab i 3) * prof.history i 3)) n +
      (sumN (fun i => if θ 0 < prof.history i 0 then tab (i + 1) 0 - tab i 0 else 0) n * r 0 +
       sumN (fun i => if θ 1 < prof.history i 1 then tab (i + 1) 1 - tab i 1 else 0) n * r 1 +
       sumN (fun i => if θ 2 < prof.history i 2 then tab (i + 1) 2 - tab i 2 else 0) n * r 2 +
       sumN (fun i => if θ 3 < prof.history i 3 then tab (i + 1) 3 - tab i 3 else 0) n * r 3) := by
    intro n
    induction n with
    | zero => intro _; simp [sumN]
    | succ n ih =>
      intro hn
      have ih' := ih (Nat.le_of_succ_le hn)
      have t0 := term_le _ _ _ _ (θ 0) (dpos n hn 0) (hcap n 0).1 (hcap n 0).2
      have t1 := term_le _ _ _ _ (θ 1) (dpos n hn 1) (hcap n 1).1 (hcap n 1).2
      have t2 := term_le _ _ _ _ (θ 2) (dpos n hn 2) (hcap n 2).1 (hcap n 2).2
      have t3 := term_le _ _ _ _ (θ 3) (dpos n hn 3) (hcap n 3).1 (hcap n 3).2
      simp only [sumN, dot4] at ih' ⊢
      linarith
  exact main 25 le_rfl

/-! ## The first class with its surcharge -/

/-- Grid data of the first class: the shipped `Tied` data `g` (slopes `β` of the base bill) with the
surcharge slopes added, and the bound `L`. -/
def gridGD (g : GD) (βS : Fin 4 → ℕ) (L : ℕ) : GD :=
  ⟨g.U, g.J, g.B, g.c0, g.c1, g.c2, g.β0 + βS 0, g.β1 + βS 1, g.β2 + βS 2, g.β3 + βS 3, L⟩

/-- Linear part of the surcharge bill. -/
def headSur (βS : Fin 4 → ℕ) (i1 : Fin 25) (cl : List ClassData) : ℕ :=
  βS 0 * (headMass i1 cl 0 - headExit cl 0) + βS 1 * (headMass i1 cl 1 - headExit cl 1) +
  βS 2 * (headMass i1 cl 2 - headExit cl 2) + βS 3 * (headMass i1 cl 3 - headExit cl 3)

theorem top_bound2 {t : Shape} {β βS : Fin 4 → ℕ} {i1 : Fin 25} {is : List (Fin 25)} {g : GD} {L : ℕ}
    {T0 T1 T2 : List (ℕ × ℕ)} {top0 top1 top2 Kc : ℕ} {bps0 bps2 : List ℕ}
    (tied : Tied t β i1 is g T0 T1 T2 top0 top1 top2 Kc)
    (hgrid : gridOK (gridGD g βS L) T0 T1 T2 top0 top1 top2 bps0 bps2 = true)
    {total : Fin 3 → ℕ} {cl : List ClassData}
    (htot : ∀ j, total j ≤ degreeVector (freeShape 0) j) (h : Cell t (i1 :: is) total cl) :
    costSum t β (i1 :: is) cl + headSur βS i1 cl ≤ L + Kc := by
  have hJB : g.J ≤ g.B := by
    have h' := hgrid
    simp only [gridOK, Bool.and_eq_true] at h'
    exact Nat.le_of_ble_eq_true h'.1.2
  cases h with
  | cons _ _ _ d rest x y cl' sum capr xy hx hy tail =>
  have hrest : ∀ j, rest j ≤ nextCap i1 (degreeVector (freeShape 0)) j :=
    fun j => le_min (by have := sum j; have := htot j; omega) (capr j)
  have tb := tail_bound (β := β) tail (nextCap i1 (degreeVector (freeShape 0))) (fun _ => 0) hrest
  rw [tied.T0, tied.T1, tied.T2, tied.K] at tb
  simp only [Nat.zero_mul, Nat.zero_add] at tb
  have ec : costSum t β (i1 :: is) ((d, x, y) :: cl') =
      costOf β (classMass (freeShape i1) d) (d, x, y) + costSum t β is cl' := rfl
  have es : headSur βS i1 ((d, x, y) :: cl') =
      βS 0 * classMass (freeShape i1) d 0 + βS 1 * (classMass (freeShape i1) d 1 - x) +
      βS 2 * (classMass (freeShape i1) d 2 - y) + βS 3 * classMass (freeShape i1) d 3 := rfl
  rw [ec, es]
  suffices hmain : costOf β (classMass (freeShape i1) d) (d, x, y) +
      (βS 0 * classMass (freeShape i1) d 0 + βS 1 * (classMass (freeShape i1) d 1 - x) +
        βS 2 * (classMass (freeShape i1) d 2 - y) + βS 3 * classMass (freeShape i1) d 3) +
      (payN T0 (rest 0) + payN T1 (rest 1) + payN T2 (rest 2)) ≤ L by omega
  have r0 : rest 0 ≤ top0 := by have := hrest 0; rw [tied.top0] at this; exact this
  have r1 : rest 1 ≤ top1 := by have := hrest 1; rw [tied.top1] at this; exact this
  have r2 : rest 2 ≤ top2 := by have := hrest 2; rw [tied.top2] at this; exact this
  have G := grid_sound hgrid (rest 0) r0 (rest 1) r1 (rest 2) r2
  obtain ⟨w0, w1, w2, w3⟩ := introWeight_rows (freeShape i1) d
  simp only [tied.B, tied.J, tied.U] at w0 w1 w2 w3
  have d0 : d 0 + rest 0 ≤ g.c0 := by have := sum 0; have := htot 0; rw [tied.c0] at this; omega
  have d1 : d 1 + rest 1 ≤ g.c1 := by have := sum 1; have := htot 1; rw [tied.c1] at this; omega
  have d2 : d 2 + rest 2 ≤ g.c2 := by have := sum 2; have := htot 2; rw [tied.c2] at this; omega
  have b0 : (d 0 : ℚ) ≤ (g.c0 : ℚ) - rest 0 := by
    have := (Nat.cast_le (α := ℚ)).mpr d0; push_cast at this; linarith
  have b1 : (d 1 : ℚ) ≤ (g.c1 : ℚ) - rest 1 := by
    have := (Nat.cast_le (α := ℚ)).mpr d1; push_cast at this; linarith
  have b2 : (d 2 : ℚ) ≤ (g.c2 : ℚ) - rest 2 := by
    have := (Nat.cast_le (α := ℚ)).mpr d2; push_cast at this; linarith
  have hx' : x ≤ g.U * d 1 + g.J * d 2 := by rw [← w1, ← classMass_eq]; exact hx
  have hy' : y ≤ g.U * d 0 + g.B * d 2 := by rw [← w2, ← classMass_eq]; exact hy
  have U0 : (0 : ℚ) ≤ (g.U : ℚ) := Nat.cast_nonneg _
  have J0 : (0 : ℚ) ≤ (g.J : ℚ) := Nat.cast_nonneg _
  have B0 : (0 : ℚ) ≤ (g.B : ℚ) := Nat.cast_nonneg _
  have BJ : (0 : ℚ) ≤ (g.B : ℚ) - g.J := sub_nonneg.2 (by exact_mod_cast hJB)
  have xq : (x : ℚ) ≤ (g.U : ℚ) * d 1 + g.J * d 2 := by exact_mod_cast hx'
  have yq : (y : ℚ) ≤ (g.U : ℚ) * d 0 + g.B * d 2 := by exact_mod_cast hy'
  have mX : (g.U : ℚ) * d 1 + g.J * d 2 ≤ (g.U : ℚ) * ((g.c1 : ℚ) - rest 1) + g.J * ((g.c2 : ℚ) - rest 2) :=
    add_le_add (mul_le_mul_of_nonneg_left b1 U0) (mul_le_mul_of_nonneg_left b2 J0)
  have mY : (g.U : ℚ) * d 0 + g.B * d 2 ≤ (g.U : ℚ) * ((g.c0 : ℚ) - rest 0) + g.B * ((g.c2 : ℚ) - rest 2) :=
    add_le_add (mul_le_mul_of_nonneg_left b0 U0) (mul_le_mul_of_nonneg_left b2 B0)
  have m0 : (g.J : ℚ) * d 0 + ((g.B : ℚ) - g.J) * d 1 ≤
      (g.J : ℚ) * ((g.c0 : ℚ) - rest 0) + ((g.B : ℚ) - g.J) * ((g.c1 : ℚ) - rest 1) :=
    add_le_add (mul_le_mul_of_nonneg_left b0 J0) (mul_le_mul_of_nonneg_left b1 BJ)
  have m3 : (g.U : ℚ) * d 2 ≤ (g.U : ℚ) * ((g.c2 : ℚ) - rest 2) := mul_le_mul_of_nonneg_left b2 U0
  have T := G x y (Nat.cast_nonneg x) (by simp only [Grid.Xq, par, gridGD]; linarith) (Nat.cast_nonneg y)
    (by simp only [Grid.Yq, par, gridGD]; linarith)
  have fee : ((feeOf (d, x, y) : ℕ) : ℚ) ≤ rank lamQ muQ x y := by
    rw [← lam_eq, ← mu_eq]; exact fixed_le_rank_near x y xy
  have goalQ : ((costOf β (classMass (freeShape i1) d) (d, x, y) +
      (βS 0 * classMass (freeShape i1) d 0 + βS 1 * (classMass (freeShape i1) d 1 - x) +
        βS 2 * (classMass (freeShape i1) d 2 - y) + βS 3 * classMass (freeShape i1) d 3) +
      (payN T0 (rest 0) + payN T1 (rest 1) + payN T2 (rest 2)) : ℕ) : ℚ) ≤ (L : ℚ) := by
    unfold costOf
    dsimp only
    rw [classMass_eq, classMass_eq, classMass_eq, classMass_eq, w0, w1, w2, w3,
      ← tied.β0, ← tied.β1, ← tied.β2, ← tied.β3]
    push_cast [Nat.cast_sub hx', Nat.cast_sub hy', Nat.cast_sub hJB]
    simp only [Grid.F, Grid.aff, Grid.Xq, Grid.Yq, par, gridGD] at T
    push_cast at T
    have s0 : (0 : ℚ) ≤ (g.β0 : ℚ) + (βS 0 : ℚ) := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have s1 : (0 : ℚ) ≤ (g.β1 : ℚ) + (βS 1 : ℚ) := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have s2 : (0 : ℚ) ≤ (g.β2 : ℚ) + (βS 2 : ℚ) := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have s3 : (0 : ℚ) ≤ (g.β3 : ℚ) + (βS 3 : ℚ) := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have n0 := mul_le_mul_of_nonneg_left m0 s0
    have n1 := mul_le_mul_of_nonneg_left mX s1
    have n2 := mul_le_mul_of_nonneg_left mY s2
    have n3 := mul_le_mul_of_nonneg_left m3 s3
    linarith
  exact_mod_cast goalQ

/-- **Certificate ⇒ degree-split loss cell.**  `θ`, `αN`, `β`: affine majorant of the base bill;
`θS`, `αSN`, `βS`: of the surcharge bill; the grid certificate bounds the first class at slopes `β + βS`,
the tail bill the later classes at slopes `β`. -/
theorem degreePointwise_of_grid (prof : Profile) (t : Tier) (tabB tabS : ℕ → Mass)
    (htabB : ∀ i ≤ 25, ∀ k : Fin 4, running (t.base prof).chargedWeight i k = tabB i k)
    (htabS : ∀ i ≤ 25, ∀ k : Fin 4, running (surcharge prof t) i k = tabS i k)
    (θ θS : Fin 4 → ℚ) (β βS : Fin 4 → ℕ) (αN αSN seedN newLoss L : ℕ)
    {i1 : Fin 25} {is : List (Fin 25)} {g : GD}
    {T0 T1 T2 : List (ℕ × ℕ)} {top0 top1 top2 Kc : ℕ} {bps0 bps2 : List ℕ}
    (hA : billA prof tabB θ ≤ αN) (hB : ∀ k, billB prof tabB θ k ≤ β k)
    (hAS : billA prof tabS θS ≤ αSN) (hBS : ∀ k, billB prof tabS θS k ≤ βS k)
    (hseed : prof.seedLimit ≤ seedN)
    (tied : Tied (prof.movingShape 0) β i1 is g T0 T1 T2 top0 top1 top2 Kc)
    (hgrid : gridOK (gridGD g βS L) T0 T1 T2 top0 top1 top2 bps0 bps2 = true)
    (hfin : αN + αSN + L + Kc + seedN ≤ newLoss) : DegreePointwise prof t i1 newLoss := by
  intro total cl htot hcell
  unfold C15.cellLoss
  apply round_le_nat
  generalize htotv : classTotal (prof.movingShape 0) introIndices cl = tot
  have hbill := bill_le_gen prof (t.base prof).chargedWeight tabB htabB θ
    (capsAfter prof tot (exitX cl) (exitY cl))
    (rvec tot (exitX cl) (exitY cl)) (fun i k => caps_le prof tot (exitX cl) (exitY cl) i k)
  have hbillS := bill_le_gen prof (surcharge prof t) tabS htabS θS (capsA prof i1 cl)
    (fun k => ((headMass i1 cl k - headExit cl k : ℕ) : ℚ))
    (fun i k => ⟨min_le_left _ _, min_le_right _ _⟩)
  have hg : gSum β tot cl + headSur βS i1 cl ≤ L + Kc := by
    rw [← htotv]
    refine (Nat.add_le_add_right (gSum_le_costSum (β := β) hcell) _).trans ?_
    have hcell' := hcell
    rw [tied.intro] at hcell' ⊢
    exact top_bound2 tied hgrid htot hcell'
  have hgq := (Nat.cast_le (α := ℚ)).mpr hg
  unfold gSum headSur at hgq
  push_cast at hgq
  have r0 : rvec tot (exitX cl) (exitY cl) 0 = (tot 0 : ℚ) := rfl
  have r1 : rvec tot (exitX cl) (exitY cl) 1 = ((tot 1 - exitX cl : ℕ) : ℚ) := rfl
  have r2 : rvec tot (exitX cl) (exitY cl) 2 = ((tot 2 - exitY cl : ℕ) : ℚ) := rfl
  have r3 : rvec tot (exitX cl) (exitY cl) 3 = (tot 3 : ℚ) := rfl
  rw [r0, r1, r2, r3] at hbill
  have k0 := mul_le_mul_of_nonneg_right (hB 0) (Nat.cast_nonneg (α := ℚ) (tot 0))
  have k1 := mul_le_mul_of_nonneg_right (hB 1) (Nat.cast_nonneg (α := ℚ) (tot 1 - exitX cl))
  have k2 := mul_le_mul_of_nonneg_right (hB 2) (Nat.cast_nonneg (α := ℚ) (tot 2 - exitY cl))
  have k3 := mul_le_mul_of_nonneg_right (hB 3) (Nat.cast_nonneg (α := ℚ) (tot 3))
  have j0 := mul_le_mul_of_nonneg_right (hBS 0)
    (Nat.cast_nonneg (α := ℚ) (headMass i1 cl 0 - headExit cl 0))
  have j1 := mul_le_mul_of_nonneg_right (hBS 1)
    (Nat.cast_nonneg (α := ℚ) (headMass i1 cl 1 - headExit cl 1))
  have j2 := mul_le_mul_of_nonneg_right (hBS 2)
    (Nat.cast_nonneg (α := ℚ) (headMass i1 cl 2 - headExit cl 2))
  have j3 := mul_le_mul_of_nonneg_right (hBS 3)
    (Nat.cast_nonneg (α := ℚ) (headMass i1 cl 3 - headExit cl 3))
  have hf := (Nat.cast_le (α := ℚ)).mpr hfin
  push_cast at hf
  linarith

end

end C15

end Band78A1
