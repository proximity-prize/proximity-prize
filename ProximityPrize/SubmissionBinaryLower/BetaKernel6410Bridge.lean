import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
import ProximityPrize.SubmissionBinaryLower.MarkedThirdFamilyB6413
import ProximityPrize.SubmissionBinaryLower.MarkedThirdFamily6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegular6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularPhysical
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioClosure6407

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410Bridge

open BetaKernel BetaKernel6410

/-- Convert a binary-trie `BetaKernel.Form` into a sparse `BetaKernel6410.LinearForm`. -/
def formToSparseAt (a b : ℕ) : BetaKernel.Form → BetaKernel6410.LinearForm
  | .zero => []
  | .node c l r =>
    let here := if c = 0 then [] else [(b, c)]
    here ++ formToSparseAt (2 * a) (a + b) l ++ formToSparseAt (2 * a) (2 * a + b) r

def formToSparse (f : BetaKernel.Form) : BetaKernel6410.LinearForm :=
  formToSparseAt 1 0 f

private theorem eval_formToSparseAt (x : ℕ → ℚ) (a b : ℕ) (f : BetaKernel.Form) :
    BetaKernel6410.eval x (formToSparseAt a b f) = f.eval (fun i => x (a * i + b)) := by
  induction f generalizing a b with
  | zero => simp [formToSparseAt, BetaKernel6410.eval, BetaKernel.Form.eval]
  | node c l r ihl ihr =>
    simp only [formToSparseAt, BetaKernel6410.eval_append, BetaKernel.Form.eval, mul_zero, zero_add]
    have hhere : BetaKernel6410.eval x (if c = 0 then [] else [(b, c)]) = (c : ℚ) * x b := by
      split_ifs with hc
      · simp [hc, BetaKernel6410.eval]
      · simp [BetaKernel6410.eval]
    have hl : (fun i => x (2 * a * i + (a + b))) = (fun i => x (a * (2 * i + 1) + b)) := by
      funext i; congr 1; ring
    have hr : (fun i => x (2 * a * i + (2 * a + b))) = (fun i => x (a * (2 * i + 2) + b)) := by
      funext i; congr 1; ring
    rw [hhere, ihl, ihr, hl, hr]

theorem eval_formToSparse (x : ℕ → ℚ) (f : BetaKernel.Form) :
    BetaKernel6410.eval x (formToSparse f) = f.eval x := by
  simpa [formToSparse] using eval_formToSparseAt x 1 0 f

def sameRow (r7 : BetaKernel.Row) (r10 : BetaKernel6410.Row) : Bool :=
  let relOk := match r7.relation with
    | .eq => r10.equality == true
    | .le => r10.equality == false
    | .lt => r10.equality == false
  relOk && (BetaKernel6410.normalize (formToSparse r7.form) == BetaKernel6410.normalize r10.form)

theorem holds_of_sameRow {x : ℕ → ℚ} {r7 : BetaKernel.Row} {r10 : BetaKernel6410.Row}
    (hcheck : sameRow r7 r10 = true) (h7 : r7.Holds x) : r10.Holds x := by
  unfold sameRow at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨hrel, hnorm⟩ := hcheck
  have heval : BetaKernel6410.eval x r10.form = r7.form.eval x := by
    rw [← BetaKernel6410.eval_normalize x r10.form, ← hnorm,
      BetaKernel6410.eval_normalize, eval_formToSparse]
  rcases r7 with ⟨f7, rel7⟩
  unfold BetaKernel6410.Row.Holds
  cases rel7 with
  | eq =>
    simp only [beq_iff_eq] at hrel
    rw [hrel, if_pos rfl, heval]
    exact h7
  | le =>
    simp only [beq_iff_eq] at hrel
    rw [hrel, if_neg (by decide), heval]
    exact h7
  | lt =>
    simp only [beq_iff_eq] at hrel
    rw [hrel, if_neg (by decide), heval]
    exact le_of_lt h7

/-- Small-array checker (used for tiny tables like PureRegular). -/
def allMatch (rows7 : Array BetaKernel.Row) (rows10 : Array BetaKernel6410.Row)
    (skip : List ℕ) (mapIdx : ℕ → ℕ) : Bool :=
  (List.range rows10.size).all fun i =>
    skip.contains i || sameRow (BetaKernel.sourceRow rows7 (mapIdx i)) (rows10[i]?.getD default)

theorem holds_of_allMatch {x : ℕ → ℚ}
    (rows7 : Array BetaKernel.Row) (rows10 : Array BetaKernel6410.Row)
    (skip : List ℕ) (mapIdx : ℕ → ℕ)
    (hcheck : allMatch rows7 rows10 skip mapIdx = true)
    (i : ℕ) (hi : i < rows10.size) (hns : skip.contains i = false)
    (h7 : (BetaKernel.sourceRow rows7 (mapIdx i)).Holds x) :
    rows10[i].Holds x := by
  unfold allMatch at hcheck
  have hmem : i ∈ List.range rows10.size := List.mem_range.mpr hi
  have hall := List.all_eq_true.mp hcheck i hmem
  rw [hns, Bool.false_or] at hall
  have hget : rows10[i]?.getD default = rows10[i] := by simp [hi]
  rw [hget] at hall
  exact holds_of_sameRow hall h7

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410Bridge

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407NativeLabelAssembly B6407NativePlace
open B6407Table4Common B6407Table4K B6407GradedShear B6407ScaledShearPullback
open B6407GateOrdinary (count same_counts)
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open BetaKernel6410Bridge BetaKernel6410
open BetaKernel.Table BetaKernel.Table.pureRegular
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem match_base :
    allMatch BetaKernel.pureRegular.rows baseRows [20] id = true := by
  decide +kernel

private theorem totalFail_of_encoded {x : ℕ→ℚ} (hx : x 0 = 1) {WF n₀ n₁ n₃ E : ℤ}
    (a : x 1=WF) (b : x 3=n₀) (c : x 4=n₁) (d : x 5=n₃) (e : x 6=E)
    (no : ¬B6407H16Total.EncodedPass WF n₀ n₁ n₃ E) : TotalFail6410 x := by
  by_contra bad
  apply no
  unfold TotalFail6410 at bad
  push Not at bad
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := bad
  simp only [Row.Holds, totRow0, totRow1, totRow2, totRow3, totRow4, totRow5,
    eval, List.map, List.sum_cons, List.sum_nil, hx, a, b, c, d, e] at h0 h1 h2 h3 h4 h5
  refine ⟨?_,?_,?_⟩
  · have hq1 : (0:ℚ) ≤ ((206115319 - 160 * (n₀ + n₁ + E) + 1940 * n₃ : ℤ) : ℚ) := by
      push_cast; norm_num at h0; linarith only [h0]
    exact_mod_cast hq1
  · have hq2 : (0:ℚ) ≤ ((211358194 - WF - 160 * (n₀ + n₁ + E) + 1940 * n₃ : ℤ) : ℚ) := by
      push_cast; norm_num at h1; linarith only [h1]
    exact_mod_cast hq2
  · intro q hq upper
    have hp : (0:ℚ) < (B6407H16Total.encodedMargin q upper WF n₀ n₁ n₃ E : ℚ) := by
      rcases hq with rfl|rfl <;> cases upper <;>
        norm_num [B6407H16Total.encodedMargin] at h2 h3 h4 h5 ⊢ <;> push_cast <;>
        linarith only [h2, h3, h4, h5]
    exact_mod_cast hp

private theorem shearFail_of_long_B (q : ℕ) (hq : q = 1 ∨ q = 2) {x : ℕ → ℚ} (hx : x 0 = 1)
    {t n₀ n₁ n₃ E tau : ℤ}
    (ht : x 8 = t) (hn0 : x 3 = n₀) (hn1 : x 4 = n₁) (hn3 : x 5 = n₃)
    (hE : x 6 = E) (htau : x 2 = tau)
    (hn00 : 0 ≤ n₀) (hn10 : 0 ≤ n₁) (hn30 : 0 ≤ n₃) (hE0 : 0 ≤ E) (htau0 : 0 ≤ tau)
    (hfail : ¬B6413ThirdMarkedB.Long.AffinePass q t n₀ n₁ n₃ E 0 tau) :
    roomSBRow.Holds x ∨ roomCBRow.Holds x ∨ shearBRow.Holds x := by
  rw [B6413ThirdMarkedB.Long.affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · left
    unfold B6413ThirdMarkedB.Long.affineWeight at hS
    have hq' : (((718918669 - 2500 * tau - 1910 * n₀ - 1910 * n₁ + 190 * n₃ - 1910 * E : ℤ)) : ℚ) ≤ 0 := by
      exact_mod_cast (by omega : 718918669 - 2500 * tau - 1910 * n₀ - 1910 * n₁ + 190 * n₃ - 1910 * E ≤ 0)
    push_cast at hq'
    simp only [Row.Holds, roomSBRow, eval, List.map, List.sum_cons, List.sum_nil, hx, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']
  · right; left
    unfold B6413ThirdMarkedB.Long.affineWeight at hC
    have hq' : (((718918670 - 2499 * tau - 1910 * n₀ - 1910 * n₁ + 190 * n₃ - 1910 * E - t : ℤ)) : ℚ) ≤ 0 := by
      exact_mod_cast (by omega : 718918670 - 2499 * tau - 1910 * n₀ - 1910 * n₁ + 190 * n₃ - 1910 * E - t ≤ 0)
    push_cast at hq'
    simp only [Row.Holds, roomCBRow, eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']
  · right; right
    have hi := B6413ThirdMarkedB.Long.conservative_of_encodedCorner q hq 0 hn00 hn10 hn30 hE0 (le_refl 0) htau0 h0
    simp only [mul_zero, add_zero] at hi
    have hq' : ((-259657066676641+1000000000*t+2371248481*n₀+1185493356*n₁-1116153260*n₃+9252*E-84718726*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq'
    simp only [Row.Holds, shearBRow, eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']
  · right; right
    have hi := B6413ThirdMarkedB.Long.conservative_of_encodedCorner q hq 1 hn00 hn10 hn30 hE0 (le_refl 0) htau0 h1
    simp only [mul_zero, add_zero] at hi
    have hq' : ((-259657066676641+1000000000*t+2371248481*n₀+1185493356*n₁-1116153260*n₃+9252*E-84718726*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq'
    simp only [Row.Holds, shearBRow, eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']
  · right; right
    have hi := B6413ThirdMarkedB.Long.conservative_of_encodedCorner q hq 2 hn00 hn10 hn30 hE0 (le_refl 0) htau0 h2
    simp only [mul_zero, add_zero] at hi
    have hq' : ((-259657066676641+1000000000*t+2371248481*n₀+1185493356*n₁-1116153260*n₃+9252*E-84718726*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq'
    simp only [Row.Holds, shearBRow, eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']

private theorem shearFail_of_long_C (q : ℕ) (hq : q = 1 ∨ q = 2) {x : ℕ → ℚ} (hx : x 0 = 1)
    {t n₀ n₁ n₃ E tau : ℤ}
    (ht : x 8 = t) (hn0 : x 3 = n₀) (hn1 : x 4 = n₁) (hn3 : x 5 = n₃)
    (hE : x 6 = E) (htau : x 2 = tau)
    (hn00 : 0 ≤ n₀) (hn10 : 0 ≤ n₁) (hn30 : 0 ≤ n₃) (hE0 : 0 ≤ E) (htau0 : 0 ≤ tau)
    (hfail : ¬B6412ThirdMarked.Long.AffinePass q t n₀ n₁ n₃ E 0 tau) :
    roomSCRow.Holds x ∨ roomCCRow.Holds x ∨ shearCRow.Holds x := by
  rw [B6412ThirdMarked.Long.affine_failure q hq] at hfail
  rcases hfail with hS | hC | h0 | h1 | h2
  · left
    unfold B6412ThirdMarked.Long.affineWeight at hS
    have hq' : (((1043931800 - 3595 * tau - 2688 * n₀ - 2688 * n₁ - 2288 * n₃ - 2688 * E : ℤ)) : ℚ) ≤ 0 := by
      exact_mod_cast (by omega : 1043931800 - 3595 * tau - 2688 * n₀ - 2688 * n₁ - 2288 * n₃ - 2688 * E ≤ 0)
    push_cast at hq'
    simp only [Row.Holds, roomSCRow, eval, List.map, List.sum_cons, List.sum_nil, hx, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']
  · right; left
    unfold B6412ThirdMarked.Long.affineWeight at hC
    have hq' : (((1043931801 - 3594 * tau - 2688 * n₀ - 2688 * n₁ - 2288 * n₃ - 2688 * E - t : ℤ)) : ℚ) ≤ 0 := by
      exact_mod_cast (by omega : 1043931801 - 3594 * tau - 2688 * n₀ - 2688 * n₁ - 2288 * n₃ - 2688 * E - t ≤ 0)
    push_cast at hq'
    simp only [Row.Holds, roomCCRow, eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']
  · right; right
    have hi := B6412ThirdMarked.Long.conservative_of_encodedCorner q hq 0 hn00 hn10 hn30 hE0 htau0 h0
    simp only [mul_zero, add_zero] at hi
    have hq' : ((-249463889907722+1000000000*t+1825839460*n₀+907398856*n₁-922764991*n₃-10645491*E-194182745*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq'
    simp only [Row.Holds, shearCRow, eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']
  · right; right
    have hi := B6412ThirdMarked.Long.conservative_of_encodedCorner q hq 1 hn00 hn10 hn30 hE0 htau0 h1
    simp only [mul_zero, add_zero] at hi
    have hq' : ((-249463889907722+1000000000*t+1825839460*n₀+907398856*n₁-922764991*n₃-10645491*E-194182745*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq'
    simp only [Row.Holds, shearCRow, eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']
  · right; right
    have hi := B6412ThirdMarked.Long.conservative_of_encodedCorner q hq 2 hn00 hn10 hn30 hE0 htau0 h2
    simp only [mul_zero, add_zero] at hi
    have hq' : ((-249463889907722+1000000000*t+1825839460*n₀+907398856*n₁-922764991*n₃-10645491*E-194182745*tau : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hi
    push_cast at hq'
    simp only [Row.Holds, shearCRow, eval, List.map, List.sum_cons, List.sum_nil, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']

private theorem unmarked_alphabet_charge_6410 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (window : ResidualWindow f) :
    B6407H16Total.nativeExceptional d.D + 3 * d.D.n3 ≤ 75001 := by
  have e : B6407H16Total.nativeExceptional d.D = (B6407LabelAlphabet.exceptions f).card := by
    unfold B6407H16Total.nativeExceptional B6407LabelAlphabet.exceptions
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, d.orders, d.slopeFibre]
  have n : d.D.n3 = (B6407LabelAlphabet.forced f).card := by
    unfold KerD45Data.n3 B6407LabelAlphabet.forced
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← d.orders]
    have cap := low.orderCap i
    omega
  have take := window.charge
  unfold B6407LabelAlphabet.charge at take
  omega

private theorem scalar_coord {D : KerD45Data} (s : KerD45Syzygy D) (kd : KerD45KData s)
    (q : K[X]) (rootK : FractionRing K[X]) (n : ℕ) (left : n≠0) (right : n<14) :
    physical s kd q rootK n = pureSquare.physicalBase D q rootK ∅ n := by
  have nope : ¬ ∃ i : Fin 49, tableSlot i = n := by rintro ⟨i,h⟩; unfold tableSlot at h; omega
  simp only [physical, withTableB, overlay, ite_eq_right left, dite_eq_right nope]

theorem pure_regular_payment_6410 {u₀ u₁ : I→K} {seed : ℕ} (hq : seed=1 ∨ seed=2)
    (f : Model u₀ u₁ seed) (window : ResidualWindow f)
    (gates : B6407SmallGateOrdinary.Geometry f) (derivativeGate : B6407SmallGateOrdinary.DerivativeGate f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 20972)
    {z : K} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree = den.natDegree)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) (bn : d.D.gj 1 ≠ 0)
    (pure : rationalDerivative (nativeBetaCoefficient d.D) = 0)
    (totalUnpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) :
    FamilyPayment u₀ u₁ seed S P Az (5000000000000000000*seed-500000000*seed-escapeReserve seed-denominatorReserve seed) := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have hi : f.WF ≤ 5544494 := d.weight ▸ low.degreeHi
  have hcharge : B6407H16Total.nativeExceptional d.D + 3 * d.D.n3 ≤ 75001 :=
    unmarked_alphabet_charge_6410 d low window
  have n3 : (three f).card ≤ 25000 := by
    change count f.k 3 ≤ 25000
    rw [← (same_counts d cap).2.2.2]
    omega
  have nF : (B6407BetaMarked.finiteOnes f false).card ≤ 150004 := by
    simp [B6407BetaMarked.finiteOnes]
  rcases B6413ThirdMarkedB.Long.payment_or_affine_failure (marks:=false) hq f window den red
      cap hi n3 nF S P Az native gap with paid | shearUnpaidB
  · exact paid
  rcases B6412ThirdMarked.Long.payment_or_affine_failure (marks:=false) hq f window den red
      cap hi n3 nF S P Az native gap with paid | shearUnpaidC
  · exact paid
  · obtain ⟨p,q,r,data,qn,m21,p2,q2,r2,_,_⟩ := low_representative_pure_square_rows d low gates s p0 bn pure
    let kd := mkKerD45KData s p0 m21
    let x := physical s kd q data.rootK
    have hx : x 0 = 1 := overlay_zero tableSlot (pointB s kd) (pureSquare.physicalBase d.D q data.rootK ∅)
    have coord (n : ℕ) (a : n≠0) (b : n<14) :
        x n = pureSquare.physicalBase d.D q data.rootK ∅ n := scalar_coord _ _ _ _ _ a b
    have a : x 1 = (d.D.W_F : ℚ) := by rw [coord 1 (by decide) (by decide), pureSquare.physicalBase]
    have b : x 3 = (d.D.n0 : ℚ) := by rw [coord 3 (by decide) (by decide), pureSquare.physicalBase]
    have c : x 4 = (d.D.n1 : ℚ) := by rw [coord 4 (by decide) (by decide), pureSquare.physicalBase]
    have e : x 5 = (d.D.n3 : ℚ) := by rw [coord 5 (by decide) (by decide), pureSquare.physicalBase]
    have exc : x 6 = (B6407H16Total.nativeExceptional d.D : ℚ) := by
      rw [coord 6 (by decide) (by decide), pureSquare.physicalBase]
    have tx : x 2 = (den.natDegree : ℚ) := by rw [coord 2 (by decide) (by decide), pureSquare.physicalBase, stable]
    have t : x 8 = (f.WF : ℚ) - 5242874 := by rw [coord 8 (by decide) (by decide), pureSquare.physicalBase, d.weight]
    have totalNew : TotalFail6410 x :=
      totalFail_of_encoded hx (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c)
        (by exact_mod_cast e) (by exact_mod_cast exc) totalUnpaid
    obtain ⟨n₀,n₁,_,n₃⟩ := same_counts d cap
    have excEq := B6407H16Total.exceptional_eq_native d
    have hcard0 : ((B6407BetaMarked.finiteOnes f false).card : ℤ) = 0 := by
      simp [B6407BetaMarked.finiteOnes]
    have hfailB : ¬B6413ThirdMarkedB.Long.AffinePass seed ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
        (count f.k 3) (B6407H16Total.exceptionalCount f) 0 den.natDegree := by
      intro hp; apply shearUnpaidB; unfold B6413ThirdMarkedB.Long.AffinePassFor; rw [hcard0]; exact hp
    have hfailC : ¬B6412ThirdMarked.Long.AffinePass seed ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
        (count f.k 3) (B6407H16Total.exceptionalCount f) 0 den.natDegree := by
      intro hp; apply shearUnpaidC; unfold B6412ThirdMarked.Long.AffinePassFor; rw [hcard0]; exact hp
    have hcommon := physical_common_rows d low window gates derivativeGate s data p0 m21 bn qn p2 q2 r2
    have hbase : Satisfies baseRows x := by
      intro i hi
      by_cases h20 : i = 20
      · subst h20
        have hq20 : (B6407H16Total.nativeExceptional d.D : ℚ) + 3 * (d.D.n3 : ℚ) ≤ 75001 := by
          exact_mod_cast hcharge
        change ((([(0, (-75001 : ℤ)), (5, 3), (6, 1)] : LinearForm).map fun (i, c) => (c : ℚ) * x i).sum) ≤ 0
        simp only [List.map, List.sum_cons, List.sum_nil, hx, e, exc]
        push_cast
        linarith only [hq20]
      · have hns : ([20] : List ℕ).contains i = false := by
          simp [h20]
        exact BetaKernel6410Bridge.holds_of_allMatch BetaKernel.pureRegular.rows baseRows [20] id match_base i hi hns (hcommon i hi h20)
    have hshB := shearFail_of_long_B seed hq hx (by push_cast; exact t) (by rw [← n₀]; exact_mod_cast b)
      (by rw [← n₁]; exact_mod_cast c) (by rw [← n₃]; exact_mod_cast e) (by rw [excEq]; exact_mod_cast exc)
      (by exact_mod_cast tx) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hfailB
    have hshC := shearFail_of_long_C seed hq hx (by push_cast; exact t) (by rw [← n₀]; exact_mod_cast b)
      (by rw [← n₁]; exact_mod_cast c) (by rw [← n₃]; exact_mod_cast e) (by rw [excEq]; exact_mod_cast exc)
      (by exact_mod_cast tx) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hfailC
    have hshear : ShearFail6410 x := by
      rcases hshB with h | h | hB
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases hshC with h | h | hC
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hB, hC⟩)))
    exact (infeasible x hx hbase totalNew hshear).elim

theorem pure_regular_payment_or_flat_beta_6410 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f)
    (gate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 423870)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 20972)
    {z : K} (n : NativeAt f z (P z) (Az z)) (low : LowRepresentative n)
    (s : KerD45Syzygy n.D) (zero : s.P0 = 0) (middle : n.D.gj 1 ≠ 0)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (n.D.gj 2)).natDegree = den.natDegree)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3 (B6407H16Total.nativeExceptional n.D)) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      ∃ p Q r : K[X], Q ≠ 0 ∧ p^2 = (n.D.gj 2*n.D.gj 0).derivative ∧
        Q^2 = (n.D.gj 2*n.D.gj 1).derivative ∧ r^2 = (n.D.gj 1*n.D.gj 0).derivative ∧
        Nonempty (NativeFlatBetaData s p Q r) := by
  obtain ⟨p,Q,r,qn,p2,q2,r2,square | flat⟩ :=
    low_representative_square_or_flat_beta n low geometry (plane6410.trans (by decide)) s zero middle
  · obtain ⟨u,hu⟩ := square
    have derivative : rationalDerivative (nativeBetaCoefficient n.D) = 0 :=
      hu ▸ rationalDerivative_square u
    exact Or.inl (pure_regular_payment_6410 hq f window geometry gate S P Az native gap n low den red stable s zero middle derivative unpaid)
  · exact Or.inr ⟨p,Q,r,qn,p2,q2,r2,flat⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular
