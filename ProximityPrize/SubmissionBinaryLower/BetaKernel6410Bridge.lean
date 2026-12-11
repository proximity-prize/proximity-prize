import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
import ProximityPrize.SubmissionBinaryLower.BetaMarked6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegular6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularPhysical
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioClosure6407
import ProximityPrize.SubmissionBinaryLower.H16Total6410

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

namespace ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407NativeLabelAssembly B6407GradedShear
open B6407MixedTotal (regular three)
open B6407HybridP64 (linePow)
open B6401FactorBound (G_val)
open P64LineOrder P64Caps.Weighted
open B6407BetaMarked (finiteOnes)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem reserved_room {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    2097152*(106*q)+priceBudget q ≤ 5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  simp only [priceBudget]
  omega

private theorem card_regular {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    (regular f).card ≤ 2097152 :=
  (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)

theorem payment_of_native_surplus {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 15000)
    (nFinite : (finiteOnes f marks).card ≤ 90001)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 22000)
    (surplus : NativeSurplus f den marks) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) := by
  classical
  let H := mixed q f.F
  have ht : H ≤ 106*q := by have := window.height; omega
  have hT : H ≤ auxSeed q := ht.trans (Nat.mul_le_mul_right q (by decide))
  have wf : wY-1 ≤ f.WF := (by decide : wY-1 ≤ 5242874).trans window.lower
  obtain ⟨Q,E,qn,qd,loss,zcap,weight,order,root⟩ := model_capture f den red
    slopeCap ordinateCap (auxSeed q) H (by decide) hT (by decide) le_rfl wf surplus
  have qw : weightedSupportDegree Q wY ≤ priceWeight := cleaned_weight hi n3 nFinite weight
  have zc (j a : ℕ) : ((Q.coeff j).coeff a).natDegree ≤ priceSeed q :=
    (zcap j a).trans (height_budget q H ht)
  have van (z : K) (hz : z∈S) (he : z∉E) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree ≤ wY := d.message ▸ d.D.hPdeg
    have onF : evalContact (evalZContact f.F z) (P z)=0 := by
      rw [←d.message,←d.contact]
      unfold B6407Table4Common.KerD45Data.F
      exact d.D.hFvan
    have fit (i : I) : i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow,←d.fitSet,d.fullFits,d.message,d.received]
    have many : 1482028 ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
    exact root z he (P z) (Az z) pd onF fit (fit_load (marks:=marks) d many)
  have deficit (z : K) (hz : z∈S) :
      (weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        2*(base:ℤ)*((Az z).card-(B6407HybridP64.A:ℤ)) ≤ priceGap := by
    obtain ⟨d⟩ := native z hz
    have ch : G_val f.WF f.k (Az z)=(f.WF:ℤ)-1048574-∑ i∈Az z,(2*(f.k i:ℤ)-1) :=
      B6407BetaMarked.charge_identity d cap
    have forced : three f ⊆ Az z := all_three_fits d
    simpa only [B6407HybridP64.A, Nat.cast_ofNat] using cleaned_deficit _ f.WF _ _ _ _ _ _ _ _
      weight wf nFinite (gap z hz) ch
      (order_sum (marks:=marks) forced cap
        (fun i => lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) order)
  have ticket : SliceTicket u₀ u₁ q (S\E) P Az (priceBudget q) :=
    SliceTicket.lineOrder Q base priceDegree (priceSeed q) priceWeight priceGap (priceWitness q)
      (priced_check q hq) qn qd zc qw
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => deficit z (Finset.mem_sdiff.mp hz).1)
  refine ⟨E,1,fun _ => S\E,fun _ => priceBudget q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases zz : z∈E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
  · rw [Fin.sum_univ_one]
    exact (Nat.add_le_add_right (loss.trans (Nat.mul_le_mul (card_regular f) ht)) _).trans (reserved_room f)

theorem payment_or_affine_failure {u₀ u₁ : I→K} {q : ℕ} {marks : Bool} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 15000)
    (nFinite : (finiteOnes f marks).card ≤ 90001)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 22000) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      ¬AffinePassFor f den.natDegree marks := by
  by_cases pass : AffinePassFor f den.natDegree marks
  · have ht : mixed q f.F ≤ 106*q := by have := window.height; omega
    exact Or.inl (payment_of_native_surplus hq f window den red cap hi n3 nFinite S P Az native gap
      (surplus_of_affine hq f window.lower ht cap den red pass))
  · exact Or.inr pass

end ProximityPrize.SubmissionBinaryLower.B6410BetaMarked.Long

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
    allMatch BetaKernel.pureRegular.rows baseRows [12, 20] id = true := by
  decide +kernel

private theorem totalFail_of_encoded {x : ℕ→ℚ} (hx : x 0 = 1) {WF n₀ n₁ n₃ E : ℤ}
    (hWF : 0 ≤ WF) (h0 : 0 ≤ n₀) (h1 : 0 ≤ n₁) (h3 : 0 ≤ n₃) (hE : 0 ≤ E)
    (a : x 1=WF) (b : x 3=n₀) (c : x 4=n₁) (d : x 5=n₃) (e : x 6=E)
    (no : ¬B6410H16Total.EncodedPass WF n₀ n₁ n₃ E) : TotalFail6410 x := by
  have h2520 := (B6410H16Total.conservative_of_not_encodedPass hWF h0 h1 h3 hE no).2.1
  unfold B6410H16Total.row_u2520 at h2520
  have hq : ((-5516007071693 + 1000000 * WF + 2732539 * n₀ + 1366210 * n₁ - 982379 * n₃ + 1 * E : ℤ) : ℚ) ≤ 0 := by
    exact_mod_cast h2520
  push_cast at hq
  simp only [TotalFail6410, Row.Holds, totRow2520, eval, List.map, List.sum, hx, a, b, c, d, e]
  norm_num
  linarith only [hq]

private theorem shearFail_of_long (q : ℕ) (hq : q = 1 ∨ q = 2) {x : ℕ → ℚ} (hx : x 0 = 1)
    {t n₀ n₁ n₃ E tau : ℤ}
    (ht : x 8 = t) (hn0 : x 3 = n₀) (hn1 : x 4 = n₁) (hn3 : x 5 = n₃)
    (hE : x 6 = E) (htau : x 2 = tau)
    (hn00 : 0 ≤ n₀) (hn10 : 0 ≤ n₁) (hn30 : 0 ≤ n₃) (hE0 : 0 ≤ E) (htau0 : 0 ≤ tau)
    (hfail : ¬B6410BetaMarked.Long.AffinePass q t n₀ n₁ n₃ E 0 tau) :
    ShearFail6410 x := by
  rcases B6410BetaMarked.Long.conservative_of_failure_general q hq
      hn00 hn10 hn30 hE0 htau0 hfail with hS | hC | hSh
  · left
    unfold B6410BetaMarked.Long.affineWeight at hS
    have hZ : 930342225 - 2700 * tau - 2100 * n₀ - 2100 * n₁ - 2100 * E ≤ 0 := by linarith only [hS]
    have hq' : ((930342225 - 2700 * tau - 2100 * n₀ - 2100 * n₁ - 2100 * E : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hZ
    push_cast at hq'
    simp only [Row.Holds, roomSRow, eval, List.map, List.sum, hx, hn0, hn1, hE, htau]
    norm_num; linarith only [hq']
  · right; left
    unfold B6410BetaMarked.Long.affineWeight at hC
    have hZ : 930342226 - 2699 * tau - 2100 * n₀ - 2100 * n₁ - 2100 * E - t ≤ 0 := by linarith only [hC]
    have hq' : ((930342226 - 2699 * tau - 2100 * n₀ - 2100 * n₁ - 2100 * E - t : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hZ
    push_cast at hq'
    simp only [Row.Holds, roomCRow, eval, List.map, List.sum, hx, ht, hn0, hn1, hE, htau]
    norm_num; linarith only [hq']
  · right; right
    have hq' : ((-249874870576 + 1000000 * t + 2045883 * n₀ + 1022724 * n₁ - 1078414 * n₃ + 5 * E - 148552 * tau : ℤ) : ℚ) ≤ 0 := by
      exact_mod_cast hSh
    push_cast at hq'
    simp only [Row.Holds, shearRow, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, htau]
    norm_num; linarith only [hq']

private theorem unmarked_alphabet_charge_6410 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (window : ResidualWindow f) :
    B6407H16Total.nativeExceptional d.D + 3 * d.D.n3 ≤ 45000 := by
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
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 22000)
    {z : K} (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (d.D.gj 2)).natDegree = den.natDegree)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) (bn : d.D.gj 1 ≠ 0)
    (pure : rationalDerivative (nativeBetaCoefficient d.D) = 0)
    (totalUnpaid : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) :
    FamilyPayment u₀ u₁ seed S P Az (5000000000000000000*seed-500000000*seed-escapeReserve seed-denominatorReserve seed) := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  have hi : f.WF ≤ 5540540 := d.weight ▸ low.degreeHi
  have n3 : (three f).card ≤ 15000 := by
    change count f.k 3 ≤ 15000
    rw [← (same_counts d cap).2.2.2]
    exact low.n3Cap
  have nF : (B6407BetaMarked.finiteOnes f false).card ≤ 90001 := by
    simp [B6407BetaMarked.finiteOnes]
  rcases B6410BetaMarked.Long.payment_or_affine_failure (marks:=false) hq f window den red
      cap hi n3 nF S P Az native gap with paid | shearUnpaid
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
      totalFail_of_encoded hx (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c)
        (by exact_mod_cast e) (by exact_mod_cast exc) totalUnpaid
    obtain ⟨n₀,n₁,_,n₃⟩ := same_counts d cap
    have excEq := B6407H16Total.exceptional_eq_native d
    have hfail : ¬B6410BetaMarked.Long.AffinePass seed ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
        (count f.k 3) (B6407H16Total.exceptionalCount f) 0 den.natDegree := by
      intro hp
      apply shearUnpaid
      unfold B6410BetaMarked.Long.AffinePassFor
      have hcard0 : ((B6407BetaMarked.finiteOnes f false).card : ℤ) = 0 := by
        simp [B6407BetaMarked.finiteOnes]
      rw [hcard0]
      exact hp
    have hcharge : B6407H16Total.nativeExceptional d.D + 3 * d.D.n3 ≤ 45000 :=
      unmarked_alphabet_charge_6410 d low window
    have hcommon := physical_common_rows d low gates derivativeGate s data p0 m21 bn qn p2 q2 r2
    have hbase : Satisfies baseRows x := by
      intro i hi
      by_cases h12 : i = 12
      · subst h12
        have gapI := low.gapHi
        rw [gap_native] at gapI
        have gapQ : (d.D.W_F : ℚ) - 1048574 - ((d.D.a1 + 3 * d.D.a2 + 5 * d.D.a3 : ℕ) : ℚ) + (d.D.a0 : ℚ) ≤ 21999 := by
          exact_mod_cast gapI
        have cb := coordinatesB s kd
        dsimp only at cb
        rcases cb with ⟨_,_,_,_,_,c5,c6,c7,c8,_⟩
        have x19 : x 19 = pointB s kd 5 := withTableB_coord s kd _ 5
        have x20 : x 20 = pointB s kd 6 := withTableB_coord s kd _ 6
        have x21 : x 21 = pointB s kd 7 := withTableB_coord s kd _ 7
        have x22 : x 22 = pointB s kd 8 := withTableB_coord s kd _ 8
        change ((([(0, (-1070573 : ℤ)), (1, 1), (19, 2097152), (20, -2097152), (21, -6291456), (22, -10485760)] : LinearForm).map fun (i, c) => (c : ℚ) * x i).sum) ≤ 0
        simp only [List.map, List.sum_cons, List.sum_nil, hx, a, x19, x20, x21, x22, c5, c6, c7, c8]
        norm_num [B6401Params.N]
        push_cast at gapQ
        linarith only [gapQ]
      · by_cases h20 : i = 20
        · subst h20
          have hq20 : (B6407H16Total.nativeExceptional d.D : ℚ) + 3 * (d.D.n3 : ℚ) ≤ 45000 := by
            exact_mod_cast hcharge
          change ((([(0, (-45000 : ℤ)), (5, 3), (6, 1)] : LinearForm).map fun (i, c) => (c : ℚ) * x i).sum) ≤ 0
          simp only [List.map, List.sum_cons, List.sum_nil, hx, e, exc]
          push_cast
          linarith only [hq20]
        · have hns : ([12, 20] : List ℕ).contains i = false := by
            simp [h12, h20]
          exact BetaKernel6410Bridge.holds_of_allMatch BetaKernel.pureRegular.rows baseRows [12, 20] id match_base i hi hns (hcommon i hi h12 h20)
    have hshear := shearFail_of_long seed hq hx (by push_cast; exact t) (by rw [← n₀]; exact_mod_cast b)
      (by rw [← n₁]; exact_mod_cast c) (by rw [← n₃]; exact_mod_cast e) (by rw [excEq]; exact_mod_cast exc)
      (by exact_mod_cast tx) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) hfail
    exact (infeasible x hx hbase totalNew hshear).elim

theorem pure_regular_payment_or_flat_beta_6410 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f)
    (gate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6410 : f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 433453)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 22000)
    {z : K} (n : NativeAt f z (P z) (Az z)) (low : LowRepresentative n)
    (s : KerD45Syzygy n.D) (zero : s.P0 = 0) (middle : n.D.gj 1 ≠ 0)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (stable : (denominator (n.D.gj 2)).natDegree = den.natDegree)
    (unpaid : ¬B6410H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3 (B6407H16Total.nativeExceptional n.D)) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      ∃ p Q r : K[X], Q ≠ 0 ∧ p^2 = (n.D.gj 2*n.D.gj 0).derivative ∧
        Q^2 = (n.D.gj 2*n.D.gj 1).derivative ∧ r^2 = (n.D.gj 1*n.D.gj 0).derivative ∧
        Nonempty (NativeFlatBetaData s p Q r) := by
  obtain ⟨p,Q,r,qn,p2,q2,r2,square | flat⟩ :=
    low_representative_square_or_flat_beta n low geometry plane6410 s zero middle
  · obtain ⟨u,hu⟩ := square
    have derivative : rationalDerivative (nativeBetaCoefficient n.D) = 0 :=
      hu ▸ rationalDerivative_square u
    exact Or.inl (pure_regular_payment_6410 hq f window geometry gate S P Az native gap n low den red stable s zero middle derivative unpaid)
  · exact Or.inr ⟨p,Q,r,qn,p2,q2,r2,flat⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular
