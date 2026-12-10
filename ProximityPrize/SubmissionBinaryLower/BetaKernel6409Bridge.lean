import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6409
import ProximityPrize.SubmissionBinaryLower.BetaMarked6409
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegular6409
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularPhysical
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioClosure6407

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409Bridge

open BetaKernel BetaKernel6409

/-- Convert a binary-trie `BetaKernel.Form` into a sparse `BetaKernel6409.LinearForm`. -/
def formToSparseAt (a b : ℕ) : BetaKernel.Form → BetaKernel6409.LinearForm
  | .zero => []
  | .node c l r =>
    let here := if c = 0 then [] else [(b, c)]
    here ++ formToSparseAt (2 * a) (a + b) l ++ formToSparseAt (2 * a) (2 * a + b) r

def formToSparse (f : BetaKernel.Form) : BetaKernel6409.LinearForm :=
  formToSparseAt 1 0 f

private theorem eval_formToSparseAt (x : ℕ → ℚ) (a b : ℕ) (f : BetaKernel.Form) :
    BetaKernel6409.eval x (formToSparseAt a b f) = f.eval (fun i => x (a * i + b)) := by
  induction f generalizing a b with
  | zero => simp [formToSparseAt, BetaKernel6409.eval, BetaKernel.Form.eval]
  | node c l r ihl ihr =>
    simp only [formToSparseAt, BetaKernel6409.eval_append, BetaKernel.Form.eval, mul_zero, zero_add]
    have hhere : BetaKernel6409.eval x (if c = 0 then [] else [(b, c)]) = (c : ℚ) * x b := by
      split_ifs with hc
      · simp [hc, BetaKernel6409.eval]
      · simp [BetaKernel6409.eval]
    have hl : (fun i => x (2 * a * i + (a + b))) = (fun i => x (a * (2 * i + 1) + b)) := by
      funext i; congr 1; ring
    have hr : (fun i => x (2 * a * i + (2 * a + b))) = (fun i => x (a * (2 * i + 2) + b)) := by
      funext i; congr 1; ring
    rw [hhere, ihl, ihr, hl, hr]

theorem eval_formToSparse (x : ℕ → ℚ) (f : BetaKernel.Form) :
    BetaKernel6409.eval x (formToSparse f) = f.eval x := by
  simpa [formToSparse] using eval_formToSparseAt x 1 0 f

def sameRow (r7 : BetaKernel.Row) (r9 : BetaKernel6409.Row) : Bool :=
  let relOk := match r7.relation with
    | .eq => r9.equality == true
    | .le => r9.equality == false
    | .lt => r9.equality == false
  relOk && (BetaKernel6409.normalize (formToSparse r7.form) == BetaKernel6409.normalize r9.form)

theorem holds_of_sameRow {x : ℕ → ℚ} {r7 : BetaKernel.Row} {r9 : BetaKernel6409.Row}
    (hcheck : sameRow r7 r9 = true) (h7 : r7.Holds x) : r9.Holds x := by
  unfold sameRow at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨hrel, hnorm⟩ := hcheck
  have heval : BetaKernel6409.eval x r9.form = r7.form.eval x := by
    rw [← BetaKernel6409.eval_normalize x r9.form, ← hnorm,
      BetaKernel6409.eval_normalize, eval_formToSparse]
  rcases r7 with ⟨f7, rel7⟩
  unfold BetaKernel6409.Row.Holds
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

/-- Fast O(log n) structural-fuel insertion of `(n, c)` into a binary-trie `BetaKernel.Form`. -/
def formInsert : ℕ → ℕ → ℤ → BetaKernel.Form → BetaKernel.Form
  | 0, _, _, f => f
  | _ + 1, 0, c, .zero => .node c .zero .zero
  | _ + 1, 0, c, .node c0 l r => .node (c0 + c) l r
  | fuel + 1, n + 1, c, .zero =>
    if n % 2 == 0 then .node 0 (formInsert fuel (n / 2) c .zero) .zero
    else .node 0 .zero (formInsert fuel (n / 2) c .zero)
  | fuel + 1, n + 1, c, .node c0 l r =>
    if n % 2 == 0 then .node c0 (formInsert fuel (n / 2) c l) r
    else .node c0 l (formInsert fuel (n / 2) c r)

private theorem eval_formInsert (fuel : ℕ) (n : ℕ) (c : ℤ) (f : BetaKernel.Form) (x : ℕ → ℚ)
    (hfuel : n < 2 ^ fuel - 1) :
    (formInsert fuel n c f).eval x = (c : ℚ) * x n + f.eval x := by
  induction fuel generalizing n f x with
  | zero => simp at hfuel
  | succ fuel ih =>
    cases n with
    | zero =>
      cases f <;> simp [formInsert, BetaKernel.Form.eval] <;> ring
    | succ m =>
      have hm : m / 2 < 2 ^ fuel - 1 := by
        have hp : 1 ≤ 2 ^ fuel := Nat.one_le_two_pow
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      cases f with
      | zero =>
        simp only [formInsert]
        split_ifs with hmod
        · have heq : m = 2 * (m / 2) := by
            have : m % 2 = 0 := by simpa using hmod
            omega
          simp only [BetaKernel.Form.eval, Int.cast_zero, zero_mul, zero_add, add_zero]
          rw [ih (m / 2) .zero (fun i => x (2 * i + 1)) hm]
          simp only [BetaKernel.Form.eval, add_zero]
          congr 2; omega
        · have heq : m = 2 * (m / 2) + 1 := by
            have : m % 2 ≠ 0 := by simpa using hmod
            omega
          simp only [BetaKernel.Form.eval, Int.cast_zero, zero_mul, zero_add]
          rw [ih (m / 2) .zero (fun i => x (2 * i + 2)) hm]
          simp only [BetaKernel.Form.eval, add_zero]
          congr 2; omega
      | node c0 l r =>
        simp only [formInsert]
        split_ifs with hmod
        · have heq : m = 2 * (m / 2) := by
            have : m % 2 = 0 := by simpa using hmod
            omega
          simp only [BetaKernel.Form.eval]
          rw [ih (m / 2) l (fun i => x (2 * i + 1)) hm]
          have : 2 * (m / 2) + 1 = m + 1 := by omega
          rw [this]; ring
        · have heq : m = 2 * (m / 2) + 1 := by
            have : m % 2 ≠ 0 := by simpa using hmod
            omega
          simp only [BetaKernel.Form.eval]
          rw [ih (m / 2) r (fun i => x (2 * i + 2)) hm]
          have : 2 * (m / 2) + 2 = m + 1 := by omega
          rw [this]; ring

def sparseToForm : BetaKernel6409.LinearForm → BetaKernel.Form
  | [] => .zero
  | (i, c) :: rest => formInsert 12 i c (sparseToForm rest)

private theorem eval_sparseToForm (x : ℕ → ℚ) (f : BetaKernel6409.LinearForm)
    (hfit : f.all (fun (i, _) => decide (i < 4095)) = true) :
    (sparseToForm f).eval x = BetaKernel6409.eval x f := by
  induction f with
  | nil => simp [sparseToForm, BetaKernel.Form.eval, BetaKernel6409.eval]
  | cons a rest ih =>
    rcases a with ⟨i, c⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hfit
    change (formInsert 12 i c (sparseToForm rest)).eval x = (c : ℚ) * x i + BetaKernel6409.eval x rest
    rw [eval_formInsert 12 i c (sparseToForm rest) x (by omega), ih hfit.2]

def formEq : BetaKernel.Form → BetaKernel.Form → Bool
  | .zero, .zero => true
  | .node c1 l1 r1, .node c2 l2 r2 => (c1 == c2) && formEq l1 l2 && formEq r1 r2
  | _, _ => false

private theorem formEq_eq {f1 f2 : BetaKernel.Form} (h : formEq f1 f2 = true) : f1 = f2 := by
  induction f1 generalizing f2 with
  | zero => cases f2 <;> simp_all [formEq]
  | node c1 l1 r1 ihl ihr =>
    cases f2 with
    | zero => simp [formEq] at h
    | node c2 l2 r2 =>
      simp only [formEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, ihl h.1.2, ihr h.2]

def sameRowTree (r7 : BetaKernel.Row) (r9 : BetaKernel6409.Row) : Bool :=
  let relOk := match r7.relation with
    | .eq => r9.equality
    | .le => !r9.equality
    | .lt => !r9.equality
  relOk && r9.form.all (fun (i, _) => decide (i < 4095)) && formEq r7.form (sparseToForm r9.form)

theorem holds_of_sameRowTree {x : ℕ → ℚ} {r7 : BetaKernel.Row} {r9 : BetaKernel6409.Row}
    (hcheck : sameRowTree r7 r9 = true) (h7 : r7.Holds x) : r9.Holds x := by
  unfold sameRowTree at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hrel, hfit⟩, hfeq⟩ := hcheck
  have heval : BetaKernel6409.eval x r9.form = r7.form.eval x := by
    rw [formEq_eq hfeq, eval_sparseToForm x r9.form hfit]
  rcases r7 with ⟨f7, rel7⟩
  unfold BetaKernel6409.Row.Holds
  cases rel7 with
  | eq =>
    dsimp only at hrel
    rw [hrel, if_pos rfl, heval]
    exact h7
  | le =>
    have hf : r9.equality = false := by simpa using hrel
    rw [hf, if_neg (by decide), heval]
    exact h7
  | lt =>
    have hf : r9.equality = false := by simpa using hrel
    rw [hf, if_neg (by decide), heval]
    exact le_of_lt h7

/-- O(N) linear list checker comparing two aligned slices of rows in the Lean kernel. -/
def matchLists : ℕ → List BetaKernel.Row → List BetaKernel6409.Row → List ℕ → Bool
  | _, [], [], _ => true
  | i, r7 :: t7, r9 :: t9, skip =>
    (skip.contains i || sameRowTree r7 r9) && matchLists (i + 1) t7 t9 skip
  | _, _, _, _ => false

theorem holds_of_matchLists {x : ℕ → ℚ}
    (k : ℕ) (l7 : List BetaKernel.Row) (l9 : List BetaKernel6409.Row) (skip : List ℕ)
    (h : matchLists k l7 l9 skip = true)
    (j : ℕ) (hj : j < l9.length) (hns : skip.contains (k + j) = false)
    (h7 : (l7.getD j default).Holds x) :
    l9[j].Holds x := by
  induction l9 generalizing k l7 j with
  | nil => simp at hj
  | cons r9 t9 ih =>
    cases l7 with
    | nil => simp [matchLists] at h
    | cons r7 t7 =>
      simp only [matchLists, Bool.and_eq_true, Bool.or_eq_true] at h
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hns
        have hsr : sameRowTree r7 r9 = true := by
          rcases h.1 with hs | hs
          · rw [hns] at hs; cases hs
          · exact hs
        exact holds_of_sameRowTree hsr h7
      | succ j' =>
        have hj' : j' < t9.length := by simp at hj; omega
        have hns' : skip.contains ((k + 1) + j') = false := by
          rwa [show (k + 1) + j' = k + (j' + 1) by omega]
        exact ih (k + 1) t7 h.2 j' hj' hns' h7

theorem holds_of_matchSlice {x : ℕ → ℚ}
    (rows7 : Array BetaKernel.Row) (rows9 : Array BetaKernel6409.Row)
    (off7 off9 len : ℕ) (skip : List ℕ)
    (h : matchLists off9 ((rows7.toList.drop off7).take len) ((rows9.toList.drop off9).take len) skip = true)
    (i : ℕ) (hiLo : off9 ≤ i) (hiHi : i < off9 + len) (hi9 : i < rows9.size)
    (h7sz : off7 + (i - off9) < rows7.size)
    (hns : skip.contains i = false)
    (h7 : (BetaKernel.sourceRow rows7 (off7 + (i - off9))).Holds x) :
    rows9[i].Holds x := by
  let j := i - off9
  have hj_lt : j < ((rows9.toList.drop off9).take len).length := by
    simp [j]; omega
  have hns' : skip.contains (off9 + j) = false := by
    simpa [j, Nat.add_sub_cancel' hiLo] using hns
  have h7' : (((rows7.toList.drop off7).take len).getD j default).Holds x := by
    have hj7 : j < ((rows7.toList.drop off7).take len).length := by simp [j]; omega
    rw [List.getD_eq_getElem _ _ hj7, List.getElem_take, List.getElem_drop, Array.getElem_toList]
    simpa [BetaKernel.sourceRow, h7sz] using h7
  have hres := holds_of_matchLists off9 _ _ skip h j hj_lt hns' h7'
  rw [List.getElem_take, List.getElem_drop, Array.getElem_toList] at hres
  simpa [j, Nat.add_sub_cancel' hiLo] using hres

/-- Small-array checker (used for tiny tables like PureRegular). -/
def allMatch (rows7 : Array BetaKernel.Row) (rows9 : Array BetaKernel6409.Row)
    (skip : List ℕ) (mapIdx : ℕ → ℕ) : Bool :=
  (List.range rows9.size).all fun i =>
    skip.contains i || sameRow (BetaKernel.sourceRow rows7 (mapIdx i)) (rows9[i]?.getD default)

theorem holds_of_allMatch {x : ℕ → ℚ}
    (rows7 : Array BetaKernel.Row) (rows9 : Array BetaKernel6409.Row)
    (skip : List ℕ) (mapIdx : ℕ → ℕ)
    (hcheck : allMatch rows7 rows9 skip mapIdx = true)
    (i : ℕ) (hi : i < rows9.size) (hns : skip.contains i = false)
    (h7 : (BetaKernel.sourceRow rows7 (mapIdx i)).Holds x) :
    rows9[i].Holds x := by
  unfold allMatch at hcheck
  have hmem : i ∈ List.range rows9.size := List.mem_range.mpr hi
  have hall := List.all_eq_true.mp hcheck i hmem
  rw [hns, Bool.false_or] at hall
  have hget : rows9[i]?.getD default = rows9[i] := by simp [hi]
  rw [hget] at hall
  exact holds_of_sameRow hall h7

end ProximityPrize.SubmissionBinaryLower.BetaKernel6409Bridge

namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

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
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 12258)
    (nFinite : (finiteOnes f marks).card ≤ 73547)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 20972)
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
    have many : 1482188 ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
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
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 12258)
    (nFinite : (finiteOnes f marks).card ≤ 73547)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 20972) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      ¬AffinePassFor f den.natDegree marks := by
  by_cases pass : AffinePassFor f den.natDegree marks
  · have ht : mixed q f.F ≤ 106*q := by have := window.height; omega
    exact Or.inl (payment_of_native_surplus hq f window den red cap hi n3 nFinite S P Az native gap
      (surplus_of_affine hq f window.lower ht cap den red pass))
  · exact Or.inr pass

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Long

namespace ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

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
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 12258)
    (nFinite : (finiteOnes f marks).card ≤ 73547)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 20972)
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
    have many : 1482188 ≤ (Az z).card := d.fitSet ▸ d.D.hAz_card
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
    (cap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5540540) (n3 : (three f).card ≤ 12258)
    (nFinite : (finiteOnes f marks).card ≤ 73547)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S, B6401FactorBound.G_val f.WF f.k (Az z) < 20972) :
    FamilyPayment u₀ u₁ q S P Az (5000000000000000000*q-500000000*q-escapeReserve q-denominatorReserve q) ∨
      ¬AffinePassFor f den.natDegree marks := by
  by_cases pass : AffinePassFor f den.natDegree marks
  · have ht : mixed q f.F ≤ 106*q := by have := window.height; omega
    exact Or.inl (payment_of_native_surplus hq f window den red cap hi n3 nFinite S P Az native gap
      (surplus_of_affine hq f window.lower ht cap den red pass))
  · exact Or.inr pass

end ProximityPrize.SubmissionBinaryLower.B6409BetaMarked.Short

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6409.PureRegular

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407NativeLabelAssembly B6407NativePlace
open B6407Table4Common B6407Table4K B6407GradedShear B6407ScaledShearPullback
open B6407GateOrdinary (count same_counts)
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open BetaKernel6409Bridge BetaKernel6409
open BetaKernel.Table BetaKernel.Table.pureRegular
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem match_base :
    allMatch BetaKernel.pureRegular.rows baseRows [] id = true := by
  decide +kernel

private theorem match_tot0 : sameRow (BetaKernel.sourceRow BetaKernel.pureRegular.rows 31) totRow0 = true := by decide +kernel
private theorem match_tot1 : sameRow (BetaKernel.sourceRow BetaKernel.pureRegular.rows 35) totRow1 = true := by decide +kernel
private theorem match_tot2 : sameRow (BetaKernel.sourceRow BetaKernel.pureRegular.rows 36) totRow2 = true := by decide +kernel
private theorem match_tot3 : sameRow (BetaKernel.sourceRow BetaKernel.pureRegular.rows 37) totRow3 = true := by decide +kernel
private theorem match_tot4 : sameRow (BetaKernel.sourceRow BetaKernel.pureRegular.rows 38) totRow4 = true := by decide +kernel
private theorem match_tot5 : sameRow (BetaKernel.sourceRow BetaKernel.pureRegular.rows 39) totRow5 = true := by decide +kernel

private theorem totalFail_of_old {x : ℕ → ℚ} (hx : x 0 = 1) (h : TotalFailure x) :
    TotalFail6409 x := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl (holds_of_sameRow match_tot0 (predicate31 x hx h))
  · exact Or.inr (Or.inl (holds_of_sameRow match_tot1 (predicate35 x hx h)))
  · exact Or.inr (Or.inr (Or.inl (holds_of_sameRow match_tot2 (predicate36 x hx h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (holds_of_sameRow match_tot3 (predicate37 x hx h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (holds_of_sameRow match_tot4 (predicate38 x hx h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (holds_of_sameRow match_tot5 (predicate39 x hx h))))))

private theorem shearFail_of_long (q : ℕ) (hq : q = 1 ∨ q = 2) {x : ℕ → ℚ} (hx : x 0 = 1)
    {t n₀ n₁ n₃ E tau : ℤ}
    (ht : x 8 = t) (hn0 : x 3 = n₀) (hn1 : x 4 = n₁) (hn3 : x 5 = n₃)
    (hE : x 6 = E) (hf : x 9 = 0) (htau : x 2 = tau)
    (hfail : ¬B6409BetaMarked.Long.AffinePass q t n₀ n₁ n₃ E 0 tau) :
    ShearFail6409 q x := by
  rw [B6409BetaMarked.Long.affine_failure q hq] at hfail
  have eval_row : ∀ {c : ℤ} {a : ℕ → ℤ}, True := fun {_ _} => trivial
  rcases hq with rfl | rfl
  · simp only [ShearFail6409, ↓reduceIte]
    rcases hfail with h | h | h | h | h
    · left
      unfold B6409BetaMarked.Long.affineWeight at h
      have hq' : (1169488849 : ℚ) - 3500 * (n₀ : ℚ) - 3500 * (n₁ : ℚ) - 3500 * (E : ℚ) - 4850 * (tau : ℚ) ≤ 0 := by
        have hi : (1169488849 : ℤ) - 3500 * n₀ - 3500 * n₁ - 3500 * E - 4850 * tau ≤ 0 := by omega
        exact_mod_cast hi
      simp only [Row.Holds, shearRow0, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num; linarith only [hq']
    · right; left
      unfold B6409BetaMarked.Long.affineWeight at h
      have hq' : (1169488850 : ℚ) - (t : ℚ) - 3500 * (n₀ : ℚ) - 3500 * (n₁ : ℚ) - 3500 * (E : ℚ) - 4849 * (tau : ℚ) ≤ 0 := by
        have hi : (1169488850 : ℤ) - t - 3500 * n₀ - 3500 * n₁ - 3500 * E - 4849 * tau ≤ 0 := by omega
        exact_mod_cast hi
      simp only [Row.Holds, shearRow1, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num; linarith only [hq']
    · right; right; left
      simp only [B6409BetaMarked.Long.encodedCorner, ↓reduceIte] at h
      have hq' : ((B6409BetaMarked.Long.encodedCorner 1 0 t n₀ n₁ n₃ E 0 tau : ℤ) : ℚ) ≤ 0 := by
        exact_mod_cast h
      simp only [B6409BetaMarked.Long.encodedCorner, ↓reduceIte] at hq'
      push_cast at hq'
      simp only [Row.Holds, shearRow2, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num at hq' ⊢; linarith only [hq']
    · right; right; right; left
      have hq' : ((B6409BetaMarked.Long.encodedCorner 1 1 t n₀ n₁ n₃ E 0 tau : ℤ) : ℚ) ≤ 0 := by
        exact_mod_cast h
      simp only [B6409BetaMarked.Long.encodedCorner, ↓reduceIte] at hq'
      push_cast at hq'
      simp only [Row.Holds, shearRow3, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num at hq' ⊢; linarith only [hq']
    · right; right; right; right
      have hq' : ((B6409BetaMarked.Long.encodedCorner 1 2 t n₀ n₁ n₃ E 0 tau : ℤ) : ℚ) ≤ 0 := by
        exact_mod_cast h
      simp only [B6409BetaMarked.Long.encodedCorner, ↓reduceIte] at hq'
      push_cast at hq'
      simp only [Row.Holds, shearRow4, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num at hq' ⊢; linarith only [hq']
  · simp only [ShearFail6409, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rcases hfail with h | h | h | h | h
    · left
      unfold B6409BetaMarked.Long.affineWeight at h
      have hq' : (1169488849 : ℚ) - 3500 * (n₀ : ℚ) - 3500 * (n₁ : ℚ) - 3500 * (E : ℚ) - 4850 * (tau : ℚ) ≤ 0 := by
        have hi : (1169488849 : ℤ) - 3500 * n₀ - 3500 * n₁ - 3500 * E - 4850 * tau ≤ 0 := by omega
        exact_mod_cast hi
      simp only [Row.Holds, shearRow0, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num; linarith only [hq']
    · right; left
      unfold B6409BetaMarked.Long.affineWeight at h
      have hq' : (1169488850 : ℚ) - (t : ℚ) - 3500 * (n₀ : ℚ) - 3500 * (n₁ : ℚ) - 3500 * (E : ℚ) - 4849 * (tau : ℚ) ≤ 0 := by
        have hi : (1169488850 : ℤ) - t - 3500 * n₀ - 3500 * n₁ - 3500 * E - 4849 * tau ≤ 0 := by omega
        exact_mod_cast hi
      simp only [Row.Holds, shearRow1, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num; linarith only [hq']
    · right; right; left
      have hq' : ((B6409BetaMarked.Long.encodedCorner 2 0 t n₀ n₁ n₃ E 0 tau : ℤ) : ℚ) ≤ 0 := by
        exact_mod_cast h
      simp only [B6409BetaMarked.Long.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq'
      push_cast at hq'
      simp only [Row.Holds, shearRow5, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num at hq' ⊢; linarith only [hq']
    · right; right; right; left
      have hq' : ((B6409BetaMarked.Long.encodedCorner 2 1 t n₀ n₁ n₃ E 0 tau : ℤ) : ℚ) ≤ 0 := by
        exact_mod_cast h
      simp only [B6409BetaMarked.Long.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq'
      push_cast at hq'
      simp only [Row.Holds, shearRow6, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num at hq' ⊢; linarith only [hq']
    · right; right; right; right
      have hq' : ((B6409BetaMarked.Long.encodedCorner 2 2 t n₀ n₁ n₃ E 0 tau : ℤ) : ℚ) ≤ 0 := by
        exact_mod_cast h
      simp only [B6409BetaMarked.Long.encodedCorner, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hq'
      push_cast at hq'
      simp only [Row.Holds, shearRow7, eval, List.map, List.sum, hx, ht, hn0, hn1, hn3, hE, hf, htau]
      norm_num at hq' ⊢; linarith only [hq']

private theorem total_failure_of_encoded_local {x : ℕ→ℚ} {WF n₀ n₁ n₃ E : ℤ}
    (a : x 1=WF) (b : x 3=n₀) (c : x 4=n₁) (d : x 5=n₃) (e : x 6=E)
    (no : ¬B6407H16Total.EncodedPass WF n₀ n₁ n₃ E) : TotalFailure x := by
  by_contra bad
  apply no
  unfold TotalFailure at bad
  push Not at bad
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := bad
  unfold Predicate31 at h₁; unfold Predicate35 at h₂; unfold Predicate36 at h₃
  unfold Predicate37 at h₄; unfold Predicate38 at h₅; unfold Predicate39 at h₆
  rw [b,c,d,e] at h₁
  rw [a,b,c,d,e] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · have hq1 : (0:ℚ) ≤ ((210927319 - 160 * (n₀ + n₁ + E) + 1940 * n₃ : ℤ) : ℚ) := by
      push_cast; linarith only [le_of_not_gt h₁]
    exact_mod_cast hq1
  · have hq2 : (0:ℚ) ≤ ((216170194 - WF - 160 * (n₀ + n₁ + E) + 1940 * n₃ : ℤ) : ℚ) := by
      push_cast; linarith only [le_of_not_gt h₂]
    exact_mod_cast hq2
  · intro q hq upper
    have hp : (0:ℚ) < (B6407H16Total.encodedMargin q upper WF n₀ n₁ n₃ E : ℚ) := by
      rcases hq with rfl|rfl <;> cases upper <;>
        norm_num [B6407H16Total.encodedMargin] <;> push_cast <;>
        linarith only [lt_of_not_ge h₃,lt_of_not_ge h₄,lt_of_not_ge h₅,lt_of_not_ge h₆]
    exact_mod_cast hp

private theorem scalar_coord {D : KerD45Data} (s : KerD45Syzygy D) (kd : KerD45KData s)
    (q : K[X]) (rootK : FractionRing K[X]) (n : ℕ) (left : n≠0) (right : n<14) :
    physical s kd q rootK n = pureSquare.physicalBase D q rootK ∅ n := by
  have nope : ¬ ∃ i : Fin 49, tableSlot i = n := by rintro ⟨i,h⟩; unfold tableSlot at h; omega
  simp only [physical, withTableB, overlay, ite_eq_right left, dite_eq_right nope]

theorem pure_regular_payment_6409 {u₀ u₁ : I→K} {seed : ℕ} (hq : seed=1 ∨ seed=2)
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
  have hi : f.WF ≤ 5540540 := d.weight ▸ low.degreeHi
  have n3 : (three f).card ≤ 12258 := by
    change count f.k 3 ≤ 12258
    rw [← (same_counts d cap).2.2.2]
    exact low.n3Cap
  have nF : (B6407BetaMarked.finiteOnes f false).card ≤ 73547 := by
    simp [B6407BetaMarked.finiteOnes]
  rcases B6409BetaMarked.Long.payment_or_affine_failure (marks:=false) hq f window den red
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
    have mark : x 9 = 0 := by rw [coord 9 (by decide) (by decide), pureSquare.physicalBase]; simp
    have tx : x 2 = (den.natDegree : ℚ) := by rw [coord 2 (by decide) (by decide), pureSquare.physicalBase, stable]
    have t : x 8 = (f.WF : ℚ) - 5242874 := by rw [coord 8 (by decide) (by decide), pureSquare.physicalBase, d.weight]
    have totalOld : TotalFailure x :=
      total_failure_of_encoded_local (by exact_mod_cast a) (by exact_mod_cast b) (by exact_mod_cast c)
        (by exact_mod_cast e) (by exact_mod_cast exc) totalUnpaid
    obtain ⟨n₀,n₁,_,n₃⟩ := same_counts d cap
    have excEq := B6407H16Total.exceptional_eq_native d
    have hfail : ¬B6409BetaMarked.Long.AffinePass seed ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
        (count f.k 3) (B6407H16Total.exceptionalCount f) 0 den.natDegree := by
      intro hp
      apply shearUnpaid
      unfold B6409BetaMarked.Long.AffinePassFor
      have hcard0 : ((B6407BetaMarked.finiteOnes f false).card : ℤ) = 0 := by
        simp [B6407BetaMarked.finiteOnes]
      rw [hcard0]
      exact hp
    have hshear := shearFail_of_long seed hq hx (by push_cast; exact t) (by rw [← n₀]; exact_mod_cast b)
      (by rw [← n₁]; exact_mod_cast c) (by rw [← n₃]; exact_mod_cast e) (by rw [excEq]; exact_mod_cast exc)
      mark (by exact_mod_cast tx) hfail
    have hcommon := physical_common_rows d low window gates derivativeGate s data p0 m21 bn qn p2 q2 r2
    have hbase : Satisfies baseRows x := fun i hi =>
      BetaKernel6409Bridge.holds_of_allMatch BetaKernel.pureRegular.rows baseRows [] id match_base i hi rfl (hcommon i hi)
    exact (infeasible seed hq x hx hbase (totalFail_of_old hx totalOld) hshear).elim

theorem pure_regular_payment_or_flat_beta_6409 {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (geometry : B6407SmallGateOrdinary.Geometry f)
    (gate : B6407SmallGateOrdinary.DerivativeGate f)
    (plane6409 : f.WF - 5242874 + 2*(B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 433613)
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
    low_representative_square_or_flat_beta n low geometry plane6409 s zero middle
  · obtain ⟨u,hu⟩ := square
    have derivative : rationalDerivative (nativeBetaCoefficient n.D) = 0 :=
      hu ▸ rationalDerivative_square u
    exact Or.inl (pure_regular_payment_6409 hq f window geometry gate S P Az native gap n low den red stable s zero middle derivative unpaid)
  · exact Or.inr ⟨p,Q,r,qn,p2,q2,r2,flat⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel6409.PureRegular
