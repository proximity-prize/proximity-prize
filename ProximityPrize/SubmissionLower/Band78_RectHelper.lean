import ProximityPrize.SubmissionLower.Band78_ShaveS2Weighted
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0556
import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969Pack0589

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Centered Fixed-Square (`squareBox (2 * u)`) Virtual-Simplex Helper Transfer (`Band78_RectHelper`)

Proves the universal algebraic transfer from any simplex bank certificate on
`virtBank b` (`U_virt = 2 * u + 1`, `moment_virt = moment + (moment + 2 * u + 1) / (2 * u + 2)`)
to the centered fixed-square subspace `KoalaRect.rectEvaluated Crt word s W (squareBox s.U)`
for any even `s.U = 2 * u`:

1. `seedDegree_le_axis_sum`: `seedDegree F ≤ axis F 0 + axis F 1` for every `F : Jet`.
2. `rectSlots_square_mul_le_triSlots`: for all `u, S, k : ℕ` and `w : Fin 2 → ℕ` with
   `S ≤ w 0 + w 1`,
   `(2 * u + 3) * rectSlots (squareBox (2 * u)) w k ≤ (u + 1) * triSlots (2 * u + 1) S k`.
3. `rect_positive_of_virt_tri`: transfers any `HelperAvoidance` simplex inequality on
   `virtBank b` directly to `rectEvaluated ... (squareBox b.shape.U)`.
4. `rect_nonzero_of_virt_positive`: nonzero row in `rectEvaluated ... (squareBox b.shape.U)`.
5. `rect_avoiding_of_virt_tri_cover`: full-strength `HelperForbid` avoidance on `squareBox`
   directly from `Opt6972FastCover.triangleCover` on `virtReq`.
6. `rect_shrunk_of_virt_tri_cover`: full-strength `HelperSlot.ofShrunk` (`Common`, nonzero,
   and unique common prime) on `squareBox` directly from `Opt6972FastCover.triangleCover`!
7. `rect_helper_avoids_of_virt_surplus` & `rect_helper_not_two_of_virt_surplus`:
   full-strength `Helper5` avoidance (`twoSlopes`, `jetBoundary`, `seedBoundary`, `mixedBoundary`)
   and `not_two_common` on `squareBox` directly from `ZVol` surplus on `virtBank`!
-/

namespace Koala6978.RectHelper

open Finset Polynomial
open Koala6978.ShaveS2Core
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet Shape shapeSum triangle)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open Research6966.HelperAvoidance (power rectSlots triSlots debitAt)
open Research6969.PhysicalWindow (Request Triangular Cover covered triangle_positive)
open Lower6960.HelperSource (WidthGuard cutoffCount gain)
open Lower6960.PrefixRows (Common)

section Computable

def virtU (U : ℕ) : ℕ := 2 * (U / 2) + 1

def virtMoment (U moment : ℕ) : ℕ :=
  moment + (moment + 2 * (U / 2) + 1) / (2 * (U / 2) + 2)

def virtBank (b : P1_7.Bank) : P1_7.Bank :=
  ⟨⟨b.shape.m, b.shape.B, b.shape.J, virtU b.shape.U⟩, b.nodeRows, virtMoment b.shape.U b.poleMoment⟩

def virtReq (q : Request) : Request :=
  ⟨virtBank q.bank, q.reserve, q.jet, q.slope, q.weight, q.seed⟩

theorem virtBank_ok (b : P1_7.Bank) (hb : P3_7_1.BankOK b) : P3_7_1.BankOK (virtBank b) := by
  refine ⟨hb.nodes, hb.moment.1.trans (Nat.le_add_right _ _), hb.moment.2⟩

theorem virtMoment_mul_ge (u moment : ℕ) :
    (2 * u + 3) * moment ≤ (2 * u + 2) * (moment + (moment + 2 * u + 1) / (2 * u + 2)) := by
  have hdiv : moment ≤ (2 * u + 2) * ((moment + 2 * u + 1) / (2 * u + 2)) := by
    have hpos : 0 < 2 * u + 2 := by omega
    have hmod := Nat.div_add_mod (moment + 2 * u + 1) (2 * u + 2)
    have hlt := Nat.mod_lt (moment + 2 * u + 1) hpos
    omega
  nlinarith

theorem area_square_mul_eq_tri (u : ℕ) :
    (2 * u + 3) * KoalaRect.area (squareBox (2 * u)) = (u + 1) * triangle (2 * u + 1) := by
  have htri : triangle (2 * u + 1) = (u + 1) * (2 * u + 3) := by
    unfold triangle
    have h1 : (2 * u + 1 + 1) * (2 * u + 1 + 2) = 2 * ((u + 1) * (2 * u + 3)) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  rw [htri, square_area_eq]
  have hdiv : 2 * u / 2 = u := by omega
  rw [hdiv]
  ring

theorem rectDebit_square_mul_le_virt (h m B J u nodes moment : ℕ) :
    (2 * u + 3) * KoalaRect.rectDebit h nodes moment (squareBox (2 * u)) ≤
      (u + 1) * P1_7.debit h ⟨⟨m, B, J, 2 * u + 1⟩, nodes, moment + (moment + 2 * u + 1) / (2 * u + 2)⟩ := by
  have htri : triangle (2 * u + 1) = (u + 1) * (2 * u + 3) := by
    unfold triangle
    have h1 : (2 * u + 1 + 1) * (2 * u + 1 + 2) = 2 * ((u + 1) * (2 * u + 3)) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  have hdiv : 2 * u / 2 = u := by omega
  have hmom := virtMoment_mul_ge u moment
  unfold KoalaRect.rectDebit P1_7.debit
  dsimp only
  rw [htri, square_area_eq, squareBox_zero, squareBox_one, hdiv]
  have hlhs : (2 * u + 3) * ((u + 1) ^ 2 * nodes + h * (u + u + 2) * moment) =
      (u + 1) * ((u + 1) * (2 * u + 3) * nodes + 2 * h * ((2 * u + 3) * moment)) := by ring
  have hrhs : (u + 1) * ((u + 1) * (2 * u + 3) * nodes +
      2 * h * (2 * u + 1 + 1) * (moment + (moment + 2 * u + 1) / (2 * u + 2))) =
      (u + 1) * ((u + 1) * (2 * u + 3) * nodes +
        2 * h * ((2 * u + 2) * (moment + (moment + 2 * u + 1) / (2 * u + 2)))) := by ring
  rw [hlhs, hrhs]
  exact Nat.mul_le_mul_left (u + 1) (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * h) hmom) _)

theorem rectSlots_square_mul_le_triSlots (u S k : ℕ) (w : Fin 2 → ℕ) (hw : S ≤ w 0 + w 1) :
    (2 * u + 3) * rectSlots (squareBox (2 * u)) w k ≤ (u + 1) * triSlots (2 * u + 1) S k := by
  unfold rectSlots triSlots
  split
  · rename_i room
    have hdiv : 2 * u / 2 = u := by omega
    have h0 : k * w 0 ≤ u := by simpa [squareBox, hdiv] using room 0
    have h1 : k * w 1 ≤ u := by simpa [squareBox, hdiv] using room 1
    have hS : k * S ≤ k * w 0 + k * w 1 := by
      calc
        k * S ≤ k * (w 0 + w 1) := Nat.mul_le_mul_left k hw
        _ = k * w 0 + k * w 1 := Nat.mul_add k (w 0) (w 1)
    have hroomT : k * S ≤ 2 * u + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h => (h hroomT).elim)]
    have harea : KoalaRect.area (fun z => squareBox (2 * u) z - k * w z) =
        (u + 1 - k * w 0) * (u + 1 - k * w 1) := by
      unfold KoalaRect.area
      simp only [squareBox_zero, squareBox_one, hdiv]
      have ha : u - k * w 0 + 1 = u + 1 - k * w 0 := by omega
      have hb : u - k * w 1 + 1 = u + 1 - k * w 1 := by omega
      rw [ha, hb]
    rw [harea]
    have hamgm : 4 * ((u + 1 - k * w 0) * (u + 1 - k * w 1)) ≤ (2 * (u + 1) - k * S) ^ 2 :=
      square_slot_survival_nat u (k * w 0) (k * w 1) (k * S) (by omega) (by omega) hS
    set d := 2 * u + 2 - k * S with hd_def
    have hd_le : d ≤ 2 * u + 2 := by omega
    have htri : 2 * triangle (2 * u + 1 - k * S) = d * (d + 1) := by
      unfold triangle
      have he1 : 2 * u + 1 - k * S + 1 = d := by omega
      have he2 : 2 * u + 1 - k * S + 2 = d + 1 := by omega
      rw [he1, he2]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
    have hsq_eq : 2 * (u + 1) - k * S = d := by omega
    rw [hsq_eq] at hamgm
    have hkey : (2 * u + 3) * (4 * ((u + 1 - k * w 0) * (u + 1 - k * w 1))) ≤
        4 * ((u + 1) * triangle (2 * u + 1 - k * S)) := by
      have h1 : (2 * u + 3) * (4 * ((u + 1 - k * w 0) * (u + 1 - k * w 1))) ≤
          (2 * u + 3) * d ^ 2 := Nat.mul_le_mul_left _ hamgm
      have h2 : (2 * u + 3) * d ^ 2 ≤ 2 * (u + 1) * (d * (d + 1)) := by nlinarith
      have h3 : 2 * (u + 1) * (d * (d + 1)) = 4 * ((u + 1) * triangle (2 * u + 1 - k * S)) := by
        rw [← htri]; ring
      exact h1.trans (h2.trans h3.le)
    nlinarith
  · exact Nat.zero_le _

end Computable

noncomputable section
open scoped Classical BigOperators

theorem seedDegree_le_axis_sum (F : Jet) :
    seedDegree F ≤ PadeNativeQuotient.axis F 0 + PadeNativeQuotient.axis F 1 := by
  unfold seedDegree PadeNativeQuotient.axis MvPolynomial.totalDegree
  refine Finset.sup_le fun e he => ?_
  have h0 : e 0 ≤ (K1_14_2_2_2_1.seedVariables F).degreeOf 0 :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) e he
  have h1 : e 1 ≤ (K1_14_2_2_2_1.seedVariables F).degreeOf 1 :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) e he
  have hsum : (e.sum fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

theorem rect_positive_of_virt_tri {h N a b L0 S : ℕ} (bank : P1_7.Bank)
    (hUeven : bank.shape.U % 2 = 0) (w : Fin 2 → ℕ) (hw : S ≤ w 0 + w 1)
    (hvirt : P1_7.debit h (virtBank bank) +
        ∑ W ∈ range N, debitAt (virtBank bank).shape h N W a b L0 (triSlots (virtBank bank).shape.U S) <
      triangle (virtBank bank).shape.U * shapeSum (virtBank bank).shape (fun q j => N + j - q * (131071 - h))) :
    KoalaRect.rectDebit h bank.nodeRows bank.poleMoment (squareBox bank.shape.U) +
        ∑ W ∈ range N, debitAt bank.shape h N W a b L0 (rectSlots (squareBox bank.shape.U) w) <
      KoalaRect.area (squareBox bank.shape.U) * shapeSum bank.shape (fun q j => N + j - q * (131071 - h)) := by
  set u := bank.shape.U / 2
  have hUeq : bank.shape.U = 2 * u := by omega
  have hdeb : (2 * u + 3) * KoalaRect.rectDebit h bank.nodeRows bank.poleMoment (squareBox bank.shape.U) ≤
      (u + 1) * P1_7.debit h (virtBank bank) := by
    rw [hUeq]
    simpa [virtBank, virtU, virtMoment, u] using
      rectDebit_square_mul_le_virt h bank.shape.m bank.shape.B bank.shape.J u bank.nodeRows bank.poleMoment
  have hsum : (2 * u + 3) *
      (∑ W ∈ range N, debitAt bank.shape h N W a b L0 (rectSlots (squareBox bank.shape.U) w)) ≤
      (u + 1) *
      (∑ W ∈ range N, debitAt (virtBank bank).shape h N W a b L0 (triSlots (virtBank bank).shape.U S)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun W _ => ?_
    unfold debitAt
    dsimp only
    have hcells : HelperBankRank.cells bank.shape h W (power N h W) a b L0 =
        HelperBankRank.cells (virtBank bank).shape h W (power N h W) a b L0 := rfl
    rw [hcells, hUeq]
    have hslot := rectSlots_square_mul_le_triSlots u S (power N h W) w hw
    have hvu : (virtBank bank).shape.U = 2 * u + 1 := by simp [virtBank, virtU, u]
    rw [hvu]
    calc
      (2 * u + 3) * ((HelperBankRank.cells (virtBank bank).shape h W (power N h W) a b L0).card *
          rectSlots (squareBox (2 * u)) w (power N h W))
          = (HelperBankRank.cells (virtBank bank).shape h W (power N h W) a b L0).card *
            ((2 * u + 3) * rectSlots (squareBox (2 * u)) w (power N h W)) := by ring
      _ ≤ (HelperBankRank.cells (virtBank bank).shape h W (power N h W) a b L0).card *
            ((u + 1) * triSlots (2 * u + 1) S (power N h W)) := Nat.mul_le_mul_left _ hslot
      _ = (u + 1) * ((HelperBankRank.cells (virtBank bank).shape h W (power N h W) a b L0).card *
            triSlots (2 * u + 1) S (power N h W)) := by ring
  have hrhs : (2 * u + 3) * (KoalaRect.area (squareBox bank.shape.U) *
        shapeSum bank.shape (fun q j => N + j - q * (131071 - h))) =
      (u + 1) * (triangle (virtBank bank).shape.U *
        shapeSum (virtBank bank).shape (fun q j => N + j - q * (131071 - h))) := by
    have hss : shapeSum bank.shape (fun q j => N + j - q * (131071 - h)) =
        shapeSum (virtBank bank).shape (fun q j => N + j - q * (131071 - h)) := rfl
    have hvu : (virtBank bank).shape.U = 2 * u + 1 := by simp [virtBank, virtU, u]
    rw [hss, hvu, hUeq, ← Nat.mul_assoc, area_square_mul_eq_tri u, Nat.mul_assoc]
  have hlt : (2 * u + 3) * (KoalaRect.rectDebit h bank.nodeRows bank.poleMoment (squareBox bank.shape.U) +
      ∑ W ∈ range N, debitAt bank.shape h N W a b L0 (rectSlots (squareBox bank.shape.U) w)) <
      (2 * u + 3) * (KoalaRect.area (squareBox bank.shape.U) *
        shapeSum bank.shape (fun q j => N + j - q * (131071 - h))) := by
    rw [Nat.mul_add, hrhs]
    exact (Nat.add_le_add hdeb hsum).trans_lt (by
      rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left hvirt (Nat.succ_pos u))
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Nonzero row in `rectEvaluated Crt word bank.shape (N - 1) (squareBox bank.shape.U)` directly
from `P1_7.debit h (virtBank bank) < triangle (virtBank bank).shape.U * shapeSum ...`. -/
theorem rect_nonzero_of_virt_positive {h N : ℕ} (hp : 0 < h) (hl : h ≤ 131070)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (bank : P1_7.Bank)
    (hUeven : bank.shape.U % 2 = 0) (hr : P3_7_1.BankOK bank)
    (hnz : 0 < N) (hwide : bank.shape.B * (131071 - h) ≤ N)
    (hvirt : P1_7.debit h (virtBank bank) <
      triangle (virtBank bank).shape.U * shapeSum (virtBank bank).shape (fun q j => N + j - q * (131071 - h))) :
    ∃ P ∈ KoalaRect.rectEvaluated Crt word bank.shape (N - 1) (squareBox bank.shape.U), P ≠ 0 := by
  set u := bank.shape.U / 2
  have hUeq : bank.shape.U = 2 * u := by omega
  have hbox : squareBox bank.shape.U 0 + squareBox bank.shape.U 1 ≤ bank.shape.U :=
    squareBox_sum_le bank.shape.U
  have hw : K1_14_1.rawWidthCond h bank.shape (N - 1) := by
    intro q hq j _
    rw [Nat.sub_add_cancel hnz]
    exact (Nat.mul_le_mul_right _ hq).trans (hwide.trans (Nat.le_add_right N j))
  have hfloor := KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word bank.shape (N - 1)
    (squareBox bank.shape.U) hbox hr.moment.2 hw hr.nodes.le hr.moment.1
  rw [Nat.sub_add_cancel hnz] at hfloor
  have hdeb : (2 * u + 3) * KoalaRect.rectDebit h bank.nodeRows bank.poleMoment (squareBox bank.shape.U) ≤
      (u + 1) * P1_7.debit h (virtBank bank) := by
    rw [hUeq]
    simpa [virtBank, virtU, virtMoment, u] using
      rectDebit_square_mul_le_virt h bank.shape.m bank.shape.B bank.shape.J u bank.nodeRows bank.poleMoment
  have hrhs : (2 * u + 3) * (KoalaRect.area (squareBox bank.shape.U) *
        shapeSum bank.shape (fun q j => N + j - q * (131071 - h))) =
      (u + 1) * (triangle (virtBank bank).shape.U *
        shapeSum (virtBank bank).shape (fun q j => N + j - q * (131071 - h))) := by
    have hss : shapeSum bank.shape (fun q j => N + j - q * (131071 - h)) =
        shapeSum (virtBank bank).shape (fun q j => N + j - q * (131071 - h)) := rfl
    have hvu : (virtBank bank).shape.U = 2 * u + 1 := by simp [virtBank, virtU, u]
    rw [hss, hvu, hUeq, ← Nat.mul_assoc, area_square_mul_eq_tri u, Nat.mul_assoc]
  have hpos_deb : KoalaRect.rectDebit h bank.nodeRows bank.poleMoment (squareBox bank.shape.U) <
      KoalaRect.area (squareBox bank.shape.U) * shapeSum bank.shape (fun q j => N + j - q * (131071 - h)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * u + 3)
    rw [hrhs]
    exact hdeb.trans_lt (Nat.mul_lt_mul_of_pos_left hvirt (Nat.succ_pos u))
  have hsum_pos : 0 < ∑ t ∈ range N,
      Module.finrank FX (KoalaRect.rectEvaluated Crt word bank.shape t (squareBox bank.shape.U)) := by
    omega
  obtain ⟨t, ht, hpos_t⟩ : ∃ t ∈ range N,
      0 < Module.finrank FX (KoalaRect.rectEvaluated Crt word bank.shape t (squareBox bank.shape.U)) := by
    by_contra hno
    push Not at hno
    have h0 : ∑ t ∈ range N,
        Module.finrank FX (KoalaRect.rectEvaluated Crt word bank.shape t (squareBox bank.shape.U)) = 0 :=
      Finset.sum_eq_zero fun t ht => Nat.eq_zero_of_le_zero (hno t ht)
    omega
  have hnt : Nontrivial (KoalaRect.rectEvaluated Crt word bank.shape t (squareBox bank.shape.U)) :=
    Module.nontrivial_of_finrank_pos hpos_t
  obtain ⟨⟨P, hP⟩, hPne⟩ := exists_ne (0 : KoalaRect.rectEvaluated Crt word bank.shape t (squareBox bank.shape.U))
  have ht_le : t ≤ N - 1 := by have := mem_range.mp ht; omega
  have hmono : KoalaRect.rectEvaluated Crt word bank.shape t (squareBox bank.shape.U) ≤
      KoalaRect.rectEvaluated Crt word bank.shape (N - 1) (squareBox bank.shape.U) := by
    apply Submodule.span_mono
    apply Set.image_mono
    intro Q hQ
    exact ⟨K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl ht_le hQ.1, hQ.2⟩
  exact ⟨P, hmono hP, fun h0 => hPne (Subtype.ext h0)⟩

/-- Monotonicity of `rectEvaluated` in `U` (`squareBox u ≤ squareBox U` when `u ≤ U`). -/
theorem rectEvaluated_square_mono {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {m B J u U W : ℕ} (hu : u ≤ U) :
    KoalaRect.rectEvaluated Crt word ⟨m, B, J, u⟩ W (squareBox u) ≤
      KoalaRect.rectEvaluated Crt word ⟨m, B, J, U⟩ W (squareBox U) := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro Q hQ
  refine ⟨K1_14_1.complete_mono (s := ⟨m, B, J, u⟩) (s' := ⟨m, B, J, U⟩) Crt word rfl rfl rfl hu le_rfl hQ.1, ?_⟩
  intro j i a e hz z
  have h1 := hQ.2 j i a e hz z
  fin_cases z <;> simp [squareBox] at h1 ⊢ <;> omega

/-- Full-strength `HelperForbid` avoidance on `squareBox req.shape.U` directly from
`Opt6972FastCover.triangleCover` on `virtReq req`. -/
theorem rect_avoiding_of_virt_tri_cover {A : ℕ} (req : Request) (lo0 hi0 : ℕ) (ends : List ℕ)
    (hUeven : req.shape.U % 2 = 0)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - hi0) (hU : req.shape.U < p) (hloPos : 0 < lo0) (hhiMax : hi0 ≤ 131070)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : WidthGuard req.bank A lo0 req.reserve)
    (hcov : Cover (Research6969.PhysicalWindowA.Triangular A (virtReq req)) hi0 lo0 ends)
    {h : ℕ} (lo : lo0 ≤ h) (hi : h ≤ hi0)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : req.seed ≤ seedDegree G) :
    ∃ Q ∈ KoalaRect.rectEvaluated Crt word req.shape ((Research6969.PhysicalWindowA.top A req h) - 1) (squareBox req.shape.U), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, _, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := HelperSource.width_at_height req.bank A lo0 h req.reserve lo (by omega) hres hw
  have hnz : 0 < (Research6969.PhysicalWindowA.top A req h) := (Nat.zero_le _).trans_lt hwide
  have hvirt := Research6969.PhysicalWindowA.triangle_positive A (virtReq req) hp ha hb (hJ.trans_le (by omega)) (by dsimp [virtReq]; omega) htri
  have hpos := rect_positive_of_virt_tri req.bank hUeven (PadeNativeQuotient.axis G)
    (hseed.trans (seedDegree_le_axis_sum G)) hvirt
  exact HelperAvoidance.rect_avoiding hp hl Crt word req.shape (squareBox req.shape.U)
    (PadeNativeQuotient.axis G) M irr sl us hU hdeg (hsl ▸ sl) hwt (fun _ => le_rfl)
    (squareBox_sum_le req.shape.U) hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hpos

/-- Full-strength `HelperSlot.ofShrunk` on `squareBox bank.shape.U` directly from
`Opt6972FastCover.triangleCover` on `virtReq ⟨bank, reserve, deg + 1, 2, wt + otherWt, sd + 1⟩`! -/
theorem rect_shrunk_of_virt_tri_cover {A : ℕ} (bank : P1_7.Bank) (reserve deg wt sd otherWt lo0 hi0 : ℕ)
    (ends : List ℕ) (hUeven : bank.shape.U % 2 = 0)
    (hr : P3_7_1.BankOK bank) (hJ : bank.shape.J < 131071 - hi0) (hU : bank.shape.U < p)
    (hloPos : 0 < lo0) (hhiMax : hi0 ≤ 131070) (hres : 2 * reserve ≤ bank.shape.B)
    (hw : WidthGuard bank A lo0 reserve)
    (hcov : Cover (Research6969.PhysicalWindowA.Triangular A (virtReq ⟨bank, reserve, deg + 1, 2, wt + otherWt, sd + 1⟩)) hi0 lo0 ends)
    {h : ℕ} (lo : lo0 ≤ h) (hi : h ≤ hi0)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (hcom : Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape A h reserve - 1)
        (squareBox bank.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) (other : otherWt ≤ 131071 - h - 1) :
    (∃ H ∈ KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape A h reserve - 1)
        (squareBox bank.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape A h reserve - 1)
          (squareBox bank.shape.U)) Q₁ →
      Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape A h reserve - 1)
          (squareBox bank.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  obtain ⟨a, b, ha, hb, _, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := HelperSource.width_at_height bank A lo0 h reserve lo (by omega) hres hw
  have hnz : 0 < cutoffCount bank.shape A h reserve := (Nat.zero_le _).trans_lt hwide
  have hvirt := Research6969.PhysicalWindowA.triangle_positive A (virtReq ⟨bank, reserve, deg + 1, 2, wt + otherWt, sd + 1⟩)
    hp ha hb (hJ.trans_le (by omega)) (by dsimp [virtReq]; omega) htri
  constructor
  · exact rect_nonzero_of_virt_positive hp hl Crt word bank hUeven hr hnz hwide.le
      ((Nat.le_add_right _ _).trans_lt hvirt)
  · apply HelperKnownPrime.unique_from_known hcom
    intro H otherC cop
    obtain ⟨T⟩ := HelperPhysicalModel.exists_model Crt otherC.1 otherC.2.1
    have hslopeH : H.natDegree ≤ jetDegree H := by
      have coef : (H.coeff H.natDegree).coeff H.leadingCoeff.natDegree ≠ 0 := by
        rw [coeff_natDegree, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr otherC.1.ne_zero)
      have bound := (K1_14_2_2_2_1.jetDegree_le H _).1 le_rfl _ _ coef
      omega
    have sj : 1 ≤ jetDegree H := otherC.2.1.trans_le hslopeH
    have us : 1 ≤ seedDegree H := by
      obtain ⟨j, i, hs⟩ := otherC.2.2.1
      have b := (K1_14_2_2_2_1.seedDegree_le H _).1 le_rfl j i
      omega
    let w := 131071 - h
    have wp : 0 < w := by dsimp [w]; omega
    have rhs := HelperWeightCap.weight_lower T otherC.1.ne_zero w wp
    have wh : w - 1 ≤ RawPhysicalDegree.weight w (w - 1) T.raw := by
      have prod : (w - 1) * jetDegree H + jetDegree H = w * jetDegree H := by
        rw [← Nat.succ_mul, show (w - 1).succ = w by omega]
      have ge := Nat.mul_le_mul_left (w - 1) sj
      omega
    have dg : deg + 1 ≤ jetDegree (G * H) := by
      rw [jetDegree_mul hcom.1.ne_zero otherC.1.ne_zero]; omega
    have ds : 2 ≤ (G * H).natDegree := by
      rw [natDegree_mul hcom.1.ne_zero otherC.1.ne_zero]
      have := hcom.2.1; have := otherC.2.1; omega
    have du : sd + 1 ≤ seedDegree (G * H) := by
      rw [seedDegree_mul hcom.1.ne_zero otherC.1.ne_zero]; omega
    have dw : wt + otherWt ≤ RawPhysicalDegree.weight w (w - 1) (phys.mul T).raw := by
      change _ ≤ RawPhysicalDegree.weight w (w - 1) (phys.raw * T.raw)
      rw [RawPhysicalDegree.weight_product _ _ phys.primitive.ne_zero T.primitive.ne_zero]
      exact Nat.add_le_add wd (other.trans wh)
    have hpos := rect_positive_of_virt_tri bank hUeven (PadeNativeQuotient.axis (G * H))
      (du.trans (seedDegree_le_axis_sum (G * H))) hvirt
    apply HelperAvoidance.rect_contradiction hp hl Crt word bank.shape (squareBox bank.shape.U)
      (PadeNativeQuotient.axis (G * H)) (phys.mul T) (mul_ne_zero hcom.1.ne_zero otherC.1.ne_zero)
      dg ds dw (fun _ => le_rfl) (squareBox_sum_le bank.shape.U) hr.moment.2 hnz hwide.le
      hr.nodes.le hr.moment.1 hpos
    intro W hW P inside
    apply HelperPrefix.product_power cop
    · exact RectangularHelperShift.common_power hp hW Crt word bank.shape (squareBox bank.shape.U)
        hcom.1 hcom.2.1 hcom.2.2.1 hU hcom.2.2.2 P inside
    · exact RectangularHelperShift.common_power hp hW Crt word bank.shape (squareBox bank.shape.U)
        otherC.1 otherC.2.1 otherC.2.2.1 hU otherC.2.2.2 P inside

/-- Exact bijection injection: `HelperBankRank.cells s h W t (b + c) b (b * (131071 - h - 1))`
injects into `PowerLayers.eligiblePositions s h W (t * b) (t * c)`. -/
theorem cells_card_le_eligiblePositions (s : Shape) (h W t b c : ℕ) (hl : h ≤ 131070) :
    (HelperBankRank.cells s h W t (b + c) b (b * (131071 - h - 1))).card ≤
      (PowerLayers.eligiblePositions s h W (t * b) (t * c)).card := by
  unfold HelperBankRank.cells
  split
  · rename_i hroom
    refine Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => (x.1 + x.2 + t * b, x.1 + t * b)) ?_ ?_
    · intro x hx
      rcases x with ⟨j, i⟩
      simp only [Finset.mem_coe, PadeFiltered.physicalWindow, PadeRank.positions,
        Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [Finset.mem_coe, PowerLayers.eligiblePositions, Finset.product_eq_sprod,
        Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      obtain ⟨⟨⟨hjJ, hiB⟩, hijB⟩, hwt⟩ := hx
      have htb_c : t * (b + c) = t * b + t * c := Nat.mul_add t b c
      refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, ?_⟩
      have hw : 1 ≤ 131071 - h := by omega
      have h1 : (j + i + t * b) * (131071 - h) =
          (131071 - h) * i + (131071 - h - 1) * j + t * (b * (131071 - h - 1)) + (j + t * b) := by
        zify [hw]
        ring
      omega
    · intro x _ y _ heq
      rcases x with ⟨j, i⟩
      rcases y with ⟨j', i'⟩
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
  · simp

/-- Converts `ZVol` surplus `P1_7.debit h (virtBank bank) < gain (virtBank bank).shape 179594 h r d c v`
directly into `HelperAvoidance` positivity on `virtBank bank`! -/
theorem virt_positive_of_surplus {h r d c v : ℕ} (bank : P1_7.Bank)
    (hp : 0 < h) (hl : h ≤ 131070) (hd : 0 < d)
    (hsurp : P1_7.debit h (virtBank bank) < gain (virtBank bank).shape 179594 h r d c v) :
    let N := cutoffCount (virtBank bank).shape 179594 h r
    P1_7.debit h (virtBank bank) +
        ∑ W ∈ range N, debitAt (virtBank bank).shape h N W (d + c) d (d * (131071 - h - 1))
          (triSlots (virtBank bank).shape.U v) <
      triangle (virtBank bank).shape.U *
        shapeSum (virtBank bank).shape (fun q j => N + j - q * (131071 - h)) := by
  dsimp only
  let N := cutoffCount (virtBank bank).shape 179594 h r
  have htot := HelperSource.cutoff_total (virtBank bank).shape 179594 h r d c v hp (by omega) hd
  dsimp only at htot
  have hsum_le :
      ∑ W ∈ range (cutoffCount (virtBank bank).shape 179594 h r),
        debitAt (virtBank bank).shape h (cutoffCount (virtBank bank).shape 179594 h r) W (d + c) d
          (d * (131071 - h - 1)) (triSlots (virtBank bank).shape.U v) ≤
      ∑ W ∈ range (cutoffCount (virtBank bank).shape 179594 h r),
        PowerLayers.layerCost (virtBank bank).shape h (cutoffCount (virtBank bank).shape 179594 h r) W d c v := by
    refine Finset.sum_le_sum fun W _ => ?_
    unfold debitAt PowerLayers.layerCost triSlots power
    dsimp only
    exact Nat.mul_le_mul_right _ (cells_card_le_eligiblePositions _ h W _ d c hl)
  omega

/-- Full-strength `Helper5` avoidance (`twoSlopes`, `jetBoundary`, `seedBoundary`, `mixedBoundary`)
on `squareBox bank.shape.U` directly from `ZVol` surplus on `virtBank bank`! -/
theorem rect_helper_avoids_of_virt_surplus {h r d c v : ℕ} (hp : 0 < h) (hl : h ≤ 131070) (hd : 0 < d)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (bank : P1_7.Bank)
    (hUeven : bank.shape.U % 2 = 0) (hr : P3_7_1.BankOK bank)
    (hU : bank.shape.U < p) (hwide : WidthGuard bank 179594 h r)
    (hsurp : P1_7.debit h (virtBank bank) < gain (virtBank bank).shape 179594 h r d c v)
    {G : Jet} (irr : Irreducible G) (seeded : UsesSeed G)
    (hslope : d ≤ G.natDegree) (hseed : v ≤ seedDegree G) (hexcess : G.natDegree + c ≤ jetDegree G) :
    ∃ Q ∈ KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179594 h r - 1)
        (squareBox bank.shape.U), ¬ G ∣ Q := by
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt irr (hd.trans_le hslope)
  have hwt : d * (131071 - h - 1) ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw := by
    have h1 := HelperWeightCap.weight_lower M irr.ne_zero (131071 - h) (by omega)
    have hjd : G.natDegree ≤ jetDegree G := by omega
    have hw1 : 1 ≤ 131071 - h := by omega
    have h2 : (131071 - h - 1) * d ≤ (131071 - h - 1) * G.natDegree := Nat.mul_le_mul_left _ hslope
    have h3 : (131071 - h - 1) * G.natDegree + G.natDegree = (131071 - h) * G.natDegree := by
      zify [hw1]; ring
    have h4 : (131071 - h) * G.natDegree ≤ (131071 - h) * jetDegree G := Nat.mul_le_mul_left _ hjd
    have h5 : d * (131071 - h - 1) = (131071 - h - 1) * d := mul_comm _ _
    omega
  have hvirt := virt_positive_of_surplus bank hp hl hd hsurp
  have hpos := rect_positive_of_virt_tri bank hUeven (PadeNativeQuotient.axis G)
    (hseed.trans (seedDegree_le_axis_sum G)) hvirt
  have hnz : 0 < cutoffCount bank.shape 179594 h r := (Nat.zero_le _).trans_lt hwide
  exact HelperAvoidance.rect_avoiding hp hl Crt word bank.shape (squareBox bank.shape.U)
    (PadeNativeQuotient.axis G) M irr (hd.trans_le hslope) seeded hU (by omega) hslope hwt
    (fun _ => le_rfl) (squareBox_sum_le bank.shape.U) hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hpos

/-- Full-strength `Helper5` `not_two_common` on `squareBox bank.shape.U` directly from
`ZVol` `twoSlopes` (`d = 2, c = 0, v = 1`) surplus on `virtBank bank`! -/
theorem rect_helper_not_two_of_virt_surplus {h r : ℕ} (hp : 0 < h) (hl : h ≤ 131070)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (bank : P1_7.Bank)
    (hUeven : bank.shape.U % 2 = 0) (hr : P3_7_1.BankOK bank)
    (hU : bank.shape.U < p) (hwide : WidthGuard bank 179594 h r)
    (hsurp : P1_7.debit h (virtBank bank) < gain (virtBank bank).shape 179594 h r 2 0 1)
    {G H : Jet} (g : Irreducible G) (hi : Irreducible H) (cop : IsRelPrime G H)
    (gs : 0 < G.natDegree) (hs : 0 < H.natDegree) (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179594 h r - 1)
        (squareBox bank.shape.U), G ∣ Q)
    (allH : ∀ Q ∈ KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179594 h r - 1)
        (squareBox bank.shape.U), H ∣ Q) : False := by
  obtain ⟨MG⟩ := HelperPhysicalModel.exists_model Crt g gs
  obtain ⟨MH⟩ := HelperPhysicalModel.exists_model Crt hi hs
  have hjdG : G.natDegree ≤ jetDegree G := by
    have coef : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr g.ne_zero)
    have bound := (K1_14_2_2_2_1.jetDegree_le G _).1 le_rfl _ _ coef
    omega
  have hjdH : H.natDegree ≤ jetDegree H := by
    have coef : (H.coeff H.natDegree).coeff H.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hi.ne_zero)
    have bound := (K1_14_2_2_2_1.jetDegree_le H _).1 le_rfl _ _ coef
    omega
  have hsdG : 1 ≤ seedDegree G := by
    obtain ⟨j, i, hs'⟩ := gu
    have b := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have hw1 : 1 ≤ 131071 - h := by omega
  have hwt1 (F : Jet) (hFnz : F ≠ 0) (hFsl : 0 < F.natDegree) (hFjd : F.natDegree ≤ jetDegree F)
      (MF : HelperPhysicalModel.Model Crt F) :
      131071 - h - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) MF.raw := by
    have h1 := HelperWeightCap.weight_lower MF hFnz (131071 - h) (by omega)
    have h2 : (131071 - h - 1) * 1 ≤ (131071 - h - 1) * F.natDegree := Nat.mul_le_mul_left _ hFsl
    have h3 : (131071 - h - 1) * F.natDegree + F.natDegree = (131071 - h) * F.natDegree := by
      zify [hw1]; ring
    have h4 : (131071 - h) * F.natDegree ≤ (131071 - h) * jetDegree F := Nat.mul_le_mul_left _ hFjd
    omega
  have hwtGH : 2 * (131071 - h - 1) ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.mul MH).raw := by
    change _ ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) (MG.raw * MH.raw)
    rw [RawPhysicalDegree.weight_product _ _ MG.primitive.ne_zero MH.primitive.ne_zero]
    have hG := hwt1 G g.ne_zero gs hjdG MG
    have hH := hwt1 H hi.ne_zero hs hjdH MH
    omega
  have hdegGH : 2 + 0 ≤ jetDegree (G * H) := by
    rw [jetDegree_mul g.ne_zero hi.ne_zero]; omega
  have hslGH : 2 ≤ (G * H).natDegree := by
    rw [natDegree_mul g.ne_zero hi.ne_zero]; omega
  have hsdGH : 1 ≤ seedDegree (G * H) := by
    rw [seedDegree_mul g.ne_zero hi.ne_zero]; omega
  have hvirt := virt_positive_of_surplus bank hp hl (by decide : 0 < (2 : ℕ)) hsurp
  have hpos := rect_positive_of_virt_tri bank hUeven (PadeNativeQuotient.axis (G * H))
    (hsdGH.trans (seedDegree_le_axis_sum (G * H))) hvirt
  have hnz : 0 < cutoffCount bank.shape 179594 h r := (Nat.zero_le _).trans_lt hwide
  apply HelperAvoidance.rect_contradiction hp hl Crt word bank.shape (squareBox bank.shape.U)
    (PadeNativeQuotient.axis (G * H)) (MG.mul MH) (mul_ne_zero g.ne_zero hi.ne_zero)
    hdegGH hslGH hwtGH (fun _ => le_rfl) (squareBox_sum_le bank.shape.U) hr.moment.2 hnz hwide.le
    hr.nodes.le hr.moment.1 hpos
  intro W hW P inside
  apply HelperPrefix.product_power cop
  · exact RectangularHelperShift.common_power hp hW Crt word bank.shape (squareBox bank.shape.U)
      g gs gu hU allG P inside
  · exact RectangularHelperShift.common_power hp hW Crt word bank.shape (squareBox bank.shape.U)
      hi hs hu hU allH P inside

/-- Nonzero row in `rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179594 h r - 1)
(squareBox bank.shape.U)` directly from `ZVol` surplus on `virtBank bank`. -/
theorem rect_helper_nonzero_of_virt_surplus {h r d c v : ℕ} (hp : 0 < h) (hl : h ≤ 131070) (hd : 0 < d)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (bank : P1_7.Bank)
    (hUeven : bank.shape.U % 2 = 0) (hr : P3_7_1.BankOK bank)
    (hwide : WidthGuard bank 179594 h r)
    (hsurp : P1_7.debit h (virtBank bank) < gain (virtBank bank).shape 179594 h r d c v) :
    ∃ P ∈ KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179594 h r - 1)
        (squareBox bank.shape.U), P ≠ 0 := by
  have hvirt := virt_positive_of_surplus bank hp hl hd hsurp
  have hnz : 0 < cutoffCount bank.shape 179594 h r := (Nat.zero_le _).trans_lt hwide
  exact rect_nonzero_of_virt_positive hp hl Crt word bank hUeven hr hnz hwide.le
    ((Nat.le_add_right _ _).trans_lt hvirt)

/-- Swapping the two coordinates of a 2D seed box or lower bound vector. -/
def swapBox (U : Fin 2 → ℕ) : Fin 2 → ℕ := ![U 1, U 0]

private theorem swapBox_area (U : Fin 2 → ℕ) : KoalaRect.area (swapBox U) = KoalaRect.area U := by
  simp only [KoalaRect.area, swapBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

private theorem swapBox_sum (U : Fin 2 → ℕ) : swapBox U 0 + swapBox U 1 = U 0 + U 1 := by
  simp only [swapBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  omega

private theorem swapBox_debit (h nd pm : ℕ) (U : Fin 2 → ℕ) :
    KoalaRect.rectDebit h nd pm (swapBox U) = KoalaRect.rectDebit h nd pm U := by
  simp only [KoalaRect.rectDebit, swapBox_area, swapBox_sum]

private theorem swapBox_rectSlots (U w : Fin 2 → ℕ) (k : ℕ) :
    rectSlots (swapBox U) (swapBox w) k = rectSlots U w k := by
  unfold rectSlots
  have hiff : (∀ z : Fin 2, k * swapBox w z ≤ swapBox U z) ↔ (∀ z : Fin 2, k * w z ≤ U z) := by
    constructor <;> intro h z <;> fin_cases z
    · simpa [swapBox] using h 1
    · simpa [swapBox] using h 0
    · simpa [swapBox] using h 1
    · simpa [swapBox] using h 0
  by_cases h : ∀ z : Fin 2, k * w z ≤ U z
  · rw [if_pos (hiff.mpr h), if_pos h]
    simp only [KoalaRect.area, swapBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  · rw [if_neg (fun hs => h (hiff.mp hs)), if_neg h]

/-- Oriented sub-rectangle request `(long = U / 2, short = sh)` contained in `squareBox U`,
using pigeonhole `seed_req = (req.seed + 1) / 2`. -/
def subRectReq (req : Request) (sh : ℕ) : Request where
  bank := { req.bank with shape := { req.shape with U := req.shape.U / 2 + sh } }
  reserve := req.reserve
  jet := req.jet
  slope := req.slope
  weight := req.weight
  seed := (req.seed + 1) / 2

/-- Monotonicity of `rectEvaluated` from any sub-box `B ≤ B'` with `u ≤ U`. -/
theorem rectEvaluated_subbox_le {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {m B J u U W : ℕ} {b1 b2 : Fin 2 → ℕ} (hu : u ≤ U) (hb : ∀ z : Fin 2, b1 z ≤ b2 z) :
    KoalaRect.rectEvaluated Crt word ⟨m, B, J, u⟩ W b1 ≤
      KoalaRect.rectEvaluated Crt word ⟨m, B, J, U⟩ W b2 := by
  apply Submodule.span_mono
  apply Set.image_mono
  intro Q hQ
  refine ⟨K1_14_1.complete_mono (s := ⟨m, B, J, u⟩) (s' := ⟨m, B, J, U⟩) Crt word rfl rfl rfl hu le_rfl hQ.1, ?_⟩
  intro j i a e hz z
  exact (hQ.2 j i a e hz z).trans (hb z)

/-- Oriented sub-rectangle `(U / 2, sh)` avoidance contained inside `squareBox req.shape.U`,
directly from `PhysicalWindow.Cover (PhysicalWindow.Rectangle (subRectReq req sh) sh)`! -/
theorem rect_avoiding_of_subrect_cover {A : ℕ} (req : Request) (sh lo0 hi0 : ℕ) (ends : List ℕ)
    (hsh : sh ≤ req.shape.U / 2)
    (hr : P3_7_1.BankOK req.bank) (hsl : req.slope = 1)
    (hJ : req.shape.J < 131071 - hi0) (hU : req.shape.U < p) (hloPos : 0 < lo0) (hhiMax : hi0 ≤ 131070)
    (hres : 2 * req.reserve ≤ req.shape.B)
    (hw : WidthGuard req.bank A lo0 req.reserve)
    (hcov : Cover (Research6969.PhysicalWindowA.Rectangle A (subRectReq req sh) sh) hi0 lo0 ends)
    {h : ℕ} (lo : lo0 ≤ h) (hi : h ≤ hi0)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G)
    (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hdeg : req.jet ≤ jetDegree G)
    (hwt : req.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hseed : req.seed ≤ seedDegree G) :
    ∃ Q ∈ KoalaRect.rectEvaluated Crt word req.shape ((Research6969.PhysicalWindowA.top A req h) - 1) (squareBox req.shape.U), ¬ G ∣ Q := by
  obtain ⟨a, b, ha, hb, _, hrect⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := HelperSource.width_at_height req.bank A lo0 h req.reserve lo (by omega) hres hw
  have hnz : 0 < (Research6969.PhysicalWindowA.top A req h) := (Nat.zero_le _).trans_lt hwide
  have hUsub : req.shape.U / 2 + sh ≤ req.shape.U := by omega
  have hpos := Research6969.PhysicalWindowA.rectangle_positive A (subRectReq req sh) sh hp ha hb
    (hJ.trans_le (by omega)) (by dsimp [subRectReq]; omega) hrect
  have haxSum := hseed.trans (seedDegree_le_axis_sum G)
  have hbox0 : HelperWindowIntervals.box (req.shape.U / 2 + sh) sh 0 = req.shape.U / 2 := by
    simp [HelperWindowIntervals.box]
  have hbox1 : HelperWindowIntervals.box (req.shape.U / 2 + sh) sh 1 = sh := by
    simp [HelperWindowIntervals.box]
  have hsum : HelperWindowIntervals.box (req.shape.U / 2 + sh) sh 0 +
      HelperWindowIntervals.box (req.shape.U / 2 + sh) sh 1 ≤ req.shape.U / 2 + sh := by
    rw [hbox0, hbox1]
  by_cases h1 : (req.seed + 1) / 2 ≤ PadeNativeQuotient.axis G 1
  · have hlow : ∀ z : Fin 2, HelperWindowIntervals.axis ((req.seed + 1) / 2) z ≤ PadeNativeQuotient.axis G z := by
      intro z; fin_cases z
      · simp [HelperWindowIntervals.axis]
      · simpa [HelperWindowIntervals.axis] using h1
    obtain ⟨Q, hQmem, hQndvd⟩ := HelperAvoidance.rect_avoiding hp hl Crt word (subRectReq req sh).shape
      (HelperWindowIntervals.box (req.shape.U / 2 + sh) sh) (HelperWindowIntervals.axis ((req.seed + 1) / 2))
      M irr sl us (hUsub.trans_lt hU) hdeg (hsl ▸ sl) hwt hlow hsum hr.moment.2 hnz hwide.le
      hr.nodes.le hr.moment.1 hpos
    refine ⟨Q, rectEvaluated_subbox_le Crt word hUsub (fun z => ?_) hQmem, hQndvd⟩
    fin_cases z
    · simp [hbox0, squareBox]
    · simp [hbox1, squareBox]; omega
  · have h0 : (req.seed + 1) / 2 ≤ PadeNativeQuotient.axis G 0 := by omega
    have hlow : ∀ z : Fin 2, swapBox (HelperWindowIntervals.axis ((req.seed + 1) / 2)) z ≤ PadeNativeQuotient.axis G z := by
      intro z; fin_cases z
      · simpa [swapBox, HelperWindowIntervals.axis] using h0
      · simp [swapBox, HelperWindowIntervals.axis]
    have hpos' : KoalaRect.rectDebit h req.bank.nodeRows req.bank.poleMoment
          (swapBox (HelperWindowIntervals.box (req.shape.U / 2 + sh) sh)) +
        ∑ W ∈ range ((Research6969.PhysicalWindowA.top A req h)),
          debitAt req.shape h ((Research6969.PhysicalWindowA.top A req h)) W req.jet req.slope req.weight
            (rectSlots (swapBox (HelperWindowIntervals.box (req.shape.U / 2 + sh) sh))
              (swapBox (HelperWindowIntervals.axis ((req.seed + 1) / 2)))) <
        KoalaRect.area (swapBox (HelperWindowIntervals.box (req.shape.U / 2 + sh) sh)) *
          shapeSum req.shape (fun q j => (Research6969.PhysicalWindowA.top A req h) + j - q * (131071 - h)) := by
      rw [swapBox_debit, swapBox_area]
      have hsr : ∀ W, debitAt req.shape h ((Research6969.PhysicalWindowA.top A req h)) W req.jet req.slope req.weight
            (rectSlots (swapBox (HelperWindowIntervals.box (req.shape.U / 2 + sh) sh))
              (swapBox (HelperWindowIntervals.axis ((req.seed + 1) / 2)))) =
          debitAt req.shape h ((Research6969.PhysicalWindowA.top A req h)) W req.jet req.slope req.weight
            (rectSlots (HelperWindowIntervals.box (req.shape.U / 2 + sh) sh)
              (HelperWindowIntervals.axis ((req.seed + 1) / 2))) := by
        intro W; congr 1; funext k; exact swapBox_rectSlots _ _ k
      simp_rw [hsr]
      exact hpos
    obtain ⟨Q, hQmem, hQndvd⟩ := HelperAvoidance.rect_avoiding hp hl Crt word (subRectReq req sh).shape
      (swapBox (HelperWindowIntervals.box (req.shape.U / 2 + sh) sh))
      (swapBox (HelperWindowIntervals.axis ((req.seed + 1) / 2)))
      M irr sl us (hUsub.trans_lt hU) hdeg (hsl ▸ sl) hwt hlow (by rw [swapBox_sum]; exact hsum)
      hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hpos'
    refine ⟨Q, rectEvaluated_subbox_le Crt word hUsub (fun z => ?_) hQmem, hQndvd⟩
    fin_cases z
    · simp [swapBox, hbox1, squareBox]; omega
    · simp [swapBox, hbox0, squareBox]

end
end Koala6978.RectHelper
