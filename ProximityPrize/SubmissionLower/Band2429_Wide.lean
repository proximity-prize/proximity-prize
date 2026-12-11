import ProximityPrize.SubmissionLower.Band2429_RescueSrc
import ProximityPrize.SubmissionLower.Z6969Pack0590

set_option Elab.async true
-- merged module: Band2429_WideData
section
set_option autoImplicit true
set_option Elab.async true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6978.Band2429.WideData

open _root_.Lower6960 _root_.Research6969
open _root_.Research6969.TransitionBanks
open Koala6978.Band2429.Helper5 (helperBank helperReserve)
open K1 (p)
open K1_14 (Shape)
open Lower6960.HelperSource
open HelperPrefix (timesShape)
open P1_7_4 (ODEGuard)

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2429
abbrev lastHeight : ℕ := 2580
abbrev agreement : ℕ := 179662

abbrev bankwideFree0 := Research6969.TransitionBanks.bank5 1428
theorem wideFree0 : Research6969.TransitionSources.Free 2429 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2429 = 5173429982097 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2430 = 5522658150555 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank5 1428, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree1 := Research6969.TransitionBanks.bank13 1536
theorem wideFree1 : Research6969.TransitionSources.Free 2429 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2429 = 8235884186992 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2430 = 8778573781634 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank13 1536, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree2 := Research6969.TransitionBanks.bank18 1698
theorem wideFree2 : Research6969.TransitionSources.Free 2429 2 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2429 = 12456918076842 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2430 = 13263514252640 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank18 1698, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree3 := Research6969.TransitionBanks.bank25 1802
theorem wideFree3 : Research6969.TransitionSources.Free 2429 3 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2429 = 18564902241168 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2430 = 19744340017230 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank25 1802, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree4 := Research6969.TransitionBanks.bank32 1945
theorem wideFree4 : Research6969.TransitionSources.Free 2429 4 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2429 = 27362172290040 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2430 = 29062201206024 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank32 1945, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree5 := Research6969.TransitionBanks.bank42 2223
theorem wideFree5 : Research6969.TransitionSources.Free 2429 6 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2429 = 51031096162024 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2430 = 54146434983080 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank42 2223, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree6 := Research6969.TransitionBanks.bank50 2529
theorem wideFree6 : Research6969.TransitionSources.Free 2429 8 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2429 = 90536649025570 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2430 = 95957522983410 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank50 2529, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree7 := Research6969.TransitionBanks.bank52 3020
theorem wideFree7 : Research6969.TransitionSources.Free 2429 10 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2429 = 151150106659488 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2430 = 160107410908320 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank52 3020, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree8 := Research6969.TransitionBanks.bank62 3827
theorem wideFree8 : Research6969.TransitionSources.Free 2429 14 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2429 = 381032084817384 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2430 = 403129742773230 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank62 3827, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree9 := Research6969.TransitionBanks.bank65 8429
theorem wideFree9 : Research6969.TransitionSources.Free 2429 20 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2429 = 2208475691807760 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2430 = 2335814223283080 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank65 8429, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree10 := Research6969.TransitionBanks.bank106 3881
theorem wideFree10 : Research6969.TransitionSources.Free 2429 20 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2429 = 1188749867259918 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2430 = 1254668296692006 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank106 3881, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree11 := Research6969.TransitionBanks.bank93 23317
theorem wideFree11 : Research6969.TransitionSources.Free 2429 30 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2429 = 32153418410805951 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2430 = 33952266671210973 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank93 23317, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree12 := Research6969.TransitionBanks.bank159 6518
theorem wideFree12 : Research6969.TransitionSources.Free 2429 40 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2429 = 14662428946042560 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2430 = 15439866834149280 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank159 6518, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree13 := Research6969.TransitionBanks.bank123 33532
theorem wideFree13 : Research6969.TransitionSources.Free 2429 40 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2429 = 125594578037981974 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2430 = 132469361680552830 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank123 33532, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree14 := Research6969.TransitionBanks.bank147 61582
theorem wideFree14 : Research6969.TransitionSources.Free 2429 60 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2429 = 1112727913801642002 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2430 = 1172048697500317620 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank147 61582, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree15 := Research6969.TransitionBanks.bank199 8813
theorem wideFree15 : Research6969.TransitionSources.Free 2429 60 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2429 = 82579277598738336 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2430 = 86879778176493120 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank199 8813, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree16 := Research6969.TransitionBanks.bank198 22197
theorem wideFree16 : Research6969.TransitionSources.Free 2429 81 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2429 = 446134589364510497 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2430 = 469428341205886722 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank198 22197, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree17 := Research6969.TransitionBanks.bank206 52079
theorem wideFree17 : Research6969.TransitionSources.Free 2429 100 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2429 = 3381252917559991320 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2430 = 3556839913601171400 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank206 52079, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree18 := Research6969.TransitionBanks.bank230 21349
theorem wideFree18 : Research6969.TransitionSources.Free 2429 121 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2429 = 1747995960276364400 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2430 = 1837569327098334900 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank230 21349, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree19 := Research6969.TransitionBanks.bank230 21349
theorem wideFree19 : Research6969.TransitionSources.Free 2429 121 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2429 = 1747995960276364400 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2430 = 1837569327098334900 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank230 21349, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree20 := Research6969.TransitionBanks.bank256 23266
theorem wideFree20 : Research6969.TransitionSources.Free 2429 182 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2429 = 14270378516112702844 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2430 = 14991438879533163384 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank256 23266, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide

def reserve (i : Fin count) : ℕ := ![0, 1, 2, 3, 4, 6, 8, 10, 14, 20, 20, 30, 40, 40, 60, 60, 81, 100, 121, 121, 182] i
def bank (i : Fin count) : P1_7.Bank := ![bankwideFree0, bankwideFree1, bankwideFree2, bankwideFree3, bankwideFree4, bankwideFree5, bankwideFree6, bankwideFree7, bankwideFree8, bankwideFree9, bankwideFree10, bankwideFree11, bankwideFree12, bankwideFree13, bankwideFree14, bankwideFree15, bankwideFree16, bankwideFree17, bankwideFree18, bankwideFree19, bankwideFree20] i
def helperIdx (i : Fin count) : Fin 5 := ![0, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 3, 4, 4, 3, 4] i
def copies (i : Fin count) : ℕ := ![1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 1, 4, 2, 2, 6, 3] i

theorem free_checked (i : Fin count) : TransitionSources.Free firstHeight (reserve i) (bank i) := by
  fin_cases i
  · exact wideFree0
  · exact wideFree1
  · exact wideFree2
  · exact wideFree3
  · exact wideFree4
  · exact wideFree5
  · exact wideFree6
  · exact wideFree7
  · exact wideFree8
  · exact wideFree9
  · exact wideFree10
  · exact wideFree11
  · exact wideFree12
  · exact wideFree13
  · exact wideFree14
  · exact wideFree15
  · exact wideFree16
  · exact wideFree17
  · exact wideFree18
  · exact wideFree19
  · exact wideFree20

def cutoff (h : ℕ) (i : Fin count) : ℕ :=
  cutoffCount (bank i).shape agreement h (reserve i) - 1

theorem cutoff_fit {h : ℕ} (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (i : Fin count) :
    cutoff h i + 2 * h * reserve i < (bank i).shape.m * agreement := by
  have cert := free_checked i
  have hw := width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width
  exact FreeSource.buffered_fit (bank i) agreement h (reserve i) hw

theorem copies_fit (i : Fin count) :
    reserve i + 1 ≤ copies i * (helperReserve (helperIdx i) + 1) := by
  fin_cases i <;> decide

def terminalShape : Shape := ⟨3000, 4184, 900, 530820⟩

theorem reserve_small (i : Fin count) : reserve i < K1.p := by
  fin_cases i <;> decide +kernel

def freeShape (i : Fin 21) : Shape := (bank i).shape
def movingShape (i : Fin 21) : Shape := timesShape (copies i) (helperBank (helperIdx i)).shape
def introIndices : List (Fin 21) := [1, 2, 3, 4, 5, 6, 7, 8]
def contentLimit : ℕ := (K1.p + 1) * (freeShape 0).U

theorem free_ode_guard (i : Fin 21) : ODEGuard (freeShape i).B (freeShape i).J := by
  fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩

theorem free_seed_small (i : Fin 21) : (freeShape i).U < K1.p := by
  fin_cases i <;> decide +kernel

theorem reserve_pos {i : Fin 21} (hi : 0 < i.val) : 0 < reserve i := by
  have checks (j : Fin 21) : (j.val = 0) ∨ 0 < reserve j := by
    fin_cases j <;> decide +kernel
  exact (checks i).resolve_left (by omega)

end Koala6978.Band2429.WideData

end

-- merged module: Band2429_Wide
section
set_option autoImplicit true
set_option Elab.async true
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace Koala6978.Band2429.Wide
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band2429.WideData
open K1 (I K p)
open K1_14 (L Shape Jet atX graphEval jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface)
open Far6969RescueGeometry (Model Family)
open scoped Classical

theorem free_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2429 ≤ h) (hi : h ≤ 2580) (i : Fin count) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P ≠ 0 :=
  (free_checked i).row Crt word ((by decide : 0 < 2429).trans_le lo) lo (hi.trans (by decide))

def TerminalFits (s : Shape) : Prop :=
  0 < s.m ∧ s.B ≤ terminalShape.B ∧ s.J ≤ terminalShape.J ∧ s.U ≤ terminalShape.U

def TerminalPass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (J : Ideal Ambient) : Prop :=
  ∀ s, TerminalFits s → ∀ P ∈ evaluated Crt w s (s.m * 179662 - 1), toJet P ∈ J

theorem terminal_failure {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass Crt w J) :
    ∃ (s : Shape) (P : Jet), 0 < s.m ∧ P ∈ evaluated Crt w s (s.m * 179662 - 1) ∧
      RowCaps P terminalShape ∧ toJet P ∉ J := by
  classical
  unfold TerminalPass at failed
  push Not at failed
  obtain ⟨s, ⟨sm, sb, sj, su⟩, P, inside, proper⟩ := failed
  refine ⟨s, P, sm, inside, ?_, proper⟩
  intro j i nz
  obtain ⟨b, v, u⟩ := evaluated_shape Crt w inside j i nz
  exact ⟨b.trans sb, v.trans sj, u.trans su⟩

def SurfacePass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I → L) (q : Surface) : Prop :=
  ∀ s, TerminalFits s → ∀ P ∈ evaluated Crt w s (s.m * 179662 - 1), P ∈ q.asIdeal

abbrev affineFee : ℕ :=
  p * 56 + (3 * (133651 * 56) ^ 2 * (262144 - 133651) ^ 3) / (179662 - 133651) ^ 3

theorem affine_roots {u deleted} {M : Model u deleted} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ) (hi : M.overhead.toNat ≤ 2580)
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1) (affine : jetDegree G = 1)
    (width : seedDegree G ≤ 56) (roots : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ affineFee := by
  obtain ⟨graph, N, gp, eq, deg⟩ := HelperGraph.of_prime prime slope
  let ev (γ : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label γ)) (atX (F.scalar γ)))
    (atX (F.scalar γ).derivative)
  let q (γ : K) : Surface := ⟨RingHom.ker (ev γ), RingHom.ker_isPrime _⟩
  have own : NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z, mem_image.mpr ⟨z, hz, rfl⟩, ?_, fun _ h => h⟩
    rw [eq]
    exact roots z hz
  have cap j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) 56 := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [← Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans ((K1_14_2_2_2_1.seedDegree_le G 56).mp width j i)
  exact NativeAffineTariff.price_floor F sub N gp (deg.trans affine) 56 (by decide) cap
    (by decide) 133651 (by omega) (by decide) (by decide) (by decide) (by decide) own

end
end Koala6978.Band2429.Wide

end
