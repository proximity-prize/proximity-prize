import ProximityPrize.SubmissionLower.Band2581_RescueSrc
import ProximityPrize.SubmissionLower.Z6969Pack0590

set_option Elab.async true
-- merged module: Band2581_WideData
section
set_option autoImplicit true
set_option Elab.async true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6978.Band2581.WideData

open _root_.Lower6960 _root_.Research6969
open _root_.Research6969.TransitionBanks
open Koala6978.Band2581.Helper5 (helperBank helperReserve)
open K1 (p)
open K1_14 (Shape)
open Lower6960.HelperSource
open HelperPrefix (timesShape)
open P1_7_4 (ODEGuard)

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2581
abbrev lastHeight : ℕ := 2733
abbrev agreement : ℕ := 179662

abbrev bankwideFree0 := Research6969.TransitionBanks.bank5 968
theorem wideFree0 : Research6969.TransitionSources.Free 2581 0 bankwideFree0 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2581 = 2405798245263 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 0 bankwideFree0) 2582 = 2556982014801 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank5 968, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree1 := Research6969.TransitionBanks.bank13 1061
theorem wideFree1 : Research6969.TransitionSources.Free 2581 1 bankwideFree1 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2581 = 3988595984076 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 1 bankwideFree1) 2582 = 4232521285218 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank13 1061, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree2 := Research6969.TransitionBanks.bank18 1167
theorem wideFree2 : Research6969.TransitionSources.Free 2581 2 bankwideFree2 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2581 = 5980085276032 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 2 bankwideFree2) 2582 = 6338968809264 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank18 1167, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree3 := Research6969.TransitionBanks.bank25 1260
theorem wideFree3 : Research6969.TransitionSources.Free 2581 3 bankwideFree3 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2581 = 9176835010694 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 3 bankwideFree3) 2582 = 9719942463673 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank25 1260, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree4 := Research6969.TransitionBanks.bank32 1370
theorem wideFree4 : Research6969.TransitionSources.Free 2581 4 bankwideFree4 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2581 = 13726175672208 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 4 bankwideFree4) 2582 = 14520519778992 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank32 1370, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree5 := Research6969.TransitionBanks.bank42 1565
theorem wideFree5 : Research6969.TransitionSources.Free 2581 6 bankwideFree5 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2581 = 25307749152279 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 6 bankwideFree5) 2582 = 26761670475903 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank42 1565, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree6 := Research6969.TransitionBanks.bank50 1778
theorem wideFree6 : Research6969.TransitionSources.Free 2581 8 bankwideFree6 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2581 = 44592081277188 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 8 bankwideFree6) 2582 = 47114865436596 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank50 1778, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree7 := Research6969.TransitionBanks.bank52 2051
theorem wideFree7 : Research6969.TransitionSources.Free 2581 10 bankwideFree7 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2581 = 69967121385024 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 10 bankwideFree7) 2582 = 73857102118848 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank52 2051, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree8 := Research6969.TransitionBanks.bank62 2540
theorem wideFree8 : Research6969.TransitionSources.Free 2581 14 bankwideFree8 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2581 = 167801127777822 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 14 bankwideFree8) 2582 = 176965582248609 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank62 2540, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree9 := Research6969.TransitionBanks.bank65 4145
theorem wideFree9 : Research6969.TransitionSources.Free 2581 20 bankwideFree9 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2581 = 534320191294704 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree9) 2582 = 563310736969176 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank65 4145, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree10 := Research6969.TransitionBanks.bank106 2903
theorem wideFree10 : Research6969.TransitionSources.Free 2581 20 bankwideFree10 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2581 = 671556706082328 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 20 bankwideFree10) 2582 = 706278053035896 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank106 2903, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree11 := Research6969.TransitionBanks.bank93 7166
theorem wideFree11 : Research6969.TransitionSources.Free 2581 30 bankwideFree11 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2581 = 3039980349908700 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 30 bankwideFree11) 2582 = 3199925287736136 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank93 7166, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree12 := Research6969.TransitionBanks.bank159 4893
theorem wideFree12 : Research6969.TransitionSources.Free 2581 40 bankwideFree12 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2581 = 8244550269543000 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree12) 2582 = 8656918625757720 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank159 4893, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree13 := Research6969.TransitionBanks.bank123 9415
theorem wideFree13 : Research6969.TransitionSources.Free 2581 40 bankwideFree13 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2581 = 9903040378021736 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 40 bankwideFree13) 2582 = 10413215901893992 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank123 9415, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree14 := Research6969.TransitionBanks.bank147 14250
theorem wideFree14 : Research6969.TransitionSources.Free 2581 60 bankwideFree14 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2581 = 59591569899526266 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree14) 2582 = 62581347164232722 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank147 14250, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree15 := Research6969.TransitionBanks.bank199 6772
theorem wideFree15 : Research6969.TransitionSources.Free 2581 60 bankwideFree15 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2581 = 48833711822835888 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 60 bankwideFree15) 2582 = 51223692076386336 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank199 6772, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree16 := Research6969.TransitionBanks.bank198 12309
theorem wideFree16 : Research6969.TransitionSources.Free 2581 81 bankwideFree16 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2581 = 137386208675860585 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 81 bankwideFree16) 2582 = 144128190892332410 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank198 12309, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree17 := Research6969.TransitionBanks.bank206 19399
theorem wideFree17 : Research6969.TransitionSources.Free 2581 100 bankwideFree17 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2581 = 469449557914178900 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 100 bankwideFree17) 2582 = 492379834015258300 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank206 19399, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree18 := Research6969.TransitionBanks.bank230 14545
theorem wideFree18 : Research6969.TransitionSources.Free 2581 121 bankwideFree18 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2581 = 812070696801183904 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree18) 2582 = 851201806498276940 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank230 14545, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree19 := Research6969.TransitionBanks.bank230 14545
theorem wideFree19 : Research6969.TransitionSources.Free 2581 121 bankwideFree19 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2581 = 812070696801183904 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 121 bankwideFree19) 2582 = 851201806498276940 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank230 14545, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [lo]; decide
  · rw [lo, hi]; decide
abbrev bankwideFree20 := Research6969.TransitionBanks.bank256 18393
theorem wideFree20 : Research6969.TransitionSources.Free 2581 182 bankwideFree20 := by
  have lo : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2581 = 8912384018351645376 := by decide +kernel
  have hi : Research6969.TransitionArithmetic.value (Research6969.TransitionSources.request 182 bankwideFree20) 2582 = 9336500423492441352 := by decide +kernel
  refine ⟨Research6969.TransitionBanks.rank256 18393, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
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

end Koala6978.Band2581.WideData

end

-- merged module: Band2581_Wide
section
set_option autoImplicit true
set_option Elab.async true
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace Koala6978.Band2581.Wide
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band2581.WideData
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
    (lo : 2581 ≤ h) (hi : h ≤ 2733) (i : Fin count) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P ≠ 0 :=
  (free_checked i).row Crt word ((by decide : 0 < 2581).trans_le lo) lo (hi.trans (by decide))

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
  p * 56 + (3 * (133804 * 56) ^ 2 * (262144 - 133804) ^ 3) / (179662 - 133804) ^ 3

theorem affine_roots {u deleted} {M : Model u deleted} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ) (hi : M.overhead.toNat ≤ 2733)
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
    (by decide) 133804 (by omega) (by decide) (by decide) (by decide) (by decide) own

end
end Koala6978.Band2581.Wide

end
