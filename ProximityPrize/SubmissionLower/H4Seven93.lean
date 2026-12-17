/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.H4Helper93
import ProximityPrize.SubmissionLower.H4Mass93

/- Codex GPT-6 math lane, using the q280 payment ledger and the directional
   degree argument of gunjoh001 8991a39f (Apache-2.0). Use the whole
   unbalanced box. The short side carries no assumed directional degree.
   A positive total degree still removes a strip from the other side. -/
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.H4Seven93
noncomputable section
open Finset Polynomial Module
open K1 (I p)
open K1_14 (L FX Jet)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Layer89.Tier93 (Tile Above grade)
open Research6966
open Research6966.HelperAvoidance (debitAt power)
open Research6969.PhysicalWindow (covered)
open Oct86 (byAxis area_axis debit_axis rectRankFloor)
open KoalaRect (rectEvaluated)
open H4Helper93 (bank bank_ok box rowsAt legal_width)
open PadeNativeQuotient (axis)

private abbrev probe (d : ℕ) : Tile :=
  ⟨⟨bank,144957⟩,59,59,⟨0,0,0⟩,⟨7,1,d⟩,0,67984,144957⟩

private theorem seven {h d start : ℕ} {ends : List ℕ}
    (data : (probe d).validate 2669 start ends = true)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (lo : 2412 ≤ h) (first : start ≤ h) (hi : h ≤ 2669)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (slope : 0 < G.natDegree) (div : ∀ P ∈ rowsAt Crt word, G ∣ P)
    (jet : 7 ≤ jetDegree G) : seedDegree G < d := by
  let w := probe d
  obtain ⟨l,r,lh,hr,rl,cell⟩ := covered (Tile.cover data) first hi
  have small : bank.shape.J < 131071 - 2669 := by decide
  have narrow : w.b.J < 131071 - r := small.trans_le (Nat.sub_le_sub_left rl _)
  have mar : w.margin h := w.gt (by omega) lh hr narrow (show 0 < 1 by decide) cell
  by_contra! seed
  have gp : Above w.test (grade G) := ⟨jet,slope,seed⟩
  have ep : Above w.base (grade (1 : Jet)) :=
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have pos : 0 < h := by omega
  have size : bank.shape.U < p := by decide
  have cost (W : ℕ) (hm : W ∈ range (w.top h)) :
      finrank FX (rectEvaluated Crt word w.b W box) ≤
        debitAt w.box h (w.top h) W w.a w.j w.wt w.count := by
    apply Tile.compressed (w:=w) (i:=(1 : Fin 2)) (k:=power (w.top h) h W)
      (Crt:=Crt) (word:=word) pos hi one_ne_zero ir.ne_zero ep gp
      (show w.xseed ≤ axis G 1 from Nat.zero_le _) (Nat.zero_le _)
    intro P hp
    rw [one_pow, one_mul]
    exact RectangularHelperShift.common_power pos (show W < w.top h from mem_range.mp hm)
      Crt word bank.shape box ir slope uses size div P hp
  have hw := legal_width lo hi
  have hn : 0 < w.top h := (Nat.zero_le _).trans_lt hw
  have fit : K1_14_1.rawWidthCond h w.b (w.top h - 1) := by
    intro q hq j _
    rw [Nat.sub_add_cancel hn]
    exact (Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right _ j))
  have cap : ∀ z, box z ≤ w.b.U := by change ∀ z, box z ≤ bank.shape.U; decide
  have floor := rectRankFloor pos (show h ≤ 131070 by omega) (by change h < 2130706433; omega)
    Crt word w.b (w.top h-1) (byAxis 1 67984 144957) cap bank_ok.moment.2
    fit bank_ok.nodes.le bank_ok.moment.1
  rw [Nat.sub_add_cancel hn,area_axis,debit_axis] at floor
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) mar

theorem seed_lt_eighteen {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (slope : 0 < G.natDegree) (div : ∀ P ∈ rowsAt Crt word, G ∣ P)
    (jet : 7 ≤ jetDegree G) : seedDegree G < 18 :=
  seven (ends:=[2424,2474,2666,2669]) (start:=2412) (d:=18)
    (by decide +kernel) Crt word (by omega) lo hi ir uses slope div jet

#print axioms seed_lt_eighteen
end
end Koala6978.Band78A1.H4Seven93
