/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.GateMath93

/-!
Late-stage supplies at agreement 179506. The source layout
comes from gunjoh001's Apache-2.0 submission
8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The replacement source ranges and
thresholds are the campaign arithmetic in math92-gates.log, by Codex GPT-6.
-/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.H4Aux93

open Polynomial
open K1 (I p)
open K1_14 (L Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le)
open K1_14_2_2_4 (pairCap)
open P1_7_4_1 (ownShape)
open Research6966
open Research6969.PhysicalWindow (Cover)
open Lower6960.HelperSource (WidthGuard)
open GateMath93 (Check93 cover93 request93 Supply)
open Koala6978.Band78A1.Banks (bank_ok_fast)

private theorem jet_ge_slope {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have c : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (jetDegree_le G _).1 le_rfl _ _ c
  omega

private theorem produceRect {bank : P1_7.Bank} {r a b d x y start : ℕ} {ends : List ℕ}
    (cert : Cover (Check93 (request93 bank r a b d) x y) 2669 start ends)
    (good : P3_7_1.BankOK bank) (xy : x ≤ y) (axes : y ≤ bank.shape.U)
    (narrow : bank.shape.J < 131071 - 2669) (small : bank.shape.U < p)
    (push : 2 * r ≤ bank.shape.B) (width : WidthGuard bank 179506 start r)
    (positive : 0 < b) (startPos : 0 < start) {h : ℕ} (lo : start ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (degree : a ≤ jetDegree G ∧ b ≤ G.natDegree ∧ d ≤ seedDegree G) :
    Supply bank r Crt word G := by
  obtain ⟨ja,jb,seed⟩ := degree
  have slope := positive.trans_le jb
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt ir slope
  have order := jet_ge_slope ir.ne_zero
  have w := HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have ge := Nat.mul_le_mul_right (jetDegree G) (by omega : 128402 ≤ 131071-h)
  have physical : 128401*a ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw :=
    (Nat.mul_le_mul_left 128401 ja).trans (by omega)
  exact GateMath93.avoiding (request93 bank r a b d) x y start 2669 ends xy axes cert
    good narrow small push width positive lo hi (by omega) (by omega) Crt word M ir slope uses
    ja jb physical seed

private theorem produce {bank : P1_7.Bank} {r a b d x : ℕ} {ends : List ℕ}
    (cert : Cover (Check93 (request93 bank r a b d) x x) 2669 2412 ends)
    (good : P3_7_1.BankOK bank) (axes : x ≤ bank.shape.U)
    (narrow : bank.shape.J < 131071 - 2669) (small : bank.shape.U < p)
    (push : 2 * r ≤ bank.shape.B) (width : WidthGuard bank 179506 2412 r)
    (positive : 0 < b) {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (degree : a ≤ jetDegree G ∧ b ≤ G.natDegree ∧ d ≤ seedDegree G) :
    Supply bank r Crt word G :=
  produceRect cert good le_rfl axes narrow small push width positive (by decide) lo hi
    Crt word ir uses degree

private theorem positive_seed {G : Jet} (uses : UsesSeed G) : 1 ≤ seedDegree G := by
  obtain ⟨j,i,nonzero⟩ := uses
  have := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
  omega

private theorem aux {bank:P1_7.Bank} {r x b c w n q:ℕ}
    (good:P3_7_1.BankOK bank) (axes:x≤bank.shape.U)
    (narrow:bank.shape.J<131071-2669) (small:bank.shape.U<p)
    (push:2*r≤bank.shape.B) (width:WidthGuard bank 179506 2412 r)
    (price:∀ a d:ℕ,d≤a→0<d→w*n<q*(a*1120+d*3987)→b≤a ∨ (c≤a ∧ 2≤d) ∨ 3≤d)
    {e₀ e₁ e₂:List ℕ}
    (ca:Cover (Check93 (request93 bank r b 1 1) x x) 2669 2412 e₀)
    (cb:Cover (Check93 (request93 bank r c 2 1) x x) 2669 2412 e₁)
    (cc:Cover (Check93 (request93 bank r 3 3 1) x x) 2669 2412 e₂)
    {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:I→L)
    {G:Jet} (ir:Irreducible G) (uses:UsesSeed G) (sl:0<G.natDegree)
    (big:w*n<q*(jetDegree G*1120+G.natDegree*3987)) : Supply bank r Crt word G := by
  have ba:=jet_ge_slope ir.ne_zero
  have seed:=positive_seed uses
  rcases price _ _ ba sl big with a|⟨a,d⟩|d
  · exact produce ca good axes narrow small push width (by decide) lo hi Crt word ir uses ⟨a,sl,seed⟩
  · exact produce cb good axes narrow small push width (by decide) lo hi Crt word ir uses ⟨a,d,seed⟩
  · exact produce cc good axes narrow small push width (by decide) lo hi Crt word ir uses ⟨d.trans ba,d,seed⟩

abbrev s22Bank : P1_7.Bank := ⟨⟨705,979,218,74858⟩,10787117858816,25943822303⟩
abbrev s23Bank : P1_7.Bank := ⟨⟨2146,2984,659,277281⟩,301304682905600,2212257161369⟩
abbrev s24Bank : P1_7.Bank := ⟨⟨1325,1843,411,267213⟩,71559009009664,324920490933⟩

theorem s22Good : P3_7_1.BankOK s22Bank :=
  bank_ok_fast 705 979 218 74858 10787117858816 25943822303 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)
theorem s23Good : P3_7_1.BankOK s23Bank :=
  bank_ok_fast 2146 2984 659 277281 301304682905600 2212257161369 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)
theorem s24Good : P3_7_1.BankOK s24Bank :=
  bank_ok_fast 1325 1843 411 267213 71559009009664 324920490933 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem s22Wide : WidthGuard s22Bank 179506 2412 19 := by unfold WidthGuard;decide +kernel
theorem s23Wide : WidthGuard s23Bank 179506 2412 80 := by unfold WidthGuard;decide +kernel
theorem s24Wide : WidthGuard s24Bank 179506 2412 43 := by unfold WidthGuard;decide +kernel

theorem s22Supply {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:I→L)
    {G:Jet} (ir:Irreducible G) (uses:UsesSeed G) (sl:0<G.natDegree)
    (big:153*292<3*(jetDegree G*1120+G.natDegree*3987)) : Supply s22Bank 19 Crt word G :=
  aux (x:=52932) (b:=10) (c:=7) (w:=153) (n:=292) (q:=3)
    (e₀:=[2498,2669]) (e₁:=[2438,2555,2669]) (e₂:=[2669])
    s22Good (by decide) (by decide) (by decide) (by decide) s22Wide (by intros;omega)
    (cover93 (by decide +kernel)) (cover93 (by decide +kernel)) (cover93 (by decide +kernel))
    lo hi Crt word ir uses sl big

theorem s23Supply {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:I→L)
    {G:Jet} (ir:Irreducible G) (uses:UsesSeed G) (sl:0<G.natDegree)
    (big:227*266<4*(jetDegree G*1120+G.natDegree*3987)) : Supply s23Bank 80 Crt word G :=
  aux (x:=196067) (b:=10) (c:=7) (w:=227) (n:=266) (q:=4)
    (e₀:=[2478,2669]) (e₁:=[2433,2519,2669]) (e₂:=[2667,2669])
    s23Good (by decide) (by decide) (by decide) (by decide) s23Wide (by intros;omega)
    (cover93 (by decide +kernel)) (cover93 (by decide +kernel)) (cover93 (by decide +kernel))
    lo hi Crt word ir uses sl big

theorem s24Supply {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:I→L)
    {G:Jet} (ir:Irreducible G) (uses:UsesSeed G) (sl:0<G.natDegree)
    (big:230*240<4*(jetDegree G*1120+G.natDegree*3987)) : Supply s24Bank 43 Crt word G :=
  aux (x:=188948) (b:=9) (c:=6) (w:=230) (n:=240) (q:=4)
    (e₀:=[2435,2531,2669]) (e₁:=[2435,2531,2669]) (e₂:=[2669])
    s24Good (by decide) (by decide) (by decide) (by decide) s24Wide (by intros;omega)
    (cover93 (by decide +kernel)) (cover93 (by decide +kernel)) (cover93 (by decide +kernel))
    lo hi Crt word ir uses sl big
#print axioms s22Supply
#print axioms s23Supply
#print axioms s24Supply
end Koala6978.Band78A1.H4Aux93
