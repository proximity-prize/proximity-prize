import ProximityPrize.SubmissionLower.Margins6990
import ProximityPrize.SubmissionLower.Tight6990
namespace Research6966.Half6990
open Koala6980.Part29 (jetSlots jetSlots_eq)
open HelperBankRank (cells)
open HelperAvoidance (debitAt rectSlots power)
open HelperWindowGrouping (sumCount sumCount_eq)
open K1_14 (Shape)
open Finset
set_option maxHeartbeats 3000000

theorem cells_bound (s : Shape) (h W k a L : ℕ) :
    (cells s h W k a 1 L).card ≤ jetSlots (s.B+1-k*a) (s.J+1-k) := by
  unfold cells
  split
  · rename_i ok
    simp only [Nat.mul_one] at ok ⊢
    unfold PadeFiltered.physicalWindow
    apply (Finset.card_filter_le _ _).trans
    rw [jetSlots_eq, show s.B-k*a+1=s.B+1-k*a by omega, show s.J-k+1=s.J+1-k by omega]
  · simp

theorem slots_bound (U d : Fin 2 → ℕ) (k : ℕ) :
    rectSlots U d k ≤ (U 0+1-k*d 0)*(U 1+1-k*d 1) := by
  unfold rectSlots
  split
  · rename_i ok
    have h0 := ok 0
    have h1 := ok 1
    unfold KoalaRect.area
    exact Nat.mul_le_mul (by dsimp; omega) (by dsimp; omega)
  · exact Nat.zero_le _

def layer (B J a x y d e i : ℕ) :=
  jetSlots (B+1-(i+1)*a) (J+1-(i+1)) * ((x+1-(i+1)*d)*(y+1-(i+1)*e))

theorem debit_bound (s : Shape) {h N : ℕ} (hp : 0<h) (np : 0<N) (a L : ℕ)
    (U d : Fin 2 → ℕ) (n : ℕ)
    (last : U 0+1 ≤ (n+1)*d 0 ∨ U 1+1 ≤ (n+1)*d 1 ∨ s.B+1 ≤ (n+1)*a) :
    (∑ W ∈ range N, debitAt s h N W a 1 L (rectSlots U d)) ≤
      2*h*sumCount (layer s.B s.J a (U 0) (U 1) (d 0) (d 1)) n := by
  let f := layer s.B s.J a (U 0) (U 1) (d 0) (d 1)
  have tail : ∀ i, n ≤ i → f i = 0 := by
    intro i hi
    have le : n+1 ≤ i+1 := by omega
    rcases last with h0|h1|hb
    · simp [f,layer,Nat.sub_eq_zero_of_le (h0.trans (Nat.mul_le_mul_right _ le))]
    · simp [f,layer,Nat.sub_eq_zero_of_le (h1.trans (Nat.mul_le_mul_right _ le))]
    · simp [f,layer,Nat.sub_eq_zero_of_le (hb.trans (Nat.mul_le_mul_right _ le)),jetSlots]
  have bound := K1_13_4_4.cutoff_sum_le (W := N-1) (by omega : 0<2*h)
    (fun W => debitAt s h N W a 1 L (rectSlots U d)) f
    (fun W _ => by
      dsimp only [debitAt,power,f,layer]
      rw [Nat.add_comm 1]
      exact Nat.mul_le_mul (cells_bound ..) (slots_bound ..)) tail
  rw [Nat.sub_add_cancel np] at bound
  rw [sumCount_eq]
  exact bound
#print axioms debit_bound
-- physical tests
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Leaf6990 (bank)
def Receipt (a d e x y r n cost : ℕ) : Prop :=
  (x+1 ≤ (n+1)*d ∨ y+1 ≤ (n+1)*e ∨ 4011 ≤ (n+1)*a) ∧
  r ≤ 200 ∧ x+y ≤ 491000 ∧
  sumCount (layer 4010 900 a x y d e) n = cost ∧
  2390*demand x y r cost < (x+1)*(y+1)*4544512687359

theorem positive {h a d e x y r n cost : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    (row : Receipt a d e x y r n cost) (L : ℕ) (U w : Fin 2 → ℕ)
    (ux : U 0=x) (uy : U 1=y) (wd : w 0=d) (we : w 1=e) :
    KoalaRect.rectDebit h bank.nodeRows bank.poleMoment U +
      (∑ W ∈ range (518471088-2*h*r), debitAt bank.shape h (518471088-2*h*r) W a 1 L (rectSlots U w)) <
      KoalaRect.area U * K1_14.shapeSum bank.shape (fun q j => 518471088-2*h*r+j-q*(131071-h)) := by
  obtain ⟨last,small,_,total,test⟩ := row
  have le := Nat.mul_le_mul_left (2*h) small
  have wide : 4010*(131071-h) < 518471088-2*h*r := by omega
  have b := debit_bound bank.shape (by omega : 0<h) (by omega : 0<518471088-2*h*r) a L U w n
    (by rw [ux,uy,wd,we]; exact last)
  rw [ux,uy,wd,we] at b
  change _ ≤ 2*h*sumCount (layer 4010 900 a x y d e) n at b
  rw [total] at b
  apply (Nat.add_le_add_left b _).trans_lt
  rw [← Koala6980.Part29.fullVolume_eq bank.shape (by decide) (by change 900 < 131071-h; omega) wide]
  unfold KoalaRect.rectDebit KoalaRect.area
  rw [ux,uy]
  exact supply_line lo hi small test
#print axioms positive
theorem row2_0 : Receipt 2 0 33 52000 10000 32 303 214710953055574119 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin2_0⟩
theorem row2_1 : Receipt 2 24 23 8875 482125 15 369 2068910488283297112 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin2_1⟩
theorem row2_2 : Receipt 2 34 0 9500 481500 54 279 1763466774879789099 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin2_2⟩
theorem row2_3 : Receipt 2 7 33 54000 10000 34 303 220284046225548495 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin2_3⟩
theorem row2_4 : Receipt 2 24 30 8625 482375 15 359 1963271782918030824 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin2_4⟩
theorem row2_5 : Receipt 2 27 18 9250 481750 29 342 2028661220301073623 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin2_5⟩
theorem row2_6 : Receipt 2 39 7 10250 480750 69 262 1800421496065223613 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin2_6⟩
theorem row3_0 : Receipt 3 0 35 40000 12000 35 342 212637634493127129 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_0⟩
theorem row3_1 : Receipt 3 22 33 38000 12000 36 363 198363740812745420 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_1⟩
theorem row3_2 : Receipt 3 24 27 9500 481500 21 395 2247867274735400850 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_2⟩
theorem row3_3 : Receipt 3 30 0 9875 481125 45 329 2038143057211991184 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_3⟩
theorem row3_4 : Receipt 3 74 0 14125 476875 129 190 1824028380701040600 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_4⟩
theorem row3_5 : Receipt 3 19 33 34000 12000 32 363 177891268149584154 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_5⟩
theorem row3_6 : Receipt 3 24 29 9375 481625 21 390 2196048537936908200 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_6⟩
theorem row3_7 : Receipt 3 28 21 9625 481375 38 343 2047569077308151628 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_7⟩
theorem row3_8 : Receipt 3 36 19 10875 480125 65 302 2083096898800579288 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin3_8⟩
theorem row4_0 : Receipt 4 0 34 44000 12000 39 352 231312148507799568 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_0⟩
theorem row4_1 : Receipt 4 21 32 36000 12000 36 375 185498143573348725 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_1⟩
theorem row4_2 : Receipt 4 23 23 9500 481500 22 413 2232307095249816963 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_2⟩
theorem row4_3 : Receipt 4 32 0 10250 480750 56 320 2006016096523468480 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_3⟩
theorem row4_4 : Receipt 4 94 0 15000 476000 147 159 1621570358898305019 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_4⟩
theorem row4_5 : Receipt 4 19 34 38000 12000 42 352 189570464996510664 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_5⟩
theorem row4_6 : Receipt 4 23 32 10000 481000 23 434 2425766839351873402 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_6⟩
theorem row4_7 : Receipt 4 25 28 9625 481375 31 385 2149360835027470680 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_7⟩
theorem row4_8 : Receipt 4 29 22 10375 480625 47 357 2196198529453221048 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_8⟩
theorem row4_9 : Receipt 4 35 19 10250 480750 65 292 1864210438256399953 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin4_9⟩
theorem row5_0 : Receipt 5 0 28 54000 12000 30 428 312589235440229220 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_0⟩
theorem row5_1 : Receipt 5 21 2 11125 479875 21 529 2923264132778818860 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_1⟩
theorem row5_2 : Receipt 5 47 0 12250 478750 96 260 1976329077986446365 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_2⟩
theorem row5_3 : Receipt 5 5 32 40000 12000 37 375 209073514802645625 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_3⟩
theorem row5_4 : Receipt 5 21 23 11125 479875 22 529 2906102817931414398 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_4⟩
theorem row5_5 : Receipt 5 30 5 10750 480250 55 358 2205213344688490413 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_5⟩
theorem row5_6 : Receipt 5 15 33 36000 14000 41 424 229969809909296514 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_6⟩
theorem row5_7 : Receipt 5 20 32 32000 14000 38 437 202884224640659196 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_7⟩
theorem row5_8 : Receipt 5 21 31 10750 480250 22 511 2750899416494734911 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_8⟩
theorem row5_9 : Receipt 5 22 29 10500 480500 26 477 2582596682861137803 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_9⟩
theorem row5_10 : Receipt 5 24 25 10375 480625 34 432 2404141123018025664 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_10⟩
theorem row5_11 : Receipt 5 28 20 10875 480125 49 388 2349716542283847240 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_11⟩
theorem row5_12 : Receipt 5 33 17 10750 480250 64 325 2054767663644898995 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_12⟩
theorem row5_13 : Receipt 5 36 16 10875 480125 72 302 1965721834791700728 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_13⟩
theorem row5_14 : Receipt 5 37 15 10750 480250 74 290 1887649961400364680 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_14⟩
theorem row5_15 : Receipt 5 19 32 34000 14000 39 437 217374121489969971 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_15⟩
theorem row5_16 : Receipt 5 24 26 10375 480625 34 432 2403554594396522688 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_16⟩
theorem row5_17 : Receipt 5 27 23 10375 480625 45 384 2226395091538629600 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_17⟩
theorem row5_18 : Receipt 5 30 21 10500 480500 55 350 2112548557283468325 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_18⟩
theorem row5_19 : Receipt 5 32 20 10625 480375 61 332 2058515560236045816 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_19⟩
theorem row5_20 : Receipt 5 26 26 10625 480375 42 408 2372566908565082736 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin5_20⟩
theorem row6_0 : Receipt 6 0 29 42000 14000 34 482 290285494492975670 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin6_0⟩
theorem row6_1 : Receipt 6 15 14 27000 464000 32 668 8831573088707788509 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin6_1⟩
theorem row6_2 : Receipt 6 30 0 11750 479250 61 391 2458451387378651535 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin6_2⟩
theorem row6_3 : Receipt 6 101 0 17000 474000 155 168 1856689298529498818 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin6_3⟩
theorem row6_4 : Receipt 6 22 25 13375 477625 38 607 3501726019570181040 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin6_4⟩
theorem row6_5 : Receipt 6 23 24 12125 478875 40 527 2981824820068264520 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin6_5⟩
theorem row6_6 : Receipt 6 24 23 11750 479250 43 489 2784717502570782306 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin6_6⟩
theorem row6_7 : Receipt 6 25 22 11500 479500 46 460 2636284018968580365 :=
  ⟨by decide, by decide, by decide, by decide +kernel, margin6_7⟩
theorem flip {a d e x y r n cost : ℕ} (h : Receipt a d e x y r n cost) :
    Receipt a e d y x r n cost := by
  obtain ⟨tail,sm,box,eq,fee⟩ := h
  refine ⟨by tauto,sm,by omega,?_,?_⟩
  · have rev : layer 4010 900 a y x e d = layer 4010 900 a x y d e := by
      funext i
      unfold layer
      rw [Nat.mul_comm (y+1-(i+1)*e)]
    rw [rev,eq]
  · unfold demand at *
    rw [Nat.add_comm y x, Nat.mul_comm (y+1) (x+1)]
    exact fee

open K1_14 (Equation Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Parent Surface SeedField)
open PadeNativeQuotient (Native axis)

variable {h : ℕ} {D : PoleData h} {G : Pade.Row SeedField} {H : Equation}
    {parents : Finset Surface} {env : Shape}
structure Context (Crt : CRTLift D) (word : K1.I → K1_14.L) (N : Native G)
    (parents : Finset Surface) (H : Equation) (env : Shape) : Prop where
  lo : 2390 ≤ h
  hi : h ≤ 2619
  gp : G.primitive
  chosen : NativeWitnessBank.witnessed N parents H
  seeded : K1_14_2.UsesSeed N.poly
  fits : TerminalBanks.inside bank.shape env
  geo : ∀ q ∈ parents, Parent q
  pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 env q

variable {Crt : CRTLift D} {word : K1.I → K1_14.L} {N : Native G}
theorem valid {a d e x y r n cost : ℕ} (ctx : Context Crt word N parents H env)
    (phys : HelperPhysicalModel.Model Crt N.poly) (ga : G.graphDegree = a)
    (row : Receipt a d e x y r n cost) :
    ScalarAxis6990.Valid N.poly H d e x (r+1) := by
  intro z hz ho
  let U : Fin 2 → ℕ := fun j => if j=z then x else y
  let w : Fin 2 → ℕ := fun j => if j=z then d else e
  have low : ∀ j, w j ≤ axis N.poly j := by
    intro j
    fin_cases z <;> fin_cases j
    · exact hz
    · exact ho
    · exact ho
    · exact hz
  have lo := ctx.lo
  have hi := ctx.hi
  have small := row.2.1
  have room := row.2.2.1
  have box : U 0 + U 1 ≤ bank.shape.U := by
    change U 0 + U 1 ≤ 491000
    fin_cases z
    · exact room
    · exact (Nat.add_comm y x).trans_le room
  have le := Nat.mul_le_mul_left (2*h) small
  have wide : 4010*(131071-h) < 518471088-2*h*r := by omega
  have pos : KoalaRect.rectDebit h bank.nodeRows bank.poleMoment U +
      (∑ W ∈ range (518471088-2*h*r), debitAt bank.shape h (518471088-2*h*r) W G.graphDegree 1 0 (rectSlots U w)) <
      KoalaRect.area U * K1_14.shapeSum bank.shape (fun q j => 518471088-2*h*r+j-q*(131071-h)) := by
    rw [ga]
    fin_cases z
    · exact positive lo hi row 0 U w rfl rfl rfl rfl
    · exact positive lo hi (flip row) 0 U w rfl rfl rfl rfl
  have out := NativeWitnessBank.rectangle (s := bank.shape) (agreement := 179526)
    (r := r) (top := 518471088-2*h*r) (by omega : 0<h) (by omega) Crt word N ctx.gp phys
    ctx.chosen U w (axis N.poly) ctx.seeded (by decide) (by decide) (Nat.zero_le _) low
    (fun j i k => (PadeNativeQuotient.axis_le N.poly k _).mp le_rfl j i)
    box wide.le (by omega) Leaf6990.rank.nodes.le Leaf6990.rank.moment.1 pos
    (by change _ < 2888*179526; omega) ctx.fits ((Nat.add_le_add_right small 1).trans_lt (by decide : 200+1 < K1.p)) ctx.geo ctx.pass
  have cap := out.2 z
  rw [show U z = x by simp [U]] at cap
  exact cap
#print axioms valid
theorem bank2_of (ctx : Context Crt word N parents H env)
    (phys : HelperPhysicalModel.Model Crt N.poly) (ga : G.graphDegree = 2) :
    Bank2 N.poly H :=
  ⟨valid ctx phys ga row2_0,
   valid ctx phys ga row2_1,
   valid ctx phys ga row2_2,
   valid ctx phys ga row2_3,
   valid ctx phys ga row2_4,
   valid ctx phys ga row2_5,
   valid ctx phys ga row2_6⟩
#print axioms bank2_of
theorem bank3_of (ctx : Context Crt word N parents H env)
    (phys : HelperPhysicalModel.Model Crt N.poly) (ga : G.graphDegree = 3) :
    Bank3 N.poly H :=
  ⟨valid ctx phys ga row3_0,
   valid ctx phys ga row3_1,
   valid ctx phys ga row3_2,
   valid ctx phys ga row3_3,
   valid ctx phys ga row3_4,
   valid ctx phys ga row3_5,
   valid ctx phys ga row3_6,
   valid ctx phys ga row3_7,
   valid ctx phys ga row3_8⟩
#print axioms bank3_of
theorem bank4_of (ctx : Context Crt word N parents H env)
    (phys : HelperPhysicalModel.Model Crt N.poly) (ga : G.graphDegree = 4) :
    Bank4 N.poly H :=
  ⟨valid ctx phys ga row4_0,
   valid ctx phys ga row4_1,
   valid ctx phys ga row4_2,
   valid ctx phys ga row4_3,
   valid ctx phys ga row4_4,
   valid ctx phys ga row4_5,
   valid ctx phys ga row4_6,
   valid ctx phys ga row4_7,
   valid ctx phys ga row4_8,
   valid ctx phys ga row4_9⟩
#print axioms bank4_of
theorem bank5_of (ctx : Context Crt word N parents H env)
    (phys : HelperPhysicalModel.Model Crt N.poly) (ga : G.graphDegree = 5) :
    Bank5 N.poly H :=
  ⟨valid ctx phys ga row5_0,
   valid ctx phys ga row5_1,
   valid ctx phys ga row5_2,
   valid ctx phys ga row5_3,
   valid ctx phys ga row5_4,
   valid ctx phys ga row5_5,
   valid ctx phys ga row5_6,
   valid ctx phys ga row5_7,
   valid ctx phys ga row5_8,
   valid ctx phys ga row5_9,
   valid ctx phys ga row5_10,
   valid ctx phys ga row5_11,
   valid ctx phys ga row5_12,
   valid ctx phys ga row5_13,
   valid ctx phys ga row5_14,
   valid ctx phys ga row5_15,
   valid ctx phys ga row5_16,
   valid ctx phys ga row5_17,
   valid ctx phys ga row5_18,
   valid ctx phys ga row5_19,
   valid ctx phys ga row5_20⟩
#print axioms bank5_of
theorem bank6_of (ctx : Context Crt word N parents H env)
    (phys : HelperPhysicalModel.Model Crt N.poly) (ga : G.graphDegree = 6) :
    Bank6 N.poly H :=
  ⟨valid ctx phys ga row6_0,
   valid ctx phys ga row6_1,
   valid ctx phys ga row6_2,
   valid ctx phys ga row6_3,
   valid ctx phys ga row6_4,
   valid ctx phys ga row6_5,
   valid ctx phys ga row6_6,
   valid ctx phys ga row6_7⟩
#print axioms bank6_of
end Research6966.Half6990
