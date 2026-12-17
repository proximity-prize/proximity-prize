/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Select93
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.Leaf86Charge
import ProximityPrize.SubmissionLower.Leaf86Select
/- Codex GPT-6 math lane. Axis rectangles use Leaf6990 and AxisTail6990 of the private q280 campaign, based on gunjoh001 8991a39f, Apache-2.0. -/
/- Adapted from gunjoh001 8991a39f Leaf86Volume and Band2429, Apache-2.0. -/

set_option Elab.async false
set_option autoImplicit false

namespace Koala6993.BankNumbers93
open Koala6978.Band2429.BankNumbers (side rectArea rectSlots)
theorem choose_axis_rectangle93 {R : Type*} [CommSemiring R] (S : MvPolynomial (Fin 2) R)
    {seed : ℕ} (lower : (seed+1)/2 ≤ S.degreeOf 0 ∨ (seed+1)/2 ≤ S.degreeOf 1) (long short : ℕ) :
    ∃ u w : Fin 2 → ℕ, u 0 + u 1 = long + short ∧
      rectArea u = (long + 1) * (short + 1) ∧ (∀ i, w i ≤ S.degreeOf i) ∧
      rectSlots u w = rectSlots (side long short) (side 0 ((seed + 1) / 2)) := by
  have one : (1 : Fin 2) ≠ 0 := by decide
  rcases lower with left | right
  · refine ⟨side short long, side ((seed + 1) / 2) 0, ?_, ?_, ?_, ?_⟩
    · simp [side, one, Nat.add_comm]
    · simp [rectArea, side, one, Nat.mul_comm]
    · exact Fin.forall_fin_two.mpr ⟨by simpa [side] using left, by simp [side, one]⟩
    · funext k
      simp [rectSlots, rectArea, side, Fin.forall_fin_two, one, Nat.mul_comm]
  · refine ⟨side long short, side 0 ((seed + 1) / 2), ?_, ?_, ?_, rfl⟩
    · simp [side, one]
    · simp [rectArea, side, one]
    · exact Fin.forall_fin_two.mpr ⟨by simp [side], by simpa [side, one] using right⟩


end Koala6993.BankNumbers93
namespace Research6966.Leaf93
open Polynomial Finset Module
open K1_14 (FX Seeds Jet L Shape)
open K1_14_1 (PoleData CRTLift centerEval jetConstant)
open K1_14_3 (SeedField SeedClosure Parent Surface fibreRow ProjectedProduct)
open PadeRank (Plane)
open KoalaRect (rectEvaluated rectComplete area)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

private abbrev E:=SeedClosure
private abbrev f:=algebraMap SeedField E


open Research6966.Leaf86
open Koala6978.Band2429.BankNumbers (side choose_native_rectangle)
open KoalaRect (rectCapacity rectDebit rectPower)
open _root_.Research6969
open K1 (I p)
open K1_14 (Equation)

abbrev A : ℕ := 179506

/-- Rectangular `PowerExclusion` case with explicit `(long, short)` rectangle dimensions
(`long + short ≤ bank.shape.U`). -/
structure Case where
  bank : P1_7.Bank
  grade : ℕ
  graph : ℕ
  hits : ℕ
  weight : ℕ
  seed : ℕ
  long : ℕ
  short : ℕ

abbrev Case.shape (b : Case) : Shape := b.bank.shape
abbrev Case.N (b : Case) : ℕ := b.shape.m * A
abbrev Case.maxK (b : Case) : ℕ := b.shape.J + b.shape.B / b.grade + 1
abbrev Case.stepSeed (b : Case) : ℕ := (b.seed + 1) / 2
abbrev Case.rectArea (b : Case) : ℕ := (b.long + 1) * (b.short + 1)

def Case.rectDebitAt (b : Case) (h : ℕ) : ℕ :=
  b.rectArea * b.bank.nodeRows + h * (b.long + b.short + 2) * b.bank.poleMoment

def due (b : Case) (h fee : ℕ) : ℕ :=
  b.rectDebitAt h + 2 * h * fee

def supply (b : Case) (h : ℕ) : ℕ :=
  b.rectArea * HelperWindowPrefix.volume b.N b.shape.B b.shape.J (131071 - h)


def cost (b:Case) (n o k:ℕ) : ℕ :=
  price b.shape.B b.shape.J k n o b.graph b.long b.short b.stepSeed

def total (b:Case) (n o:ℕ) : ℕ :=
  HelperWindowGrouping.sumCount (fun i=>cost b n o (i+1)) b.maxK

def Good (b:Case) (n o lo hi:ℕ) : Prop :=
  let fee:=total b n o
  due b lo fee<supply b lo ∧ due b hi fee<supply b hi

def check (b:Case) (n o lo hi:ℕ) : Bool :=
  let fee:=total b n o
  Nat.blt (due b lo fee) (supply b lo) && Nat.blt (due b hi fee) (supply b hi)
/- The physical window calculation follows RectPower. Only the order-by-order
   charge differs: every selected off-graph point keeps its full order. -/
private theorem supply_eq (b : Case) {h : ℕ} (narrow : b.shape.J < 131071 - h) :
    supply b h = b.rectArea * SpreadBucket.raw b.shape A h := by
  unfold supply SpreadBucket.raw
  rw [HelperWindowPrefix.volume_eq_shapeSum _ _ _ narrow]
  congr 2
  funext q j
  rw [Nat.mul_comm (131071 - h)]

theorem positive_height (b : Case) {n o:ℕ} {lo hi h : ℕ} (left : lo ≤ h) (right : h ≤ hi)
    (hiD : hi ≤ 131071) (narrow : b.shape.J < 131071 - hi) (full : b.shape.B * (131071 - lo) ≤ b.N)
    (cert : Good b n o lo hi) :
    due b h (total b n o) < b.rectArea * SpreadBucket.raw b.shape A h := by
  let fee := total b n o
  let B := (b.long + b.short + 2) * b.bank.poleMoment + 2 * fee
  have charge (t : ℕ) : due b t fee = b.rectArea * b.bank.nodeRows + t * B := by
    unfold due Case.rectDebitAt B; ring
  have source (t : ℕ) (l : lo ≤ t) (r : t ≤ hi) :
      b.rectArea * SpreadBucket.raw b.shape A t =
      b.rectArea * SpreadBucket.raw b.shape A lo + (t - lo) * (b.rectArea * SpreadBucket.slope b.shape) := by
    rw [SpreadBucket.raw_affine l (r.trans hiD) full]; ring
  obtain ⟨first, last⟩ := cert
  change due b lo fee < _ at first
  change due b hi fee < _ at last
  rw [charge, supply_eq b (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))] at first
  rw [charge, supply_eq b narrow, source hi (left.trans right) le_rfl] at last
  rw [charge, source h left right]
  exact SpreadBucket.affine_pos left right first last

theorem excluded_axis (b : Case) {n o:ℕ} {lo hi h : ℕ} (hp : 0 < h) (left : lo ≤ h) (right : h ≤ hi)
    (hiD : hi < 131071) (narrow : b.shape.J < 131071 - hi)
    (full : b.shape.B * (131071 - lo) ≤ b.N) (size : b.N < p) (nonzero : 0 < b.N)
    (rank : P3_7_1.BankOK b.bank) (within : b.long + b.short ≤ b.shape.U) (ep : 0 < b.grade)
    (cert : Good b n o lo hi) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {env : Shape} (fits : TerminalBanks.inside b.shape env) {parents : Finset Surface}
    (geo : ∀ q ∈ parents, Parent q) (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word A env q)
    {f : Equation} (pr : ProjectedProduct parents f) (grade : b.grade ≤ f.natDegree)
    {G : Pade.Row SeedField} (gp : G.primitive) (eq : G.graphDegree = b.graph)
    (native : PadeNativeQuotient.Native G)
    (physical : HelperPhysicalModel.Model Crt native.poly)
    (_wt : b.weight ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) physical.raw)
    (seed : b.stepSeed ≤ PadeNativeQuotient.axis native.poly 0 ∨ b.stepSeed ≤ PadeNativeQuotient.axis native.poly 1)
    (ys os : Finset SeedClosure) (v : SeedClosure → SeedClosure) (num : ys.card = n) (numO:os.card=o) (dis:Disjoint ys os)
    (many : 2 * b.graph - 1 < n)
    (sheets : ∀ y ∈ ys, (∃ q ∈ parents, K1_14_3.OnSeedFibre q y (v y)) ∧
      (G.map (algebraMap SeedField SeedClosure)).err v y = 0)
    (away : ∀ y ∈ os, (∃ q ∈ parents, K1_14_3.OnSeedFibre q y (v y)) ∧
      (G.map (algebraMap SeedField SeedClosure)).err v y ≠ 0) : False := by
  classical
  obtain ⟨u, w, usum, uarea, w_le, slots_eq⟩ := Koala6993.BankNumbers93.choose_axis_rectangle93 (K1_14_2_2_2_1.seedVariables native.poly) (seed := b.seed) seed b.long b.short
  have uwithin : u 0 + u 1 ≤ b.shape.U := usum.trans_le within
  have area_eq : area u = b.rectArea := uarea
  obtain ⟨M, same⟩ := SharedPhysicalModel.compatible Crt gp native physical
  let F := fun W => finrank FX (rectEvaluated Crt word b.shape W u)
  have hl : h ≤ 131070 := by omega
  have step : 0 < 131071 - hi := by omega
  have sw : 131071 - hi ≤ 131071 - h := Nat.sub_le_sub_left right _
  have wp : 0 < 131071 - h := step.trans_le sw
  have basis : K1_14_1.rawWidthCond h b.shape (b.N - 1) := by
    intro q hq j _
    rw [Nat.sub_add_cancel nonzero]
    exact (Nat.mul_le_mul hq (Nat.sub_le_sub_left left _)).trans (full.trans (Nat.le_add_right ..))
  have floor := KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (b.N - 1)
    u uwithin rank.moment.2 basis rank.nodes.le rank.moment.1
  rw [Nat.sub_add_cancel nonzero] at floor
  have lex (W : ℕ) (hw : W < b.N) : F W ≤ rectCapacity A h b.shape b.grade u (fun _ => 0) W := by
    apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ pr.primitive.ne_zero grade wp ep
    · intro P hP; exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word b.shape W u hP)
    · intro P hP; exact KoalaRect.rectEvaluated_axis Crt word hP
    · intro P hP hn; exact P0_10_1.leading_bound hp hl Crt word b.shape W P (KoalaRect.rectEvaluated_le Crt word b.shape W u hP) hn
    · intro P hP hn; exact KoalaRect.rectDivides hp Crt word A b.shape u size geo (fun q hq => pass q hq _ fits) pr hw hP hn
    · intro z; simpa [KoalaRect.rectSlots, area] using KoalaRect.rectSlots_antitone u (KoalaRect.axisDegree f) (Nat.zero_le z)
  have live (W : ℕ) (hw : W < b.N) : F W ≤ cost b n o (rectPower A h b.shape W) := by
    let k := rectPower A h b.shape W
    let r := (b.N - 1 - W) / (2 * h)
    have kr : k = r + 1 := Nat.add_comm ..
    have div : r * (2 * h) ≤ b.N - 1 - W := Nat.div_mul_le_self ..
    have issued : W + 2 * h * r < b.N := by rw [Nat.mul_comm (2 * h) r]; omega
    have safe : r + 1 < p := by have le : r ≤ b.N - 1 - W := Nat.div_le_self ..; omega
    have ord : 2 * G.graphDegree - 1 < ys.card := by rwa [eq,num]
    have gp1:1≤G.graphDegree:=(Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
    have upper:=mixed hp hl Crt word u fits safe issued geo pass gp M native ys os v sheets away dis gp1 ord w w_le slots_eq
    rw [eq,num,numO,←kr] at upper
    exact upper
  have cap := SpreadBucket.sum_by_order (scale := 1) (K := b.maxK) hp F (cost b n o)
    (fun W hw _ => by simpa only [one_mul] using live W hw)
    (fun W hw far => Nat.eq_zero_of_le_zero ((lex W hw).trans_eq (SpreadWindow.rect_zero A h b.grade W b.shape u wp ep far)))
  have sum_eq : (∑ k ∈ range b.maxK, cost b n o (k + 1)) = total b n o :=
    (HelperWindowGrouping.sumCount_eq ..).symm
  rw [one_mul, sum_eq] at cap
  have deb_eq : rectDebit h b.bank.nodeRows b.bank.poleMoment u = b.rectDebitAt h := by
    simp only [rectDebit, Case.rectDebitAt, area_eq, usum]
  change area u * SpreadBucket.raw b.shape A h ≤ rectDebit h b.bank.nodeRows b.bank.poleMoment u + ∑ W ∈ range b.N, F W at floor
  rw [area_eq, deb_eq] at floor
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)))
    (positive_height b left right hiD.le narrow full cert)

#print axioms excluded_axis
end
end Research6966.Leaf93
/- Adapted from gunjoh001 8991a39f Mid80_OrdSources, Apache-2.0. -/
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Research6966.Leaf93
open _root_.Research6969
noncomputable section
private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩


def bank : P1_7.Bank := ⟨⟨2953,4104,900,460000⟩,780113223614464,7866172868362⟩
theorem rank : P3_7_1.BankOK bank :=
  bank_ok 2953 4104 900 460000 780113223614464 7866172868362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

open K1_14 (Equation L)
open K1_14_3 (Parent ProjectedProduct SeedField Surface)
open K1_14_1 (PoleData CRTLift)
open PadeNativeQuotient (Native axis)
open scoped Classical
def hits (a:ℕ):ℕ := if a=1 then 32 else 34
def fixed (a t y:ℕ):Case := ⟨bank,40,a,hits a,0,2*t+1,460000-y,y⟩

private theorem enough {e a : ℕ} (lo:40≤e) (hi:e≤55) (ap:1≤a) (cap:a≤6) :
    hits a + Research6966.Five93.limit e a ≤ e+a := by
  have all : ∀ i:Fin 56,∀ j:Fin 7,40 ≤ i.val → 1 ≤ j.val →
      hits j.val+Research6966.Five93.limit i.val j.val ≤ i.val+j.val := by decide +kernel
  exact all ⟨e,by omega⟩ ⟨a,by omega⟩ lo ap

theorem bound_of_check {h a t y:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (live:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    {f:Equation} (pr:ProjectedProduct parents f) (deg:40≤f.natDegree)
    {G:Pade.Row SeedField} (gp:G.primitive) (ga:G.graphDegree=a) (cap:a≤6)
    (ctl:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      (Research6966.Five93.limit (min f.natDegree 55) a)) (N:Native G) (phys:HelperPhysicalModel.Model Crt N.poly)
    (side:y≤460000) (test:check (fixed a t y) (hits a) 0 2412 2669 = true) :
    ∀ z,axis N.poly z≤t := by
  let e := min f.natDegree 55
  let c := Research6966.Five93.limit e a
  have ap:1≤a:=ga ▸ (show 1≤G.graphDegree from (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..))
  have sc:a≤c:=by
    have z:=ctl ∅ (fun _=>0) (by simp)
    rw [Pade.Row.degree_map,ga,Finset.card_empty,zero_add] at z
    exact z
  have keep:=enough (e:=e) (by unfold e;omega) (min_le_right ..) ap cap
  have ctl' : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      ((c-a)+a) := by rw [Nat.sub_add_cancel sc];exact ctl
  obtain ⟨n,low,high,take⟩:=Leaf86Select.select parents live geo pr (show e≤f.natDegree from min_le_left ..) ga ctl'
  have need:hits a ≤ n := by unfold c at low sc;omega
  obtain ⟨s,o,v,ns,no,dis,hit,away⟩:=take (hits a) 0 need (Nat.zero_le _)
  have good:Good (fixed a t y) (hits a) 0 2412 2669:=by
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  intro z
  by_contra! big
  have above:(fixed a t y).stepSeed≤axis N.poly 0 ∨ (fixed a t y).stepSeed≤axis N.poly 1 := by
    change (2*t+1+1)/2≤axis N.poly 0 ∨ (2*t+1+1)/2≤axis N.poly 1
    have zz : z = 0 ∨ z = 1 := by fin_cases z <;> decide
    rcases zz with rfl | rfl <;> omega
  exact excluded_axis (fixed a t y) (by omega) lo hi (by decide)
    (by change 900<131071-2669;decide) (by change 4104*(131071-2412)≤2953*179506;decide)
    (by change 2953*179506<K1.p;decide) (by change 0<2953*179506;decide)
    rank (by change 460000-y+y≤460000;omega) (by change 0<40;decide) good
    Crt word (env:=Research6966.AxisNarrow93.envelope) (by unfold TerminalBanks.inside;simp only [fixed,bank,Case.shape];decide)
    geo pass pr deg gp ga N phys (Nat.zero_le _) above s o v ns no dis
    (by change 2*a-1<hits a;unfold hits;split <;> omega) hit away

def capY (a:ℕ) : ℕ := match a with
  | 1 => 15250 | 2 => 17500 | 3 => 20500 | 4 => 25000 | 5 => 31000 | _ => 40000
def capAxis (a:ℕ) : ℕ := match a with
  | 1 => 69 | 2 => 77 | 3 => 94 | 4 => 118 | 5 => 154 | _ => 211

private theorem cert1 : check (fixed 1 69 15250) 32 0 2412 2669 = true := by decide +kernel
private theorem cert2 : check (fixed 2 77 17500) 34 0 2412 2669 = true := by decide +kernel
private theorem cert3 : check (fixed 3 94 20500) 34 0 2412 2669 = true := by decide +kernel
private theorem cert4 : check (fixed 4 118 25000) 34 0 2412 2669 = true := by decide +kernel
private theorem cert5 : check (fixed 5 154 31000) 34 0 2412 2669 = true := by decide +kernel
private theorem cert6 : check (fixed 6 211 40000) 34 0 2412 2669 = true := by decide +kernel

theorem cap_all {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (live:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    {f:Equation} (pr:ProjectedProduct parents f) (deg:40≤f.natDegree)
    {G:Pade.Row SeedField} (gp:G.primitive) (cap:G.graphDegree≤6)
    (ctl:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      (Research6966.Five93.limit (min f.natDegree 55) G.graphDegree)) (N:Native G) (phys:HelperPhysicalModel.Model Crt N.poly) :
    ∀ z,axis N.poly z≤capAxis G.graphDegree := by
  refine bound_of_check (y:=capY G.graphDegree) lo hi Crt word live geo pass pr deg gp rfl cap ctl N phys ?_ ?_
  · generalize G.graphDegree=a;unfold capY;split <;> decide
  · have ap:1≤G.graphDegree:=(Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
    generalize G.graphDegree=a at ap cap ⊢
    interval_cases a
    · exact cert1
    · exact cert2
    · exact cert3
    · exact cert4
    · exact cert5
    · exact cert6

#print axioms bound_of_check
#print axioms cap_all
end
end Research6966.Leaf93
