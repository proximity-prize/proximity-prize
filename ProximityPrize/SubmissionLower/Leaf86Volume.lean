import ProximityPrize.SubmissionLower.Leaf86Extra

set_option Elab.async false
set_option autoImplicit false

namespace Research6966.Leaf86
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


open Koala6978.Band2429.RectPower (Case A supply due)
open Koala6978.Band2429.BankNumbers (side choose_native_rectangle)
open KoalaRect (rectCapacity rectDebit rectPower)
open _root_.Research6969
open K1 (I p)
open K1_14 (Equation)

def cost (sm:Bool) (b:Case) (n o k:ℕ) : ℕ :=
  if sm then fresh b.shape.B b.shape.J k n o b.graph b.long b.short b.stepSeed
  else price b.shape.B b.shape.J k n o b.graph b.long b.short (extraAxis b.stepSeed+1)

def total (sm:Bool) (b:Case) (n o:ℕ) : ℕ :=
  HelperWindowGrouping.sumCount (fun i=>cost sm b n o (i+1)) b.maxK

def GoodAt (sm:Bool) (b:Case) (n o lo hi:ℕ) : Prop :=
  let fee:=total sm b n o
  due b lo fee<supply b lo ∧ due b hi fee<supply b hi

def Good (b:Case) (n o lo hi:ℕ) : Prop :=
  GoodAt true b n o lo hi ∧ GoodAt false b n o lo hi

def testAt (sm:Bool) (b:Case) (n o lo hi:ℕ) : Bool :=
  let fee:=total sm b n o
  Nat.blt (due b lo fee) (supply b lo) && Nat.blt (due b hi fee) (supply b hi)

def check (b:Case) (n o lo hi:ℕ) : Bool :=
  testAt true b n o lo hi && testAt false b n o lo hi

def checks (b:Case) (lo hi:ℕ) : ℕ→List ℕ→Bool
  | first,[] => Nat.blt b.grade first
  | first,last::ends => Nat.ble first last && check b first (b.grade-last) lo hi && checks b lo hi (last+1) ends

def Positive (b:Case) (lo hi:ℕ) : Prop :=
  ∀ n:ℕ,b.hits≤n→n≤b.grade→∃ x y:ℕ,b.hits≤x ∧ x≤n ∧ y≤b.grade-n ∧ Good b x y lo hi

theorem positive {b:Case} {lo hi:ℕ} (ends:List ℕ)
    (test:checks b lo hi b.hits ends=true) : Positive b lo hi := by
  intro n hn high
  suffices general : ∀ i:ℕ,b.hits ≤ i→i≤n→checks b lo hi i ends=true→
      ∃ x y:ℕ,b.hits≤x ∧ x≤n ∧ y≤b.grade-n ∧ Good b x y lo hi from
    general _ le_rfl hn test
  clear test
  induction ends with
  | nil =>
      intro i _ l h
      rw [checks,Nat.blt_eq] at h
      omega
  | cons last ends ih =>
      intro i l u h
      simp only [checks,Bool.and_eq_true,Nat.ble_eq] at h
      by_cases good:n≤last
      · refine ⟨i,b.grade-last,l,u,Nat.sub_le_sub_left good _,?_⟩
        simpa only [check,testAt,Good,GoodAt,Bool.and_eq_true,Nat.blt_eq] using h.1.2
      · exact ih (last+1) (l.trans (h.1.1.trans (Nat.le_succ _))) (by omega) h.2

/- The physical window calculation follows RectPower. Only the order-by-order
   charge differs: every selected off-graph point keeps its full order. -/
private theorem supply_eq (b : Case) {h : ℕ} (narrow : b.shape.J < 131071 - h) :
    supply b h = b.rectArea * SpreadBucket.raw b.shape A h := by
  unfold supply SpreadBucket.raw
  rw [HelperWindowPrefix.volume_eq_shapeSum _ _ _ narrow]
  congr 2
  funext q j
  rw [Nat.mul_comm (131071 - h)]

theorem positive_height (sm : Bool) (b : Case) {n o:ℕ} {lo hi h : ℕ} (left : lo ≤ h) (right : h ≤ hi)
    (hiD : hi ≤ 131071) (narrow : b.shape.J < 131071 - hi) (full : b.shape.B * (131071 - lo) ≤ b.N)
    (cert : GoodAt sm b n o lo hi) :
    due b h (total sm b n o) < b.rectArea * SpreadBucket.raw b.shape A h := by
  let fee := total sm b n o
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

theorem excluded (b : Case) {n o:ℕ} {lo hi h : ℕ} (hp : 0 < h) (left : lo ≤ h) (right : h ≤ hi)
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
    (seed : b.seed ≤ K1_14_2_2_2_1.seedDegree native.poly)
    (ys os : Finset SeedClosure) (v : SeedClosure → SeedClosure) (num : ys.card = n) (numO:os.card=o) (dis:Disjoint ys os)
    (many : 2 * b.graph - 1 < n)
    (sheets : ∀ y ∈ ys, (∃ q ∈ parents, K1_14_3.OnSeedFibre q y (v y)) ∧
      (G.map (algebraMap SeedField SeedClosure)).err v y = 0)
    (away : ∀ y ∈ os, (∃ q ∈ parents, K1_14_3.OnSeedFibre q y (v y)) ∧
      (G.map (algebraMap SeedField SeedClosure)).err v y ≠ 0) : False := by
  classical
  let sm := decide (∀ z, PadeNativeQuotient.axis native.poly z ≤ extraAxis b.stepSeed)
  let sd := if sm then b.stepSeed else extraAxis b.stepSeed+1
  have split : sd ≤ PadeNativeQuotient.axis native.poly 0 ∨ sd ≤ PadeNativeQuotient.axis native.poly 1 := by
    by_cases c : ∀ z, PadeNativeQuotient.axis native.poly z ≤ extraAxis b.stepSeed
    · simp only [sd,sm,decide_eq_true c,ite_true]
      exact Koala6978.Band2429.BankNumbers.choose_axis _ seed
    · rw [Fin.forall_fin_two] at c
      have no : sm = false := decide_eq_false (by rwa [Fin.forall_fin_two])
      simp only [sd,no,Bool.false_eq_true,ite_false]
      omega
  obtain ⟨u,w,orient,w_le⟩ := choose native.poly b.long b.short sd split
  obtain ⟨usum,uarea,slots_eq⟩ := orient.eq
  have good : GoodAt sm b n o lo hi := by
    cases sm
    · exact cert.2
    · exact cert.1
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
  have live (W : ℕ) (hw : W < b.N) : F W ≤ cost sm b n o (rectPower A h b.shape W) := by
    let k := rectPower A h b.shape W
    let r := (b.N - 1 - W) / (2 * h)
    have kr : k = r + 1 := Nat.add_comm ..
    have div : r * (2 * h) ≤ b.N - 1 - W := Nat.div_mul_le_self ..
    have issued : W + 2 * h * r < b.N := by rw [Nat.mul_comm (2 * h) r]; omega
    have safe : r + 1 < p := by have le : r ≤ b.N - 1 - W := Nat.div_le_self ..; omega
    have ord : 2 * G.graphDegree - 1 < ys.card := by rwa [eq,num]
    have gp1:1≤G.graphDegree:=(Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
    by_cases tiny : sm = true
    · have orient' : Oriented u w b.long b.short b.stepSeed := by simpa only [sd,tiny,ite_true] using orient
      have ok : ∀ z, PadeNativeQuotient.axis native.poly z ≤ extraAxis b.stepSeed := of_decide_eq_true tiny
      have upper:=mixed_fresh hp hl Crt word u fits safe issued geo pass gp M native ys os v sheets away dis gp1 ord w w_le orient' ok
      rw [eq,num,numO,←kr] at upper
      simpa only [cost,tiny,ite_true,k] using upper
    · have upper:=mixed hp hl Crt word u fits safe issued geo pass gp M native ys os v sheets away dis gp1 ord w w_le slots_eq
      rw [eq,num,numO,←kr] at upper
      simpa only [cost,sd,tiny,Bool.false_eq_true,ite_false,k] using upper
  have cap := SpreadBucket.sum_by_order (scale := 1) (K := b.maxK) hp F (cost sm b n o)
    (fun W hw _ => by simpa only [one_mul] using live W hw)
    (fun W hw far => Nat.eq_zero_of_le_zero ((lex W hw).trans_eq (SpreadWindow.rect_zero A h b.grade W b.shape u wp ep far)))
  have sum_eq : (∑ k ∈ range b.maxK, cost sm b n o (k + 1)) = total sm b n o :=
    (HelperWindowGrouping.sumCount_eq ..).symm
  rw [one_mul, sum_eq] at cap
  have deb_eq : rectDebit h b.bank.nodeRows b.bank.poleMoment u = b.rectDebitAt h := by
    simp only [rectDebit, Case.rectDebitAt, area_eq, usum]
  change area u * SpreadBucket.raw b.shape A h ≤ rectDebit h b.bank.nodeRows b.bank.poleMoment u + ∑ W ∈ range b.N, F W at floor
  rw [area_eq, deb_eq] at floor
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)))
    (positive_height sm b left right hiD.le narrow full good)

end
end Research6966.Leaf86

