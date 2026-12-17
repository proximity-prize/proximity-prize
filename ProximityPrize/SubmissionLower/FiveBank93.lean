/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Five92
import ProximityPrize.SubmissionLower.Leaf86Charge
import ProximityPrize.SubmissionLower.Z6969PoleFast

/- Mixed graph and horizontal charges in the 179506 octagon. The affine
endpoint argument is adapted from gunjoh001 Mix87OctCharge (8991a39f,
Apache-2.0). One fixed degree floor serves many subsets of the sheets.
Codex GPT-6 math lane. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option maxSynthPendingDepth 24
namespace Research6966.Five93
open Research6966.Five92 (cost bound)
open Finset Polynomial Module
open K1_14 (Shape L FX Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedClosure SeedField ProjectedProduct)
open KoalaRect (rectPower rectEvaluated)
open SpreadInterval (D maxOrder upperBox)
open HelperWindowPrefix (volume)
open Research6969.PhysicalWindow.Fast (lp)
open PadeRank (Plane box)
open scoped Polynomial
noncomputable section

def Legal (mode a n o:ℕ) : Prop :=
  1≤a ∧ 2*a-1<n ∧ (mode=0 → a=1 ∧ 2≤o ∧ o<n-1) ∧ (mode≠0 → mode≠1 → 0<o)

def price (s:Shape) (A hi mode a n o k:ℕ) : ℕ :=
  let b:=upperBox s.B s.J (s.m*A) hi k + 1
  let j:=s.J+1
  if mode=0 then Mix87.cost b j k k n o else
  if mode=1 then Leaf86.bill b j k k n o a else
  if mode=3 then cost b j k a n o else
    min (Leaf86.bill b j k k n o a) (cost b j k a n o)

def bankFee (s:Shape) (A hi e mode a n o:ℕ) : ℕ :=
  lp (fun i => price s A hi mode a n o (Nat.add i 1)) (maxOrder s e)

theorem bank_eq (s:Shape) (A hi e mode a n o:ℕ) :
    bankFee s A hi e mode a n o =
      ∑ i ∈ range (maxOrder s e), price s A hi mode a n o (i+1) := by
  let f:=fun i=>price s A hi mode a n o (i+1)
  exact (Research6969.PhysicalWindow.Fast.rec_eq f f (fun _=>rfl) (maxOrder s e)).trans
    (HelperWindowGrouping.sumCount_eq _ _)

theorem slice_bound {h A:ℕ} (hp:0<h) (hl:h≤131070)
    {Dta:PoleData h} (Crt:CRTLift Dta) (word:K1.I→L)
    {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (small:s.m*A<K1.p)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    (ys off:Finset SeedClosure) (v:SeedClosure→SeedClosure) (dis:Disjoint ys off)
    {G:Pade.Row SeedClosure} (gp:G.primitive)
    (onS:∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y=0)
    (onO:∀ y∈off,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y≠0)
    (mode hi W:ℕ) (legal:Legal mode G.graphDegree ys.card off.card) (upper:h≤hi) (hiD:hi<D)
    (win:W<s.m*A) (paid:2*D*rectPower A h s W<s.m*A) :
    finrank FX (rectEvaluated Crt word s W U) ≤ Oct86.area s.U U *
      price s A hi mode G.graphDegree ys.card off.card (rectPower A h s W) := by
  let k := rectPower A h s W
  let r := (s.m*A-1-W)/(2*h)
  have kr : k=r+1:=Nat.add_comm ..
  have above : W+2*h*(k-1)<s.m*A := by
    have d:=Nat.div_mul_le_self (s.m*A-1-W) (2*h)
    rw [kr,Nat.add_sub_cancel,Nat.mul_comm (2*h) r]
    have : r*(2*h) ≤ s.m*A-1-W := d
    omega
  have can : r+1<K1.p := by
    have t : r≤s.m*A-1-W:=Nat.div_le_self ..
    omega
  let b := upperBox s.B s.J (s.m*A) hi k
  let q := min s.B ((W+s.J)/(D-h))
  have wp : 0<D-h:=by omega
  have wip : 0<D-hi:=by omega
  have cash : q*(D-h)≤W+s.J:=(Nat.le_div_iff_mul_le wp).mp (min_le_right ..)
  have qb : q≤b:=le_min (min_le_left ..)
    ((Nat.le_div_iff_mul_le wip).mpr (SpreadInterval.cash_bound paid hiD upper above cash))

  let V:=PadeBankRank.rows Crt word s W U
  have sub : V ≤ box SeedClosure (b+1) (s.J+1) := by
    have le : V ≤ box SeedClosure (q+1) (s.J+1):=PadeFiltered.rows_weighted_degree hp hl Crt word s U
    intro P hP l i out
    apply le hP
    intro pos
    apply out
    simp [PadeRank.positions] at pos ⊢
    omega
  have contact {y:SeedClosure} (hit:∃ u∈parents,K1_14_3.OnSeedFibre u y (v y)) :
      ∀ Q∈V,Q∈TerminalProjection.fibrePoint y (v y)^k := by
    rw [kr]
    rw [kr,Nat.add_sub_cancel] at above
    exact PadeBankRank.rows_contact Crt word U fits can above geo pass hit
  apply (Mix87Oct.bank_dimension Crt word s W U).trans
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul_left
  obtain ⟨ap,many,one,positive⟩:=legal
  have left : ∀ Q∈V,∀ y∈ys,Q∈TerminalProjection.fibrePoint y (v y)^k :=
    fun Q hQ y hy => contact (onS y hy).1 Q hQ
  have right : ∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^k :=
    fun Q hQ y hy => contact (onO y hy).1 Q hQ
  have hits := fun y (hy:y∈ys) => (onS y hy).2
  have miss := fun y (hy:y∈off) => (onO y hy).2
  have base:=Leaf86.scalar V (b+1) (s.J+1) k k ys off v dis sub left right
    G gp _ rfl ap hits miss le_rfl
  unfold price
  dsimp only
  by_cases zero:mode=0
  · obtain ⟨ga,op,few⟩:=one zero
    rw [ite_eq_left zero]
    exact Mix87.fast_bound G gp V (b+1) (s.J+1) k k ys off v sub left right hits miss ga op few
  rw [ite_eq_right zero]
  by_cases simple:mode=1
  · rw [ite_eq_left simple]
    exact base
  rw [ite_eq_right simple]
  have horiz:=bound G gp V (b+1) (s.J+1) k ys off v sub left right hits miss ap many (positive zero simple)
  split
  · exact horiz
  · exact le_min base horiz

def Blocked (parents:Finset Surface) (a n o:ℕ) : Prop :=
  ∀ (G:Pade.Row SeedClosure),G.primitive → G.graphDegree=a →
    ∀ (ys off:Finset SeedClosure) (v:SeedClosure→SeedClosure),
      ys.card=n → off.card=o → Disjoint ys off →
      (∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y=0) →
      (∀ y∈off,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y≠0) → False

open SpreadBucket (raw slope raw_affine affine_pos)
private theorem endcheck {s:Shape} {A nodes moment lo hi h sum:ℕ} {U:Fin 2→ℕ}
    (left:lo≤h) (right:h≤hi) (lastHeight:hi≤131071) (full:s.B*(131071-lo)≤s.m*A)
    (first:Oct86.rectDebit s.U lo nodes moment U+Oct86.area s.U U*(2*lo)*sum<Oct86.area s.U U*raw s A lo)
    (last:Oct86.rectDebit s.U hi nodes moment U+Oct86.area s.U U*(2*hi)*sum<Oct86.area s.U U*raw s A hi) :
    Oct86.rectDebit s.U h nodes moment U+Oct86.area s.U U*(2*h)*sum<Oct86.area s.U U*raw s A h := by
  let B:=(U 0+U 1+2)*moment+2*Oct86.area s.U U*sum
  have charge (t:ℕ) : Oct86.rectDebit s.U t nodes moment U+Oct86.area s.U U*(2*t)*sum=Oct86.area s.U U*nodes+t*B := by
    unfold Oct86.rectDebit B;ring
  have supply (t:ℕ) (l:lo≤t) (r:t≤hi) : Oct86.area s.U U*raw s A t =
      Oct86.area s.U U*raw s A lo+(t-lo)*(Oct86.area s.U U*slope s) := by
    rw [raw_affine l (r.trans lastHeight) full];ring
  rw [charge] at first
  rw [charge,supply hi (left.trans right) le_rfl] at last
  have core:=affine_pos left right first last
  change Oct86.rectDebit s.U h nodes moment U+Oct86.area s.U U*(2*h)*sum<Oct86.area s.U U*raw s A h
  rwa [charge,supply h left right]

theorem charged_block {h A e:ℕ} (hp:0<h) (hl:h≤131070) (hc:h<K1.p) {Dt:PoleData h}
    (Crt:CRTLift Dt) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (top:0<s.m*A) (small:s.m*A<K1.p)
    (hbox:∀ i, U i ≤ s.U) (bs:s.B<K1.p) (width:s.B*(131071-h)≤s.m*A)
    {nodes moment:ℕ} (nodeCap:P1_7_1.nodeRows s≤nodes) (poleCap:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    {f:K1_14.Equation} (prod:ProjectedProduct parents f) (ep:0<e) (deg:e≤f.natDegree)
    {a n o lo hi:ℕ} (mode cap:ℕ) (safe:Legal mode a n o)
    (left:lo≤h) (right:h≤hi) (hiD:hi<D)
    (narrow:s.J<D-hi) (wide:s.B*(D-lo)≤s.m*A) (full:2*D*maxOrder s e<s.m*A)
    (checked:Nat.ble (bankFee s A hi e mode a n o) cap = true)
    (first:Oct86.rectDebit s.U lo nodes moment U+Oct86.area s.U U*(2*lo)*cap<Oct86.area s.U U*volume (s.m*A) s.B s.J (D-lo))
    (last:Oct86.rectDebit s.U hi nodes moment U+Oct86.area s.U U*(2*hi)*cap<Oct86.area s.U U*volume (s.m*A) s.B s.J (D-hi)) :
    Blocked parents a n o := by
  intro G gp ga ys off v count offCount dis onS onO
  classical
  have sf:Legal mode G.graphDegree ys.card off.card:=by rwa [ga,count,offCount]
  let N:=s.m*A
  have recover:N-1+1=N:=by dsimp [N];omega
  have shapeWidth:K1_14_1.rawWidthCond h s (N-1) := by
    intro q hq j _
    rw [recover]
    exact (Nat.mul_le_mul_right _ hq).trans (width.trans (by dsimp [N];omega))
  have floor:=Oct86.rectRankFloor hp hl hc Crt word s (N-1) U hbox bs shapeWidth nodeCap poleCap
  rw [recover] at floor

  let F:=fun W=>finrank FX (rectEvaluated Crt word s W U)
  let bill:=price s A hi mode a n o
  have live (W:ℕ) (win:W<s.m*A) (ok:rectPower A h s W≤maxOrder s e) :
      F W ≤ Oct86.area s.U U*bill (rectPower A h s W) := by
    have est:=slice_bound hp hl Crt word U fits small geo pass ys off v dis gp onS onO
      mode hi W sf right hiD win ((Nat.mul_le_mul_left _ ok).trans_lt full)
    rw [ga,count,offCount] at est
    exact est
  have far (W:ℕ) (inside:W<s.m*A) (past:maxOrder s e<rectPower A h s W) : F W=0 := by
    have bounded : finrank FX (rectEvaluated Crt word s W U) ≤ KoalaRect.rectCapacity A h s e U (fun _=>0) W := by
      apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ prod.primitive.ne_zero deg (by omega) ep
      · intro P hP;exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U hP)
      · intro P hP;exact KoalaRect.rectEvaluated_axis Crt word hP
      · intro P hP hn;exact P0_10_1.leading_bound hp hl Crt word s W P (KoalaRect.rectEvaluated_le Crt word s W U hP) hn
      · intro P hP hn
        exact KoalaRect.rectDivides hp Crt word A s U small geo (fun q hq=>pass q hq s fits) prod inside hP hn
      · intro z
        simpa [KoalaRect.rectSlots,KoalaRect.area] using
          KoalaRect.rectSlots_antitone U (KoalaRect.axisDegree f) (Nat.zero_le z)
    rw [SpreadWindow.rect_zero A h e W s U (by omega) ep past] at bounded
    exact Nat.eq_zero_of_le_zero bounded
  have estimate:=SpreadBucket.sum_by_order hp F bill live far
  have alt:=Nat.ble_eq.mp checked
  rw [bank_eq] at alt
  have charged:∑ W∈range (s.m*A), F W ≤ Oct86.area s.U U*(2*h)*cap :=
    estimate.trans (Nat.mul_le_mul_left _ alt)

  have rlo : volume (s.m*A) s.B s.J (D-lo) = raw s A lo := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))]
    simp only [raw,Nat.mul_comm (D-lo)]
  have rhi : volume (s.m*A) s.B s.J (D-hi) = raw s A hi := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ narrow]
    simp only [raw,Nat.mul_comm (D-hi)]
  rw [rlo] at first
  rw [rhi] at last
  have contra := endcheck left right hiD.le wide first last
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left charged _)) contra

def bank : Shape := ⟨2953,4104,900,460000⟩
def sides : Fin 2 → ℕ := fun _ => 325269
def nodes : ℕ := 780113223614464
def pole : ℕ := 7866172868362
def room : ℕ := 944597303
private theorem node_cap : P1_7_1.nodeRows bank ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows bank (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (bank.m - 2 * bank.J) bank.J = 6 * nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_cap : P1_7_1.groupedPoleMoment bank.B bank.J ≤ pole :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)

private theorem first_pos : Oct86.rectDebit bank.U 2412 nodes pole sides +
    Oct86.area bank.U sides * (2*2412) * room <
    Oct86.area bank.U sides * volume (bank.m*179506) bank.B bank.J (131071-2412) := by decide +kernel

private theorem last_pos : Oct86.rectDebit bank.U 2669 nodes pole sides +
    Oct86.area bank.U sides * (2*2669) * room <
    Oct86.area bank.U sides * volume (bank.m*179506) bank.B bank.J (131071-2669) := by decide +kernel

def Paid (mode a n o:ℕ) : Prop :=
  Legal mode a n o ∧ Nat.ble (bankFee bank 179506 2669 34 mode a n o) room = true

theorem blocked {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {Dta:PoleData h} (Crt:CRTLift Dta) (word:K1.I→L) {envelope:Shape}
    (fits:TerminalBanks.inside bank envelope)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 envelope q)
    {f:Equation} (prod:ProjectedProduct parents f) (deg:34≤f.natDegree)
    {mode a n o:ℕ} (pay:Paid mode a n o) : Blocked parents a n o := by
  have width : bank.B * (131071-h) ≤ bank.m * 179506 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo 131071)).trans (by decide)
  exact charged_block (by omega) (by omega) (by change h < 2130706433; omega)
    Crt word sides fits (by decide) (by decide) (fun _ => by change 325269 ≤ 460000; decide)
    (by decide) width node_cap pole_cap geo pass prod (by decide) deg mode room pay.1
    lo hi (by decide) (by decide) (by decide) (by decide) pay.2 first_pos last_pos

#print axioms slice_bound
#print axioms blocked
end
end Research6966.Five93
