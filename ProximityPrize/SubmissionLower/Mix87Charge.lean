import ProximityPrize.SubmissionLower.Mix87HFast
import ProximityPrize.SubmissionLower.Mix86Refine
import ProximityPrize.SubmissionLower.Mix86Fast
import ProximityPrize.SubmissionLower.Z6969Pack0589
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
namespace Research6966.Mix87Charge
open Research6966.Mix86
open Finset Polynomial Module
open K1_14 (Shape L Jet FX shapeSum)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedClosure ProjectedProduct)
open KoalaRect (area rectPower rectDebit rectEvaluated)
open SpreadInterval (D maxOrder upperBox)
open HelperWindowPrefix (volume)
open HelperWindowGrouping (sumCount sumCount_eq)
open Research6969.PhysicalWindow.Fast (mn mn_eq lp)
open PadeRank (Plane box)
open scoped Polynomial

/-- The certificate holds one ten-bit strip count per multiplicity.
    Clipping at the three admissibility constraints makes every natural a valid plan. -/
def cut86 (code b j k a : ℕ) : ℕ :=
  mn (Nat.mod (Nat.shiftRight code (Nat.mul 10 k)) 1024) (mn k (mn j (Nat.div b a)))

def cost86 (code m B J A hi a n o k:ℕ) : ℕ :=
  let W := Nat.sub (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 hi) (Nat.sub k 1))) 1
  let b := Nat.add (mn B (Nat.div (Nat.add W J) (Nat.sub 131071 hi))) 1
  let j := Nat.add J 1
  let t := cut86 code b j k a
  Nat.add (front b j k a n t)
    (tail (Nat.sub b (Nat.mul a t)) (Nat.sub j t) (Nat.sub k t) k n o)

def cost87 (code m B J A hi a n o k:ℕ) : ℕ :=
  let W := Nat.sub (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 hi) (Nat.sub k 1))) 1
  let b := Nat.add (mn B (Nat.div (Nat.add W J) (Nat.sub 131071 hi))) 1
  let j := Nat.add J 1
  cond (Nat.beq code 0) (Mix87.cost b j k k n o)
    (cost86 (Nat.sub code 1) m B J A hi a n o k)

def Safe (code a n o:ℕ) : Prop := code=0 → a=1 ∧ 2≤o ∧ o<n-1

def bank87 (code m B J A hi e a z:ℕ) : ℕ :=
  lp (fun r => cost87 code m B J A hi a (Nat.add (Nat.sub e z) a) (Nat.sub z a) (Nat.add r 1))
    (Nat.add (Nat.add J (Nat.div B e)) 1)

theorem bank87_eq (code:ℕ) (s:Shape) (A hi e a z:ℕ) :
    bank87 code s.m s.B s.J A hi e a z =
      ∑ i∈range (maxOrder s e),cost87 code s.m s.B s.J A hi a (e-z+a) (z-a) (i+1) := by
  let f := fun i=>cost87 code s.m s.B s.J A hi a (e-z+a) (z-a) (i+1)
  exact (Research6969.PhysicalWindow.Fast.rec_eq f f (fun _=>rfl) (maxOrder s e)).trans (sumCount_eq _ _)

private theorem bank_cut86 {K:Type*} [Field K] (V:Submodule K (Plane K))
    (code b j k:ℕ) (s off:Finset K) (v:K→K) (dis:Disjoint s off)
    (sub:V≤box K b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (G:Pade.Row K) (gp:G.primitive) {a:ℕ} (ga:G.graphDegree=a) (ap:1≤a)
    (hits:∀ y∈s,G.err v y=0) (misses:∀ y∈off,G.err v y≠0) :
    let t := cut86 code b j k a
    finrank K V ≤ front b j k a s.card t + tail (b-a*t) (j-t) (k-t) k s.card off.card := by
  let t:=cut86 code b j k a
  have safe : t≤min k (min j (b/a)) := by
    unfold t cut86
    simp only [mn_eq]
    exact min_le_right ..
  have tk := (le_min_iff.mp safe).1
  obtain ⟨tj,tdiv⟩:=le_min_iff.mp (le_min_iff.mp safe).2
  have tb : t*a≤b:= (Nat.le_div_iff_mul_le ap).mp tdiv
  exact (graph_bound V b j k k s off v dis sub onS onO G gp a ga ap hits misses t tk tj tb).trans
    (Nat.add_le_add (front_le b j k a s.card t tk tj tb ap)
      (tail_le (b-a*t) (j-t) (k-t) k s.card off.card (Nat.sub_le ..)))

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
    (ap:1≤G.graphDegree) (code hi W:ℕ) (safe:Safe code G.graphDegree ys.card off.card) (upper:h≤hi) (hiD:hi<D)
    (win:W<s.m*A) (paid:2*D*rectPower A h s W<s.m*A) :
    finrank FX (rectEvaluated Crt word s W U) ≤ area U *
      cost87 code s.m s.B s.J A hi G.graphDegree ys.card off.card (rectPower A h s W) := by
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
  apply (PadeBankRank.bank_dimension Crt word s W U).trans
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul_left
  by_cases zero : code=0
  · obtain ⟨one,po,many⟩:=safe zero
    have est:=Mix87.fast_bound G gp V (b+1) (s.J+1) k k ys off v sub
      (fun Q hQ y hy=>contact (onS y hy).1 Q hQ) (fun Q hQ y hy=>contact (onO y hy).1 Q hQ)
      (fun y hy=>(onS y hy).2) (fun y hy=>(onO y hy).2) one po many
    simp only [cost87,zero,Nat.beq_refl,Bool.cond_true,mn_eq]
    exact est
  · have ne:Nat.beq code 0=false:=by simpa [Bool.eq_false_iff,Nat.beq_eq] using zero
    have est:=bank_cut86 V (Nat.sub code 1) (b+1) (s.J+1) k ys off v dis sub
      (fun Q hQ y hy=>contact (onS y hy).1 Q hQ) (fun Q hQ y hy=>contact (onO y hy).1 Q hQ)
      G gp rfl ap (fun y hy=>(onS y hy).2) (fun y hy=>(onO y hy).2)
    simp only [cost87,ne,Bool.cond_false,cost86,mn_eq]
    exact est

open SpreadBucket (raw slope raw_affine affine_pos)
private theorem endcheck {s:Shape} {A nodes moment lo hi h sum:ℕ} {U:Fin 2→ℕ}
    (left:lo≤h) (right:h≤hi) (lastHeight:hi≤131071) (full:s.B*(131071-lo)≤s.m*A)
    (first:rectDebit lo nodes moment U+area U*(2*lo)*sum<area U*raw s A lo)
    (last:rectDebit hi nodes moment U+area U*(2*hi)*sum<area U*raw s A hi) :
    rectDebit h nodes moment U+area U*(2*h)*sum<area U*raw s A h := by
  let B:=(U 0+U 1+2)*moment+2*area U*sum
  have charge (t:ℕ) : rectDebit t nodes moment U+area U*(2*t)*sum=area U*nodes+t*B := by
    unfold rectDebit B;ring
  have supply (t:ℕ) (l:lo≤t) (r:t≤hi) : area U*raw s A t =
      area U*raw s A lo+(t-lo)*(area U*slope s) := by
    rw [raw_affine l (r.trans lastHeight) full];ring
  rw [charge] at first
  rw [charge,supply hi (left.trans right) le_rfl] at last
  have core:=affine_pos left right first last
  change rectDebit h nodes moment U+area U*(2*h)*sum<area U*raw s A h
  rwa [charge,supply h left right]

theorem charged_block {h A e:ℕ} (hp:0<h) (hl:h≤131070) (hc:h<K1.p) {Dt:PoleData h}
    (Crt:CRTLift Dt) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (top:0<s.m*A) (small:s.m*A<K1.p)
    (hbox:U 0+U 1≤s.U) (bs:s.B<K1.p) (width:s.B*(131071-h)≤s.m*A)
    {nodes moment:ℕ} (nodeCap:P1_7_1.nodeRows s≤nodes) (poleCap:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    {f:K1_14.Equation} (prod:ProjectedProduct parents f) (ep:0<e) (deg:e≤f.natDegree)
    {a z lo hi:ℕ} (code bound:ℕ) (ap:1≤a) (safe:Safe code a (e-z+a) (z-a)) (left:lo≤h) (right:h≤hi) (hiD:hi<D)
    (narrow:s.J<D-hi) (wide:s.B*(D-lo)≤s.m*A) (full:2*D*maxOrder s e<s.m*A)
    (checked:Nat.ble (bank87 code s.m s.B s.J A hi e a z) bound = true)
    (first:rectDebit lo nodes moment U+area U*(2*lo)*bound<area U*volume (s.m*A) s.B s.J (D-lo))
    (last:rectDebit hi nodes moment U+area U*(2*hi)*bound<area U*volume (s.m*A) s.B s.J (D-hi)) :
    Blocked parents e a z := by
  intro G gp ga ys off v count offCount dis onS onO
  classical
  have sf:Safe code G.graphDegree ys.card off.card := by rwa [ga,count,offCount]
  let N:=s.m*A
  have recover:N-1+1=N:=by dsimp [N];omega
  have shapeWidth:K1_14_1.rawWidthCond h s (N-1) := by
    intro q hq j _
    rw [recover]
    exact (Nat.mul_le_mul_right _ hq).trans (width.trans (by dsimp [N];omega))
  have floor:=KoalaRect.rectRankFloor hp hl hc Crt word s (N-1) U hbox bs shapeWidth nodeCap poleCap
  rw [recover] at floor

  let F:=fun W=>finrank FX (rectEvaluated Crt word s W U)
  let price:=cost87 code s.m s.B s.J A hi a (e-z+a) (z-a)
  have live (W:ℕ) (win:W<s.m*A) (ok:rectPower A h s W≤maxOrder s e) :
      F W ≤ area U*price (rectPower A h s W) := by
    have est:=slice_bound hp hl Crt word U fits small geo pass ys off v dis gp onS onO
      (ga.symm ▸ ap) code hi W sf right hiD win ((Nat.mul_le_mul_left _ ok).trans_lt full)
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
  have estimate:=SpreadBucket.sum_by_order hp F price live far
  have alt:=Nat.ble_eq.mp checked
  rw [bank87_eq] at alt
  have cap:∑ W∈range (s.m*A), F W ≤ area U*(2*h)*bound :=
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
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)) contra

end Research6966.Mix87Charge

