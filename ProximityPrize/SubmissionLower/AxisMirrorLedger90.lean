import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.AxisMirrorChain90
import ProximityPrize.SubmissionLower.AxisBank90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90.Mirror
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

open KoalaRect (rectDebit)
open SpreadInterval (D maxOrder)
open HelperWindowPrefix (volume)
open _root_.Research6969

open SpreadBucket (raw slope raw_affine affine_pos)
private theorem endcheck {s:Shape} {A nodes moment lo hi h sum:ℕ} {U:Fin 2→ℕ}
    (left:lo≤h) (right:h≤hi) (lastHeight:hi≤131071) (full:s.B*(131071-lo)≤s.m*A)
    (first:rectDebit lo nodes moment U+(2*lo)*sum<KoalaRect.area U*raw s A lo)
    (last:rectDebit hi nodes moment U+(2*hi)*sum<KoalaRect.area U*raw s A hi) :
    rectDebit h nodes moment U+(2*h)*sum<KoalaRect.area U*raw s A h := by
  let B:=(U 0+U 1+2)*moment+2*sum
  have charge (t:ℕ) : rectDebit t nodes moment U+(2*t)*sum=KoalaRect.area U*nodes+t*B := by
    unfold rectDebit B;ring
  have supply (t:ℕ) (l:lo≤t) (r:t≤hi) : KoalaRect.area U*raw s A t =
      KoalaRect.area U*raw s A lo+(t-lo)*(KoalaRect.area U*slope s) := by
    rw [raw_affine l (r.trans lastHeight) full];ring
  rw [charge] at first
  rw [charge,supply hi (left.trans right) le_rfl] at last
  have core:=affine_pos left right first last
  change rectDebit h nodes moment U+(2*h)*sum<KoalaRect.area U*raw s A h
  rwa [charge,supply h left right]


def mirror (s:Slice) : Fin 2 → ℕ := ![s.uy,s.ux]

theorem origin (u:Slice) {m h:ℕ} {D:PoleData h}
    (mcap:m*179516<K1.p) (inside:TerminalBanks.inside (u.form m) envelope)
    (Crt:CRTLift D) (word:K1.I→L)
    (geo:∀q∈parents,Parent q) (pass:∀q∈parents,TerminalBanks.Pass Crt word 179516 envelope q)
    {W:ℕ} (w:W<m*179516)
    (a:P ∈ rectEvaluated Crt word (u.form m) W (mirror u)) :
    Held u parents (rectPower 179516 h (u.form m) W) P := by
  let plan:=u.form m
  let box:=(mirror u)
  refine ⟨?_,?_⟩
  · have cap := K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word plan W box a)
    have x:= KoalaRect.rectEvaluated_axis Crt word a
    refine ⟨(jetDegree_le ..).mpr (fun j i n=>(cap j i n).1),?_,
      (axis_le ..).mpr (fun j i=>x j i 0), (axis_le ..).mpr (fun j i=>x j i 1)⟩
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro i
    rw [coeff_zero]
    by_contra hn
    exact hj.not_ge (cap j i hn).2.1
  · intro q hq
    let r:=(plan.m*179516-1-W)/(2*h)
    have eq:rectPower 179516 h plan W=r+1:=Nat.add_comm ..
    have can:r+1<K1.p:=by
      have t : r≤plan.m*179516-1-W:=Nat.div_le_self ..
      have l:plan.m*179516<K1.p:=mcap
      omega
    have cut : W+2*h*r < plan.m*179516 := by
      have t:r*(2*h) ≤ plan.m*179516-1-W:=Nat.div_mul_le_self ..
      rw [mul_comm (2*h)]
      have l:W<plan.m*179516:=w
      omega
    change OrderAt q P (rectPower 179516 h plan W)
    rw [eq]
    exact TerminalBanks.retained_order Crt word (geo q hq) (pass q hq)
      inside can cut (KoalaRect.rectEvaluated_le Crt word plan W box a)

theorem close {h:ℕ} (left:2394≤h) (right:h≤2619)
    {Dt:PoleData h} (Crt:CRTLift Dt) (word:K1.I→L)
    (geo:∀q∈parents,Parent q) (pass:∀q∈parents,TerminalBanks.Pass Crt word 179516 envelope q)
    (gp:G.primitive) {N:Native G} (wh:NativeWitnessBank.witnessed N parents H)
    (u:Slice) {m nodes moment:ℕ} (bank:Bank u.width m nodes moment)
    (hbox:u.ux+u.uy≤491000)
    (lo:24≤u.n) (cpos:0<u.c) (wide:2*u.c≤u.n)
    (r:Ready u N H) (lite:Bool) (hi0:lite=false→Within u N)
    (paid:check u m nodes moment lite=true) : False := by
  let s:=u.form m
  let A:=179516
  let U:=(mirror u)
  let e:=24
  let f:=H
  let loH:=2394
  let hiH:=2619
  have hp:0<h:=by omega
  have hl:h≤131070:=by omega
  have hc:h<K1.p:=by change h<2130706433;omega
  have ep:0<e:=by decide
  have top:0<s.m*A:=bank.pos
  have small:s.m*A<K1.p:=bank.small
  have room:U 0+U 1≤s.U:=(Nat.add_comm u.uy u.ux).le.trans hbox
  have bs:s.B<K1.p:=bank.band
  have fits:TerminalBanks.inside s envelope:=bank.fits
  have full:s.B*(D-loH)≤s.m*A:=bank.valid
  have width:s.B*(D-h)≤s.m*A:=(Nat.mul_le_mul_left _ (Nat.sub_le_sub_left left D)).trans full
  have narrow:s.J<D-hiH:=by change 900<131071-2619;decide
  have hiD:hiH<D:=by decide
  have prod:=wh.1
  have deg : e≤H.natDegree:=lo.trans r.order
  let total:=s.m*A
  have recover:total-1+1=total:=by dsimp [total];omega
  have shapeWidth:K1_14_1.rawWidthCond h s (total-1) := by
    intro q hq j _
    rw [recover]
    exact (Nat.mul_le_mul_right _ hq).trans (width.trans (by dsimp [total];omega))
  have floor:=KoalaRect.rectRankFloor hp hl hc Crt word s (total-1) U room bs shapeWidth bank.node bank.charge
  rw [recover] at floor
  let F:=fun W=>finrank FX (rectEvaluated Crt word s W U)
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


  have live (W:ℕ) (win:W<s.m*A) (_:rectPower A h s W≤1080) :
      F W ≤ 1*u.cost lite (rectPower A h s W) := by
    rw [one_mul]
    by_cases finite : Module.Finite FX (rectEvaluated Crt word s W U)
    · exact count gp r wh cpos wide lite hi0 _ (fun P p=>origin u bank.small fits Crt word geo pass win p)
    · unfold F;rw [Module.finrank_of_not_finite finite];exact Nat.zero_le _
  have tail (W:ℕ) (win:W<s.m*A) (late:1080<rectPower A h s W) : F W=0 :=
    far W win ((show maxOrder s e≤1080 from bank.cap).trans_lt late)
  have est:=SpreadBucket.sum_by_order (s:=s) (A:=A) (K:=1080) (scale:=1)
    hp F (u.cost lite) live tail
  rw [one_mul] at est
  have cap:∑ W∈range (s.m*A), F W ≤ 2*h*u.cook2394 lite :=
    est.trans (Nat.mul_le_mul_left _ (u.cook2394_ok (by omega) lite))
  simp only [check,Bool.and_eq_true] at paid
  obtain ⟨le,ri⟩:=paid
  have areaEq: KoalaRect.area U = KoalaRect.area u.box := Nat.mul_comm (u.uy+1) (u.ux+1)
  have debitEq (t:ℕ) : rectDebit t nodes moment U = rectDebit t nodes moment u.box := by
    unfold rectDebit
    rw [areaEq,show U 0+U 1=u.box 0+u.box 1 from Nat.add_comm u.uy u.ux]
  have first : rectDebit loH nodes moment U + (2*loH)*u.cook2394 lite < KoalaRect.area U*volume (s.m*A) s.B s.J (D-loH) := by rw [areaEq,debitEq]; exact Nat.ble_eq.mp le
  have last : rectDebit hiH nodes moment U + (2*hiH)*u.cook2394 lite < KoalaRect.area U*volume (s.m*A) s.B s.J (D-hiH) := by rw [areaEq,debitEq]; exact Nat.ble_eq.mp ri
  have rlo : volume (s.m*A) s.B s.J (D-loH) = raw s A loH := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))]
    simp only [raw,loH,D,Nat.mul_comm (131071-2394)]
  have rhi : volume (s.m*A) s.B s.J (D-hiH) = raw s A hiH := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ narrow]
    simp only [raw,Nat.mul_comm (D-hiH)]
  rw [rlo] at first
  rw [rhi] at last
  have contra := endcheck left right hiD.le full first last
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)) contra

theorem spend {h:ℕ} (left:2394≤h) (right:h≤2619)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (geo:∀q∈parents,Parent q) (pass:∀q∈parents,TerminalBanks.Pass Crt word 179516 envelope q)
    (gp:G.primitive) {N:Native G} (wh:NativeWitnessBank.witnessed N parents H)
    {n e c:ℕ} (order:n≤H.natDegree) (axisH:e≤axisDegree H 0)
    (grade:G.graphDegree=c) (cp:0<c) (nf:24≤n) (nc:2*c≤n)
    (cover:Covered c n e (axis N.poly 1) (axis N.poly 0)) : False := by
  obtain ⟨s,m,nodes,moment,lite,cc,nn,ee,bank,room,a,d,hi,bill⟩:=cover
  have r:Ready s N H := ⟨grade.trans cc.symm,a,d,nn.le.trans order,ee.le.trans axisH⟩
  have ok:lite=false → Within s N:=fun h=>⟨(hi h).1,(hi h).2⟩
  exact close left right Crt word geo pass gp wh s bank room (by omega) (by omega)
    (by omega) r lite ok bill


end Research6966.AxisWitness89.Ray90.Mirror
end

