/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Select93
import ProximityPrize.SubmissionLower.Z6969Pack0520

/- Private Codex GPT-6 math lane, 179506. The partition adapts the
gunjoh001 OffFirst construction via Off6990, Apache-2.0. It handles
arbitrary ModelAt and uses the actual paid local axis in the off bill. -/
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.Off93
noncomputable section
open K1 (K p)
open K1_14 (Jet Equation Seeds FX graphEval atX jetAt)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open Research6966
open Finset Polynomial
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def OnSurface {mx u del} {M:P1.ModelAt mx u del} {Γ} (F:P1.FamilyAt 179506 M Γ)
    (q:Surface) (z:K) : Prop := ∀ P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0

/-- The non-native word tariffs are valid on the exclusive quotient because
a label that is not a root of the global off-graph polynomial has an actual
on-graph parent. Counting the entire specialized off factor first also gives
the exact seed credit of the original full projection. -/
structure Parts {mx u del} {M:P1.ModelAt mx u del} {Γ} (F:P1.FamilyAt 179506 M Γ) (T:Finset K)
    (parents:Finset Surface) (G:Jet) (f H J:Equation) where
  onEq:Equation
  offLabels:Finset K
  onLabels:Finset K
  full_eq:f=J*onEq
  divides:onEq∣H
  nz:onEq≠0
  primitive:onEq.IsPrimitive
  separable:(onEq.map (algebraMap Seeds SeedField)).Separable
  degree:J.natDegree+onEq.natDegree=f.natDegree
  seed:K1_14_4.seedDegree J+K1_14_4.seedDegree onEq=K1_14_4.seedDegree f
  onSub:onLabels⊆T
  offSub:offLabels⊆T
  partition:onLabels.card+offLabels.card=T.card
  onRoots:∀z∈onLabels,(onEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  offRoots:∀z∈offLabels,(J.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  onSurface:∀z∈onLabels,∃q∈NearBook.owning G parents,OnSurface F q z

theorem parts {mx u del} {M:P1.ModelAt mx u del} {Γ} (F:P1.FamilyAt 179506 M Γ) {T:Finset K}
    (parents:Finset Surface) (G:Jet) {f H J:Equation} (full:JointProjection.Product parents f)
    (on:JointProjection.Product (NearBook.owning G parents) H) (off:JointProjection.Product (NearBook.outside G parents) J)
    (marks:∀z∈T,∃q∈parents,OnSurface F q z) : Nonempty (Parts F T parents G f H J) := by
  classical
  have union:NearBook.outside G parents∪NearBook.owning G parents=parents:=by
    ext q;simp only [NearBook.outside,NearBook.owning,mem_union,mem_filter];tauto
  obtain ⟨Q,eq,dvd,nz,deg,sep⟩:=JointProjection.exclusive off on (union ▸ full)
  let val (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let B:=T.filter (fun z=>val z J=0)
  let A:=T\B
  have cap:B⊆T:=filter_subset _ _
  have aSub:A⊆T:=sdiff_subset
  have miss z (hz:z∈A):val z J≠0:=fun hit=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨aSub hz,hit⟩)
  have from_mark z (q:Surface) (atQ:OnSurface F q z) (s:Equation) (mem:C s∈q.asIdeal): val z s=0:=by
    simpa only [jetAt,Polynomial.eval₂_C,Polynomial.coe_eval₂RingHom,val] using atQ _ mem
  have root z (hz:z∈A): val z Q=0:=by
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    have h:=from_mark z q atQ f (full.vanishes hq)
    rw [eq,map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (miss z hz)
  have read (z) (q:Equation):val z q=(q.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by simp [val,Polynomial.eval_map]
  refine ⟨⟨Q,B,A,eq,dvd,nz,(JointProjection.remainder on dvd).1,sep,deg,?_,aSub,cap,card_sdiff_add_card_eq_card cap,
    fun z hz=>(read z Q).symm.trans (root z hz),fun z hz=>(read z J).symm.trans (mem_filter.mp hz).2,?_⟩⟩
  · rw [eq,K1_14_4.seedDegree_mul off.primitive.ne_zero nz]
  · intro z hz
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    by_cases owner:G∈q.asIdeal
    · exact ⟨q,mem_filter.mpr ⟨hq,owner⟩,atQ⟩
    · exact (miss z hz (from_mark z q atQ J (off.vanishes (mem_filter.mpr ⟨hq,owner⟩)))).elim

end
end Research6969.Off93

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Koala6993.Middle93
noncomputable section
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Research6966 Research6969 Research6966.AxisWitness89
open Koala6978.ShaveS2Core
open scoped Classical

def LocalAxis (w:ℕ) (parents : Finset Surface) : Prop :=
  ∀ q ∈ parents, ∃ T : Equation, T ≠ 0 ∧ C T ∈ q.asIdeal ∧ axisDegree T 1 ≤ w

theorem axisOfFactor {w:ℕ} {parents : Finset Surface} (geo : ∀ q ∈ parents, Parent q)
    {f H : Equation} (pr : ProjectedProduct parents f) (localW : LocalAxis w parents)
    (dvd : H ∣ f) (ir : Irreducible H) : axisDegree H 1 ≤ w := by
  have hp := isPrimitive_of_dvd pr.primitive dvd
  have pos : H.natDegree ≠ 0 := fun h => ir.not_isUnit (JointOwnership.zero_grade_unit hp h)
  obtain ⟨B,eq⟩ := dvd
  have bp := isPrimitive_of_dvd pr.primitive (show B∣f from ⟨H,eq.trans (mul_comm ..)⟩)
  have dk := congrArg natDegree eq
  rw [natDegree_mul hp.ne_zero bp.ne_zero] at dk
  obtain ⟨q,hq,out⟩ : ∃ q ∈ parents, C B ∉ q.asIdeal := by
    by_contra! h
    have := natDegree_le_of_dvd (NativeOrdinateMass.divides_of_member pr h) bp.ne_zero
    omega
  have hit := pr.vanishes q hq
  rw [eq,map_mul] at hit
  have own := (q.isPrime.mem_or_mem hit).resolve_right out
  obtain ⟨A,ap,ai,_⟩ := irreducible_sheet89 (geo q hq)
  have ass := ai.associated_of_dvd ir (cut_ground ap own)
  obtain ⟨T,tn,mem,cap⟩ := localW q hq
  obtain ⟨R,er⟩ := ass.dvd'.trans (cut_ground ap mem)
  have rn := right_ne_zero_of_mul (er ▸ tn : H*R ≠ 0)
  rw [er,KoalaRect.axisDegree_mul hp.ne_zero rn] at cap
  omega

def chargeOff (w i:ℕ) := w * grossH i

theorem off_add (w a b:ℕ) (le:a+b≤63) :
    chargeOff w a + chargeOff w b ≤ chargeOff w (a+b) := by
  have h := regular_add a b le
  unfold regularL at h
  rw [← Nat.mul_add] at h
  unfold chargeOff
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left h (by decide))

theorem off_cost (w i x:ℕ) (le:x≤w) : net 0 i * x ≤ chargeOff w i := by
  have h : net 0 i ≤ grossH i := by
    unfold net grossH
    rw [Nat.sub_zero,mul_comm (coeffP i)]
    exact Nat.mul_le_mul_left _ (le_max_left ..)
  rw [mul_comm]
  exact Nat.mul_le_mul le h

variable {mx:ℕ} {u:P1.Words} {del:Finset I} {M:P1.ModelAt mx u del}
    {Γ:Finset K} {F:P1.FamilyAt 179506 M Γ}

theorem off_count93 {w:ℕ} {T : Finset K} {parents : Finset Surface} {G : Jet} {f H J : Equation}
    (S : Research6969.Off93.Parts F T parents G f H J)
    (sub : T ⊆ Γ) (geo : ∀ q ∈ parents, Parent q) (pr : ProjectedProduct parents f)
    (localW : LocalAxis w parents) (hi : M.overhead.toNat ≤ 2669)
    (sc : seedDegree f ≤ 60000) (dg : J.natDegree ≤ 63)
    (off : JointProjection.Product (NearBook.outside G parents) J) :
    S.offLabels.card ≤ 2149680000 + chargeOff w J.natDegree := by
  have jc : seedDegree J ≤ 60000 := (Nat.le_add_right _ _).trans (S.seed.le.trans sc)
  have dvd : J ∣ f := ⟨_,S.full_eq⟩
  have cost := recursive_pay93 (F:=F) 0 (chargeOff w) 63 le_rfl (off_add w) hi _ (S.offSub.trans sub)
    off.primitive off.separable dg le_rfl jc
    (fun H d ir => off_cost _ _ _ (axisOfFactor geo pr localW (d.trans dvd) ir)) S.offRoots
  have pad : (0+coeffP 63)*60000 + 2*63^2 ≤ 2149680000 := by decide +kernel
  have sm := Nat.mul_le_mul_left (0+coeffP 63) jc
  have sq := Nat.pow_le_pow_left dg 2
  omega

/-- Only the on-graph price is still a parameter. A caller may use any
tighter certified axis, e.g. 4190 in the candidate terminal schedule. -/
theorem combine93 {D:PoleData M.overhead.toNat} (Crt:CRTLift D) (word:I→L)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2669)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    {w:ℕ} (width:w≤4193) (localW:LocalAxis w parents)
    {f:Equation} (pr:ProjectedProduct parents f)
    (sc:seedDegree f≤60000) {T:Finset K} (sub:T⊆Γ)
    (book:Γ.card≤T.card+152700000000000000)
    (marks:∀ z∈T,∃ q∈parents,Research6969.Off93.OnSurface F q z)
    (price:∀ (G:Pade.Row SeedField) (N:PadeNativeQuotient.Native G) {H J:Equation}
      (S:Research6969.Off93.Parts F T parents N.poly f H J),
      G.primitive → G.graphDegree≤6 → 40≤f.natDegree →
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
        (Research6966.Five93.limit (min f.natDegree 55) G.graphDegree) →
      NativeWitnessBank.witnessed N (NearBook.owning N.poly parents) H →
      J.natDegree≤Research6966.Five93.limit (min f.natDegree 55) G.graphDegree-G.graphDegree →
      S.onLabels.card+chargeOff w J.natDegree+152700002149680000≤274740684965377448) :
    Γ.card≤274740684965377448 := by
  have witness:LocalWidth93 parents := by
    intro q hq
    obtain ⟨R,nz,mem,cap⟩:=localW q hq
    exact ⟨R,nz,mem,cap.trans width⟩
  have roots : ∀ z∈T, (f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0 := by
    intro z hz
    obtain ⟨q,hq,atQ⟩:=marks z hz
    simpa only [K1_14.jetAt,Polynomial.eval₂_C,Polynomial.coe_eval₂RingHom,Polynomial.eval_map] using
      atQ (C f) (pr.vanishes q hq)
  rcases Research6966.Five93.packet93 (F:=F) Crt word lo hi geo pass witness pr sc sub roots with paid|⟨dg,G,gp,cap,small,ctl⟩
  · exact book.trans paid
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  obtain ⟨H,J,seen,off,lim,_⟩ := NearTerminal.partition geo pr _ (small.trans_lt (by omega)) N gp ctl
  obtain ⟨S⟩ := Research6969.Off93.parts F parents N.poly (Or.inl pr) (Or.inl seen.1) off marks
  have due := off_count93 S sub geo pr localW hi sc (by omega) off
  have on := price G N S gp cap dg ctl seen lim
  have partition := S.partition
  omega

#print axioms off_count93
#print axioms combine93
end
end Koala6993.Middle93
