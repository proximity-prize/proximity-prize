/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Debit93

/- Marked rows use the exact off-grade, rather than independently maximizing
   two incompatible grades. High rows use the mixed Hilbert charge.
   Codex GPT-6 with the private Join6990 and gunjoh001 8991a39f (Apache-2.0). -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace Research6966.Debit93
noncomputable section
open _root_.Research6969
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open PadeNativeQuotient (Native axis)
open KoalaRect (axisDegree)
open Koala6993.Middle93
open Koala6978.ShaveS2Core
open scoped Classical

theorem selectBand {P:Jet} {H:Equation} {l w:ℕ} {bands:List (ℕ×ℕ)}
    (floor:l≤K1_14_2_2_2_1.seedDegree P) (high:∀ z,axis P z≤w)
    (cert:Cover P H l w (l-w) bands) (z:Fin 2) :
    ∃ t∈bands,axis P z≤t.1 ∧ axisDegree H z≤t.2 := by
  have sum : l ≤ axis P z + axis P (1-z) := by
    have h := floor.trans (Oct86.seedDegree_le_axis_sum P)
    fin_cases z
    · exact h
    · exact h.trans_eq (Nat.add_comm _ _)
  have other:=high (1-z)
  obtain ⟨t,mem,left,d,e,x,q,v,hd,he,small⟩:=cert _ (by omega) (high z)
  have lt:=(v z hd (he.trans (by omega))).trans_lt small
  refine ⟨t,mem,left,?_⟩
  by_contra! big
  exact (not_le_of_gt lt) (Nat.mul_le_mul_left q big)

theorem scale_upper : Jet88.price (Fintype.card I) 133740 179506 ^ 2 ≤ (scale:ℚ) := by
  rw [Jet88.price, show Fintype.card I = 262144 from Fintype.card_fin (2^18)]
  norm_num [scale]

theorem off_mono {w i o:ℕ} (width:w≤4193) (off:i≤o) :
    chargeOff w i ≤ chargeOff 4193 o :=
  Nat.mul_le_mul width (Nat.mul_le_mul_left _ (max_le_max (coeffP_mono off) (Nat.mul_le_mul_left _ off)))

variable {mx:ℕ} {u:P1.Words} {del:Finset I} {M:P1.ModelAt mx u del}
    {Γ T:Finset K} {F:P1.FamilyAt 179506 M Γ} {parents:Finset Surface}
    {f H J:Equation} {G:Pade.Row SeedField} {N:Native G}
theorem mark (S:Research6969.Off93.Parts F T parents N.poly f H J) (sub:T⊆Γ)
    (seed:K1_14_4.seedDegree f≤60000)
    (hi : M.overhead.toNat ≤ 2669) (dg : S.onEq.natDegree ≤ 63)
    {v : ℕ} (hn : H ≠ 0) (cap : KoalaRect.axisDegree H 1 ≤ v) :
    S.onLabels.card ≤ 2149680000 + grossH S.onEq.natDegree * v := by
  have sc : K1_14_4.seedDegree S.onEq ≤ 60000 := (Nat.le_add_left _ _).trans (S.seed.le.trans seed)
  have ch := Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 dg) 1) sc
  have pay := marked_count93 (F:=F) (S.onSub.trans sub) hi S.onEq S.primitive S.separable
    (by omega) (ch.trans_lt (by decide)) S.onRoots
  have cost := pay.trans (base_pay 0 (axisDegree_le_seedDegree S.onEq 1) dg)
  have pad : (0+coeffP 63)*60000 + 2*63^2 ≤ 2149680000 := by decide +kernel
  have sm := Nat.mul_le_mul_left (0+coeffP 63) sc
  have sq := Nat.pow_le_pow_left dg 2
  have rate : net 0 S.onEq.natDegree ≤ grossH S.onEq.natDegree := by
    unfold net grossH
    rw [Nat.sub_zero,mul_comm (coeffP _)]
    exact Nat.mul_le_mul_left _ (le_max_left ..)
  have pr := Nat.mul_le_mul rate ((axisDegree_le_of_dvd S.divides hn 1).trans cap)
  omega

theorem regular (S:Research6969.Off93.Parts F T parents N.poly f H J) (sub:T⊆Γ)
    (hi:M.overhead.toNat≤2669) (gp:G.primitive) (nl:2≤G.graphDegree) (hn:H≠0)
    {s t:ℕ×ℕ} (x:axis N.poly 0≤s.1) (y:axis N.poly 1≤t.1)
    (cx:axisDegree H 0≤s.2) (cy:axisDegree H 1≤t.2) {b:ℕ} (grade:f.natDegree≤b)
    (char:(2*G.graphDegree-1)*max 1 s.1<p) :
    S.onLabels.card ≤ face G.graphDegree b s t := by
  let shortBound:=max 1 s.1
  let longBound:=max 1 t.1
  let U : Fin 2→ℕ := ![shortBound,longBound]
  let V : Fin 2→ℕ := ![s.2,t.2]
  have pos : ∀ i,0<U i := by intro i; fin_cases i <;> simp [U,shortBound,longBound]
  have wide : ∀ i,axis N.poly i≤U i := by
    intro i;fin_cases i
    · exact x.trans (le_max_right _ _)
    · exact y.trans (le_max_right _ _)
  have narrow : ∀ i,axisDegree S.onEq i≤V i := by
    intro i
    apply (axisDegree_le_of_dvd S.divides hn i).trans
    fin_cases i
    · exact cx
    · exact cy
  have A (j:ℕ) : RectJet92.fits U (N.poly.coeff j) :=
    fun i z => (PadeNativeQuotient.axis_le ..).mp (wide z) j i
  have B : RectJet92.fits V S.onEq :=
    fun i z => (KoalaRect.axisDegree_le_iff ..).mp (narrow z) i
  have price := RectJet92.price_equation (d:=133740) F (S.onSub.trans sub) S.nz N gp nl pos A B char
    (by omega) (by decide) (by decide) (by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide)
    (by decide) (by
      intro z hz
      obtain ⟨q,hq,atQ⟩ := S.onSurface z hz
      exact NativeGraphMarks.mark_law N gp (mem_filter.mp hq).2 atQ) (by
      intro z hz
      simpa [NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using S.onRoots z hz)
  have bill := price.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left scale_upper (Nat.cast_nonneg _)))
  have cost : S.onLabels.card ≤ (2*G.graphDegree-1)*(shortBound+p*longBound) +
      RectJet92.rate (G.graphDegree-1) U S.onEq.natDegree V * scale := by
    exact_mod_cast bill
  have deg:=S.degree
  have large : S.onEq.natDegree≤b := by omega
  have sg : shortBound+p*longBound ≤ (p+1)*max shortBound longBound := by
    rw [Nat.add_mul,one_mul,Nat.add_comm (p * max shortBound longBound)]
    exact Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_left _ (le_max_right ..))
  refine cost.trans (Nat.add_le_add ?_ ?_)
  · rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ sg
  · rw [Nat.mul_comm _ scale]
    apply Nat.mul_le_mul_left
    unfold RectJet92.rate
    rw [show 6*(G.graphDegree-1)-1=6*G.graphDegree-7 by omega]
    exact Nat.add_le_add (Nat.mul_le_mul_right longBound (Nat.mul_le_mul_right shortBound (Nat.mul_le_mul_left 6 large))) le_rfl

theorem priceBand (S:Research6969.Off93.Parts F T parents N.poly f H J) (sub:T⊆Γ)
    (seed:K1_14_4.seedDegree f≤60000) (hi:M.overhead.toNat≤2669)
    (gp:G.primitive) (nl:2≤G.graphDegree) (hn:H≠0)
    {w l r b o c:ℕ} {ts:List (ℕ×ℕ)}
    (width:w≤4193) (floor:l≤K1_14_2_2_2_1.seedDegree N.poly) (high:∀ z,axis N.poly z≤r)
    (cert:Cover N.poly H l r (l-r) ts)
    (grade:f.natDegree≤b) (off:J.natDegree≤o)
    (ok:Fair G.graphDegree b o c ts) (small:∀ s∈ts,(2*G.graphDegree-1)*max 1 s.1<p) :
    S.onLabels.card+chargeOff w J.natDegree+152700002149680000≤274740684965377448 := by
  obtain ⟨s,hs,x,cx⟩:=selectBand floor high cert 0
  obtain ⟨t,ht,y,cy⟩:=selectBand floor high cert 1
  unfold Fair at ok
  split at ok
  · have on:=regular S sub hi gp nl hn x y cx cy grade (small s hs)
    exact (Nat.add_le_add_right (Nat.add_le_add on (off_mono width off)) _).trans (ok s hs t ht)
  · obtain ⟨sm,caps,tests⟩:=ok
    have eq:=S.degree
    have on:=mark S sub seed hi (by omega) hn (cy.trans (caps t ht))
    have le:S.onEq.natDegree≤b-J.natDegree:=by omega
    have mono:grossH S.onEq.natDegree≤grossH (b-J.natDegree):=
      Nat.mul_le_mul_left _ (max_le_max (coeffP_mono le) (Nat.mul_le_mul_left _ le))
    have pur:=on.trans (Nat.add_le_add_left (Nat.mul_le_mul_right c mono) _)
    exact (Nat.add_le_add_right (Nat.add_le_add pur (off_mono width le_rfl)) _).trans
      (tests ⟨J.natDegree,by omega⟩)

#print axioms priceBand
end
end Research6966.Debit93
