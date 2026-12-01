import ProximityPrize.SubmissionLower.R6966ProofPadeNativeQuotient
import ProximityPrize.SubmissionLower.R6966ProofRawPhysicalDegree
set_option Elab.async false

-- merged module R6966ProofPadePhysicalQuotient
section Merged_R6966ProofPadePhysicalQuotient

set_option Elab.async false

namespace Research6966.PadePhysicalQuotient
open Polynomial Finset
open K1_14 (Jet L Shape FX)
open K1_14_1 (PoleData CRTLift centerEval jetConstant RawSource)
open K1_14_1_4 (doubleMap specialized)
open K1_14_3 (SeedField SeedClosure Parent Surface fibreRow)
open PadeRank (Plane)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 18
set_option backward.isDefEq.respectTransparency false

private abbrev E:=SeedClosure
private abbrev f:=algebraMap SeedField E
private abbrev g:=PadeRawField.rawField

private theorem maps_raw (P:RawSource) : doubleMap f (doubleMap K1_14_1_4.evalRaw P)=doubleMap g P := by
  ext j i
  simp only [doubleMap,coe_mapRingHom,coeff_map,PadeRawField.rawField,RingHom.comp_apply]

private theorem maps_const {R K:Type*} [CommSemiring R] [CommSemiring K] (f:R→+*K) (c:R) :
    doubleMap f (jetConstant c)=jetConstant (f c) := by
  simp only [doubleMap,jetConstant,coe_mapRingHom,Polynomial.map_C,RingHom.comp_apply]

private theorem cancel_graph {K:Type*} [Field K] {G P Q:Plane K} (gn:G≠0)
    (a b c:K) (t:ℕ) (an:a≠0)
    (eq:(jetConstant a*G)^t*P=jetConstant c*((jetConstant b*G)^t*Q)) :
    P=jetConstant (c*b^t/a^t)*Q := by
  have bare:(jetConstant a)^t*P=jetConstant c*((jetConstant b)^t*Q) := by
    apply mul_left_cancel₀ (pow_ne_zero t gn)
    calc
      G^t*((jetConstant a)^t*P)=(jetConstant a*G)^t*P := by rw [mul_pow];ring
      _ = _ := eq
      _ = G^t*(jetConstant c*((jetConstant b)^t*Q)) := by rw [mul_pow];ring
  apply mul_left_cancel₀ (a:=jetConstant (a^t)) (C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ an)))
  rw [←mul_assoc,←map_mul,show a^t*(c*b^t/a^t)=c*b^t by field_simp,map_mul,map_pow]
  rw [map_pow,mul_assoc]
  exact bare

/-- The native quotient and integral physical quotient represent exactly
the same transformed row up to a scalar. This comparison is valid before
discarding any physical positions. -/
theorem compare {h} {D:PoleData h} (Crt:CRTLift D) {G:Pade.Row SeedField}
    (raw:PadeConcentration.Model Crt G) (native:PadeNativeQuotient.Native G) (gp:G.primitive)
    {P:K1_14_1.Source} {Q:Jet} {R:RawSource} (t debit:ℕ)
    (nativeEq:centerEval P=native.poly^t*Q)
    (rawEq:K1_14_1.forward Crt P=jetConstant ((K1_14_1.rawBlock D)^debit)*(raw.raw^t*R)) :
    raw.transform (fibreRow Q)=jetConstant (g ((K1_14_1.rawBlock D)^debit)*raw.scalar^t/native.scalar^t)*
      doubleMap g R := by
  let G₁:Plane E:=(G.map f).polynomial
  have nativeMap: fibreRow (centerEval P)=(jetConstant native.scalar*G₁)^t*fibreRow Q := by
    change doubleMap K1_14_3.seedGeneric (centerEval P)=_
    rw [nativeEq,map_mul,map_pow]
    change (fibreRow native.poly)^t*fibreRow Q=_
    rw [native.eq]
  have scalar (c:E) : raw.transform (jetConstant c)=jetConstant c := raw.transform.commutes c
  have eq:(jetConstant native.scalar*raw.transform G₁)^t*raw.transform (fibreRow Q)=
      jetConstant (g ((K1_14_1.rawBlock D)^debit))*
        ((jetConstant raw.scalar*raw.transform G₁)^t*doubleMap g R) := by
    calc
      _ = raw.transform (fibreRow (centerEval P)) := by
        rw [nativeMap,map_mul raw.transform,map_pow raw.transform,map_mul raw.transform,scalar]
      _ = doubleMap f (specialized Crt (centerEval P)) := raw.onRows _
      _ = _ := by
        rw [K1_14_1_4.specialized_center,maps_raw,rawEq,map_mul (doubleMap g),maps_const,
          map_mul (doubleMap g),map_pow (doubleMap g),raw.equation]
  have nz:G₁≠0 := (G.map f).polynomial_ne ((G.primitive_map f).mpr gp)
  exact cancel_graph (raw.leading nz).2.2 _ _ _ _ native.nonzero eq

/-- Each nonzero physical coefficient in the native quotient pays the
full graph weight. This also excludes the entire row when the weight
spent on its forced graph already exceeds the cutoff. -/
theorem support {h W:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Pade.Row SeedField} (raw:PadeConcentration.Model Crt G) (native:PadeNativeQuotient.Native G)
    (gp:G.primitive) {s:Shape} {P:K1_14_1.Source} {Q:Jet} {R:RawSource} (t:ℕ)
    (mem:P∈K1_14_1.complete Crt word s W) (nEq:centerEval P=native.poly^t*Q)
    (rEq:K1_14_1.forward Crt P=jetConstant ((K1_14_1.rawBlock D)^(s.B+s.J))*(raw.raw^t*R))
    (j i:ℕ) (nonzero:((raw.transform (fibreRow Q)).coeff j).coeff i≠0) :
    (131071-h)*i+(131071-h-1)*j+t*RawPhysicalDegree.weight (131071-h) (131071-h-1) raw.raw≤W := by
  have eq:=compare Crt raw native gp t (s.B+s.J) nEq rEq
  have nz:(R.coeff j).coeff i≠0 := by
    intro zero
    apply nonzero
    rw [eq]
    simp only [jetConstant,RingHom.comp_apply,coeff_C_mul,doubleMap,coe_mapRingHom,coeff_map,zero,map_zero,mul_zero]
  have rn:R≠0:=fun zero=>nz (by simp [zero])
  obtain ⟨S,Sid,weight⟩:=P0_10_1.complete_raw_bounded hp hl Crt word mem
  have cn:(jetConstant ((K1_14_1.rawBlock D)^(s.B+s.J)):RawSource)≠0 :=
    C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ (K1_14_1_4.rawBlock_monic D).ne_zero))
  have factor:=mul_left_cancel₀ cn (Sid.symm.trans rEq)
  have paid:=(RawPhysicalDegree.bounded_iff ..).mp weight
  rw [factor,RawPhysicalDegree.weight_product _ _ (pow_ne_zero _ raw.primitive.ne_zero) rn] at paid
  have pw:RawPhysicalDegree.weight (131071-h) (131071-h-1) (raw.raw^t)=
    t*RawPhysicalDegree.weight (131071-h) (131071-h-1) raw.raw := by
    simp [RawPhysicalDegree.weight,natDegree_pow]
  rw [pw] at paid
  have region:=(RawPhysicalDegree.bounded_iff (131071-h) (131071-h-1) _ R).mpr le_rfl
  have last:=region j i ((R.coeff j).coeff i).natDegree (leadingCoeff_ne_zero.mpr nz)
  omega

end
end Research6966.PadePhysicalQuotient

end Merged_R6966ProofPadePhysicalQuotient

-- merged module R6966ProofPadeCutoff
section Merged_R6966ProofPadeCutoff

set_option Elab.async false

namespace Research6966.PadeCutoff
open Polynomial Finset Module
open K1_14 (Shape Jet L FX shapeSum)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedClosure)
open KoalaRect (area rectCapacity rectDebit rectPower)
open scoped Polynomial
noncomputable section

/-- At each physical weight the bank obeys both the old ordinate-only
capacity and the independent graph restriction. -/
def capacity (A h e a n:ℕ) (s:Shape) (U:Fin 2→ℕ) (W:ℕ) : ℕ :=
  let step:=131071-h
  let k:=rectPower A h s W
  let b:=min s.B ((s.m*A-2*h*k)/step)
  let gain:=PadeRank.gain a n k (b+1) (s.J+1)
  min (rectCapacity A h s e U (fun _=>0) W)
    (((PadeFiltered.physicalWindow s.B s.J step W).card-gain)*area U)

/-- A strict inequality here is sufficient to exclude a graph of degree
a through n actual sheets. Every term is a natural-number expression. -/
def excluded (A h e a n:ℕ) (s:Shape) (U:Fin 2→ℕ) (nodes moment:ℕ) : Prop :=
  rectDebit h nodes moment U + ∑ W∈range (s.m*A),capacity A h e a n s U W <
    area U * shapeSum s (fun q j=>s.m*A+j-q*(131071-h))

theorem not_excluded {h A e:ℕ} (hp:0<h) (hl:h≤131070) (hc:h<K1.p) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (top:0<s.m*A) (small:s.m*A<K1.p)
    (hbox:U 0+U 1≤s.U) (bs:s.B<K1.p) (width:s.B*(131071-h)≤s.m*A)
    {nodes moment:ℕ} (nodeCap:P1_7_1.nodeRows s≤nodes) (poleCap:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    {f:K1_14.Equation} (prod:ProjectedProduct parents f) (ep:0<e) (deg:e≤f.natDegree)
    (ys:Finset SeedClosure) (v:SeedClosure→SeedClosure) {G:Pade.Row SeedClosure} (gp:G.primitive)
    (sheets:∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y=0) :
    ¬excluded A h e G.graphDegree ys.card s U nodes moment := by
  classical
  let N:=s.m*A
  have recover:N-1+1=N:=by dsimp [N];omega
  have shapeWidth:K1_14_1.rawWidthCond h s (N-1) := by
    intro q hq j _
    rw [recover]
    exact (Nat.mul_le_mul_right _ hq).trans (width.trans (by dsimp [N];omega))
  have floor:=KoalaRect.rectRankFloor hp hl hc Crt word s (N-1) U hbox bs shapeWidth nodeCap poleCap
  rw [recover] at floor
  have bounds (W:ℕ) (win:W∈range N) :
      finrank FX (KoalaRect.rectEvaluated Crt word s W U) ≤ capacity A h e G.graphDegree ys.card s U W := by
    have inside:W<s.m*A:=mem_range.mp win
    let r:=(s.m*A-1-W)/(2*h)
    have rd:r* (2*h)≤s.m*A-1-W:=Nat.div_mul_le_self _ _
    have psmall:r+1<K1.p:=by
      have le:r≤s.m*A-1-W:=Nat.div_le_self _ _
      omega
    have enough:W+2*h*r<s.m*A:=by rw [Nat.mul_comm (2*h) r];omega
    let low:=s.m*A-2*h*(1+r)
    have low_le:low≤W := by
      have split:=Nat.mod_add_div (s.m*A-1-W) (2*h)
      have rem:=Nat.mod_lt (s.m*A-1-W) (by omega : 0<2*h)
      change (s.m*A-1-W)%(2*h)+2*h*r=s.m*A-1-W at split
      dsimp only [low]
      rw [Nat.mul_add,Nat.mul_one]
      omega
    let b:=min s.B (low/(131071-h))
    have bw:(131071-h)*b≤W := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (min_le_right ..)).trans ((Nat.div_mul_le_self low _).trans low_le)
    have rank:=PadeFiltered.graph_rank hp hl Crt word U fits psmall enough (min_le_left ..) bw
      geo pass ys v gp sheets
    apply le_min
    · apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ prod.primitive.ne_zero deg (by omega) ep
      · intro P hP;exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U hP)
      · intro P hP;exact KoalaRect.rectEvaluated_axis Crt word hP
      · intro P hP hn;exact P0_10_1.leading_bound hp hl Crt word s W P (KoalaRect.rectEvaluated_le Crt word s W U hP) hn
      · intro P hP hn
        exact KoalaRect.rectDivides hp Crt word A s U small geo (fun q hq=>pass q hq s fits) prod inside hP hn
      · intro z
        simpa [KoalaRect.rectSlots,KoalaRect.area] using
          KoalaRect.rectSlots_antitone U (KoalaRect.axisDegree f) (Nat.zero_le z)
    · change _≤((PadeFiltered.physicalWindow s.B s.J (131071-h) W).card-
        PadeRank.gain G.graphDegree ys.card (1+r) (b+1) (s.J+1))*area U
      rw [Nat.sub_mul,Nat.add_comm 1 r]
      exact Nat.le_sub_of_add_le rank
  have sum:=Finset.sum_le_sum (s:=range N) bounds
  unfold excluded
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left sum _))


/-- Exhaustive graph classification for the production parents. Both receipt
families are tested at their minimum number of distinct ordinates. -/
theorem counted_packet {h A e c amax:ℕ} (hp:0<h) (hl:h≤131070) (hc:h<K1.p) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (top:0<s.m*A) (small:s.m*A<K1.p)
    (hbox:U 0+U 1≤s.U) (bs:s.B<K1.p) (width:s.B*(131071-h)≤s.m*A)
    {nodes moment:ℕ} (nodeCap:P1_7_1.nodeRows s≤nodes) (poleCap:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    (parents:Finset Surface) (nonempty:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q) (large:2≤e) (gap:2*c<e)
    (partialPrice:∀ a,amax<a → a≤c → excluded A h e a (e-c+a) s U nodes moment)
    (full:∀ a,e+1-(e+1)/2≤a → a≤e-c → excluded A h e a e s U nodes moment) :
    ∃ f:K1_14.Equation, ProjectedProduct parents f ∧
      (f.natDegree<e ∨ ∃ G:Pade.Row K1_14_3.SeedField,G.primitive ∧
        G.graphDegree≤amax ∧ Pade.Controls (G.map (algebraMap _ Pade.Native.Sep))
          (Pade.Native.sheets parents) c) := by
  classical
  obtain ⟨f,pf,alts⟩:=Pade.Native.packet_cases parents nonempty geo e c amax large gap
  refine ⟨f,pf,?_⟩
  by_cases low:f.natDegree<e
  · exact Or.inl low
  rcases alts with tooSmall|spread|graph
  · exact False.elim (low tooSmall)
  · obtain ⟨G,S,v,gp,onSheet,kind⟩:=spread
    have take : ∃ n,n≤S.card ∧ excluded A h e G.graphDegree n s U nodes moment := by
      rcases kind with ⟨lo,hi,count⟩|⟨lo,hi,count⟩
      · exact ⟨_,count,partialPrice _ lo hi⟩
      · exact ⟨_,count,full _ lo hi⟩
    obtain ⟨n,le,price⟩:=take
    obtain ⟨T,sub,size⟩:=exists_subset_card_eq le
    let emb:Pade.Native.Sep→+*SeedClosure:=(separableClosure K1_14_3.SeedField SeedClosure).val.toRingHom
    let pts:=T.image emb
    let slope (z:SeedClosure):=if H:∃ y∈T,emb y=z then emb (v H.choose) else 0
    have atPoint (y) (hy:y∈T) : slope (emb y)=emb (v y) := by
      have H:∃ z∈T,emb z=emb y:=⟨y,hy,rfl⟩
      simp only [slope,dite_eq_left H,emb.injective H.choose_spec.2]
    have kept:pts.card=n:=(card_image_of_injective _ emb.injective).trans size
    have prohibited:=not_excluded hp hl hc Crt word U fits top small hbox bs width nodeCap poleCap
      geo pass pf (by omega : 0<e) (by omega : e≤f.natDegree) pts slope ((G.primitive_map emb).mpr gp) (by
        intro y hy
        obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
        rw [atPoint z hz]
        obtain ⟨sheet,hit⟩:=onSheet z (sub hz)
        refine ⟨(Pade.Native.sheets_iff ..).mp sheet,?_⟩
        change (G.a.map emb).eval (emb z)*slope (emb z)-(G.b.map emb).eval (emb z)=0
        rw [atPoint z hz]
        simpa only [Pade.Row.err,map_sub,map_mul,eval_map_apply,map_zero] using congrArg emb hit)
    exact False.elim (prohibited (by rwa [Pade.Row.degree_map,kept]))
  · exact Or.inr graph

end
end Research6966.PadeCutoff

end Merged_R6966ProofPadeCutoff
