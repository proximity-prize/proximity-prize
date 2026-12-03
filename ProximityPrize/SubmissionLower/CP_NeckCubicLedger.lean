import ProximityPrize.SubmissionLower.CP_Batch_CubicContactCompulsory_111bac0d9b445f7d
import ProximityPrize.SubmissionLower.CP_NeckCubicSites
import ProximityPrize.SubmissionLower.CP_CubicContactCharts
set_option Elab.async false

-- merge9 module CP_NeckCubicLinear
section Merged_CP_NeckCubicLinear

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Research6977.NeckCubicLinear
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1 Research6975.HighPoleChart SingularRay
open LineBlocks LineRank LineContact LineSource AlternativeSource MixedContactSource
open scoped Polynomial Classical

private abbrev φ := algebraMap K L

def shape : MixedContactSource.Shape 1 :=
  ⟨⟨3,11,24,6000000000000,226*(p+1),by decide,by decide⟩,3,by decide,by decide,by decide⟩

abbrev price : ℕ := 30648000000000552
private theorem volume (J W d : ℕ) :
    (J+1)*W ≤ (∑ i:Fin (J+1), (W-d*i.val)) + d*(∑ i:Fin (J+1),i.val) := by
  rw [mul_sum,←sum_add_distrib]
  calc _ = ∑ _i:Fin (J+1), W := by simp
       _ ≤ _ := sum_le_sum (fun i _ => by omega)

private theorem rank {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ]
    (r h e : ℕ) (active : Finset κ) (size : Fintype.card ι=r) (other : Fintype.card κ+r=262144)
    (short : Fintype.card κ≤active.card+0) (lo : 2329≤h) (en : h≤e) :
    Module.finrank k (Outputs (shape) k ι κ e) <
      Module.finrank k (Inputs (shape) k ι κ active r h e) := by
  have act := card_le_univ active
  let cfg := shape
  let W := cfg.toShape.order*179720+cfg.extra*r+2*e*cfg.J
  have slots := volume cfg.J W (131071+h)
  change (cfg.J+1)*W ≤ (∑ i, width cfg r h e i) + _ at slots
  simp only [MixedContactSource.Outputs,MixedContactSource.Inputs,MixedContactSource.Source,MixedContactSource.Read,NodeAux,Layers,Box,Coeffs,ContactBasis.Witness,
    Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,dimLT,sum_const,card_univ,Fintype.card_fin,
    Fintype.card_coe,nsmul_eq_mul,mul_one,size]
  simp only [W,cfg,shape,MixedContactSource.Shape.axis,ContactBasis.Shape.order,ContactBasis.Shape.top,order,
      Nat.reduceAdd,Fin.sum_univ_two,show weight 0=1 from rfl,show weight 1=2130706433 from rfl,
      show K1.p=2130706433 from rfl,Nat.reduceSub,Nat.reduceMul,Nat.mul_one,Nat.cast_id,Nat.cast_ofNat,
      Nat.mul_zero,Nat.zero_mul,Nat.sub_zero,Nat.add_zero,Nat.zero_sub] at slots short ⊢
  simp only [←Nat.mul_assoc,←sum_mul,←mul_sum] at *
  have t0 : (∑ i:Fin 25, i.val)=300 := by decide +kernel
  have t1 : (∑ i:Fin 18, (24-(18-i.val+(3-i.val)+(3-i.val))+1)*(6000000000000-(3-i.val)*481539654084+1))=1593332286226755 := by decide +kernel
  have t2 : (∑ i:Fin 15, (24-(15-i.val)+1))=255 := by decide +kernel
  have t3 : (∑ i:Fin 24, (i.val+1)*(6000000000000-(24-i.val)+1))=1799999999997700 := by decide +kernel
  have t4 : (∑ i:Fin 24, (i.val+1)*(6000000000000-(24-i.val)*2130706433+1))=1794460163274500 := by decide +kernel
  simp only [t0,t1,t2,t3,t4] at slots ⊢
  omega
/-- A radial node still needing a count must have a genuinely quadratic
slope coefficient on its physical fibre. -/
def remaining {top u del} (M:P1.ModelAt top u del) (A B : Law L) : Finset I :=
  univ.filter fun i => ¬Usable A B (nodeL i) (φ (M.word i)) ∧ 1 < (atCentre (nodeL i) A).natDegree

private theorem count {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (lo:2329≤M.overhead) (hi:M.overhead≤2333) (A B:Law L)
    (sa:seedCap A 226) (sb:seedCap B 226) (ya:A.natDegree≤2) (yb:B.natDegree≤3)
    (prim:∀ x:L,atCentre x A≠0 ∨ atCentre x B≠0)
    (law:∀ z∈T,jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0)
    (few:(remaining M A B).card≤0) : T.card≤price := by
  let cfg:=shape
  let J:=univ.filter fun i:I=> ¬Usable A B (nodeL i) (φ (M.word i)) ∧ (atCentre (nodeL i) A).natDegree≤1
  let O:=univ\J
  let active:Finset O:=univ.filter fun i=>Usable A B (nodeL i.val) (φ (M.word i.val))
  have atJ (i:J) := (mem_filter.mp i.property).2
  have delta : 226*(p+1)=cfg.axis := rfl
  have alts (i:J) := DeepFiber.vertical_alternates (extraY:=1) 226 (by decide) M F T A B i.val 1
    (atJ i).2 yb sb (prim _) (RadialTemplate.first (atJ i).1) (atJ i).1 law
  rw [delta] at alts
  choose G cancel miss using alts
  have usable (i:active) := (mem_filter.mp i.property).2
  have q : cfg.q=3 := rfl
  choose dir hit using fun i:active => MixedContact.direction_at cfg.toShape 226 (by decide)
    (by change 226+p*226≤cfg.axis;rw [←delta];decide) A B (nodeL i.val.val) (φ (M.word i.val.val)) sa sb
    (usable i).choose (usable i).choose_spec.1 (usable i).choose_spec.2
    ((SingularRay.bounds A B _ _ (usable i).choose 226 3 sa sb (by omega) yb).1.trans q.ge)
  have total:Fintype.card O+J.card=262144 := by
    simp only [O,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact Nat.sub_add_cancel (show J.card≤262144 by simpa using card_le_univ J)
  have missed : (univ\active).image Subtype.val ⊆ remaining M A B := by
    intro i hi;obtain ⟨j,mem,rfl⟩:=mem_image.mp hi
    have bad : ¬Usable A B (nodeL j.val) (φ (M.word j.val)) := fun ok=>(mem_sdiff.mp mem).2 (mem_filter.mpr ⟨mem_univ _,ok⟩)
    exact mem_filter.mpr ⟨mem_univ _,bad,lt_of_not_ge (fun low=>(mem_sdiff.mp j.property).2 (mem_filter.mpr ⟨mem_univ _,bad,low⟩))⟩
  have num:=(card_le_card missed).trans few
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset (subset_univ _),card_univ] at num
  have enough:=rank (k:=L) (ι:=J) J.card M.overhead.toNat M.E.natDegree active (Fintype.card_coe J) total
    (by omega) (by omega) (by unfold P1.ModelAt.overhead;omega)
  have fee:=NeckMixedContact.of_local_nodes cfg (by decide) (by decide) M F T sub lo hi J
    G cancel miss active dir enough (fun i z hz ag=>hit i (M.label z) (liftPoly (F.scalar z))
    ((Polynomial.eval_map_apply φ _).trans (congrArg φ ag)) ((Research6975.HighCommonFactor.native_law ..).mp (law z hz)))
  exact fee.trans_eq (by decide)

theorem linear {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (lo:2329≤M.overhead) (hi:M.overhead≤2333) (A B:Law L)
    (sa:seedCap A 226) (sb:seedCap B 226) (ya:A.natDegree≤1) (yb:B.natDegree≤3)
    (prim:∀ x:L,atCentre x A≠0 ∨ atCentre x B≠0)
    (law:∀ z∈T,jetAt (Research6975.HighCommonFactor.native A B) (M.label z) (F.scalar z)=0) :
    T.card≤price := by
  apply count M F T sub lo hi A B sa sb (by omega) yb prim law
  have eq: remaining M A B=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi=>
    (not_lt_of_ge (natDegree_map_le.trans ya)) (mem_filter.mp hi).2.2)
  rw [eq,card_empty]

#print axioms linear
end
end Research6977.NeckCubicLinear

end Merged_CP_NeckCubicLinear

-- merge9 module CP_NeckCubicLedger
section Merged_CP_NeckCubicLedger

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Research6977.NeckCubicLedger
noncomputable section
open Finset Polynomial K1 K1_14 Lower6960
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (JetRow law cleared joint tags)
open MixedCubicChart (word chart)
open MixedCubicPole (Local base atTag parameter)
open scoped Polynomial Classical

open MixedCubicLedger (Certified vanishes)
/-- From an interpolating row with the local conditions and degree credit,
construct a nonzero ordinary equation on the original, unshortened words
and pay the degree-63 tariff. No vanishing of a quotient is assumed. -/
theorem count {w s T} (W:RetainedShortening.Word 179720 133503 w s T)
    (tag:K→L) (inj:Function.Injective tag) (A B:Ordinate) (an:A≠0) (ir:Irreducible (law A B))
    (Q:JetRow) (qn:Q≠0) (d J l U v:ℕ) (hJ:(joint Q).natDegree≤J) (hl:Q.natDegree≤l) (hU:(tags Q).natDegree≤U)
    (aY:A.natDegree≤2) (bY:B.natDegree≤3) (az:(zView A).natDegree≤v) (bz:(zView B).natDegree≤v)
    (lo:3≤J+2*l) (hi:J+2*l<64) (loc off:L[X]) (S:K → Polynomial L)
    (short:∀ z∈T,liftPoly (s z)=off+loc*S z) (size:∀ z∈T,(S z).natDegree≤d)
    (on:∀ z∈T,ordEval (tag z) (S z) A*(S z).derivative=ordEval (tag z) (S z) B)
    (src:∀ z∈T,Certified d l Q (law A B) (tag z) (S z)):
    T.card≤(Checkpoint.DirectionalPrice.rate (J+2*l)+(2*(J+2*l)-1))*(U+l*v)+(J+2*l-1)*(J+2*l):=by
  obtain ⟨j,D,factor,dn,_,ord,yd,wt,tt,nonzero⟩:=MixedCubicElimination.strip A B an ir Q qn
  let E:=cleared A B D
  have caps:=MixedCubicElimination.bounds A B D J l U v (wt.trans hJ) (yd.trans hl) (tt.trans hU) aY bY az bz
  let P:=MixedCubicRestore.restore E loc off
  have pn:P≠0:=MixedCubicRestore.live E nonzero loc off
  have py:P.natDegree≤J+2*l:=(MixedCubicRestore.degree ..).trans caps.1
  have pz:(zView P).natDegree≤U+l*v:=(MixedCubicRestore.width ..).trans caps.2
  have hits (z:K) (hz:z∈T):ordEval (tag z) (liftPoly (s z)) P=0:=by
    obtain ⟨I,n,b,localRows,cash⟩:=src z hz j (ord.trans hl)
    have root:=vanishes ir.ne_zero dn factor (tag z) (S z) (size z hz) I n b localRows cash
    have ev:=MixedCubicElimination.evaluate (ordEval (tag z) (S z)) A B D (S z).derivative (on z hz)
    change (ordEval _ _) E=_*word _ _ D at ev
    exact MixedCubicRestore.mark E loc off (tag z) _ _ (short z hz) (ev.trans (by rw [root,mul_zero]))
  exact (NeckCompulsoryWords.ordinate_price W tag inj P pn _ lo hi py hits).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ pz) (Nat.mul_le_mul_left _ py))

#print axioms count
end
end Research6977.NeckCubicLedger

end Merged_CP_NeckCubicLedger
