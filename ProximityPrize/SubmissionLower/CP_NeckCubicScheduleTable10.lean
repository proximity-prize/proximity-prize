import ProximityPrize.SubmissionLower.CP_CubicHelperBand07
import ProximityPrize.SubmissionLower.CP_NeckCubicLedger
import ProximityPrize.SubmissionLower.CP_CubicContactWindows
set_option Elab.async false

-- merge9 module CP_NeckCubicContact
section Merged_CP_NeckCubicContact

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Research6977.NeckCubicRow
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (law JetRow)
open MixedCubicRationalSite (invoice)
open MixedCubicDeepSites (DeepFibre)
open MixedCubicMarkedPoles (Points)
open scoped Classical Polynomial BigOperators

open MixedCubicMarkedRow (Schedule produce)
private abbrev φ := algebraMap K L

/-- Agreement sets and all four local witnesses on one row from the model.
The source dimension and weight inputs are numeric. -/
theorem selected_row {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ)
    (lo : 2329≤M.overhead) (hi : M.overhead≤2333) (G : Jet) (gi : Irreducible G) (gs : G.natDegree=1)
    (src : MixedCubicNative.NativeLaw G) (two : src.A.natDegree=2)
    (D : PoleData M.overhead.toNat) (free : ∀ i j,(D.block i).eval (nodeL j)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z)) :
    let v := MixedCubicNative.tagWidth G
    let h := M.overhead.toNat
    (MixedCubicNative.OnCubic M F G).card ≤ 17397674102538474+54001*v ∨
    ∃ (C H : Finset I) (T : Finset K) (S : K → L[X]) (loc off : L[X]) (recv : I → L)
      (a b : Ordinate) (D : PoleData h), C.card<54000 ∧ H⊆univ \ C ∧ T⊆Γ ∧
      (MixedCubicNative.OnCubic M F G).card≤T.card+(C.card+2)*v+H.card*v/21 ∧
      loc=FrobeniusLocator.locator nodeL C ∧ Set.InjOn S (T:Set K) ∧
      (∀ z∈T,liftPoly (F.scalar z)=off+loc*S z ∧ (S z).natDegree≤131071+h-C.card) ∧
      a≠0 ∧ a.natDegree=2 ∧ b.natDegree≤3 ∧ (zView a).natDegree≤v ∧ (zView b).natDegree≤v ∧ Irreducible (law a b) ∧
      (∀ z∈T,ordEval (φ (M.label z)) (S z) a*(S z).derivative=ordEval (φ (M.label z)) (S z) b) ∧
      (∀ i j,(D.block i).eval (nodeL j)≠0) ∧
      (∀ i∈H,Polynomial.X^3 ∣ MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) (nodeL i) (Polynomial.C (Polynomial.C (recv i))) 1 (law a b)) ∧
      ∀ (r : Schedule) (W : ℕ),v≤r.U → 0<W → r.Room h (univ \ C).card H.card v (131071+h-C.card) W →
        ∃ Q : JetRow,Q≠0 ∧ Q.natDegree≤r.l ∧ (MixedCubicElimination.joint Q).natDegree≤r.J ∧
          (MixedCubicElimination.tags Q).natDegree≤r.U ∧ MixedCubicWeight.height (131071+h-C.card) Q<W ∧
          ∀ z∈T, let t := φ (M.label z)
            ∃ hits ⊆ univ \ C, hits.card=179720-C.card ∧ (∀ i∈hits,(S z).eval (nodeL i)=recv i) ∧
            (∀ i∉C,(S z).eval (nodeL i)=recv i → ∃ cost≤3,
              (Polynomial.X^cost∣MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) (nodeL i)
                (Polynomial.C (Polynomial.C (recv i))) 1 (law a b)) ∧ (3≤cost → i∈H) ∧
              ∀ j,MixedCubicLedger.Site t (S z) Q (law a b) (nodeL i) (if i∈H then r.hit+r.extra else r.hit) cost j) ∧
            (∀ i∉C,i∉H → MixedCubicLedger.Site t (S z) Q (law a b) (nodeL i) 1 0 0) ∧
            (∃ fail : Finset H,fail.card≤20 ∧ ∀ i∉fail,(S z).eval (nodeL i)≠recv i → ∀ j,
              MixedCubicLedger.Site t (S z) Q (law a b) (nodeL i) r.alternate 2 j) ∧
            ∀ i (x:Points D i),let k := (D.block i).rootMultiplicity (x:L)
              ∃ cost≤3*k+1,(∃ B : (MixedCubicPole.Local t)[X],Polynomial.X^cost ∣
                MixedCubicChart.chart (MixedCubicPole.base t) (MixedCubicPole.parameter t) x B k (law a b)) ∧
                ∀ j,MixedCubicLedger.Site t (S z) Q (law a b) x (k*r.pole) cost j := by
  intro v h
  obtain ⟨removed,T,loc,off,S,a,b,_,subT,fee,locator,_,words,an,ay,by',az,bz,ir,onLaw,exit⟩ :=
    NeckCubicSites.selected M F lo hi G gi gs src two
  rcases exit with paid|⟨small,noFourth,cover⟩
  · exact Or.inl paid
  right
  let recv (i : I) := (φ (M.word i)-off.eval (nodeL i))/loc.eval (nodeL i)
  let E : Finset I := univ \ removed
  let H := E.filter fun i => Polynomial.X ^ 3 ∣ MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X])
    (nodeL i) (Polynomial.C (Polynomial.C (recv i))) 1 (law a b)
  have subH : H⊆E := filter_subset ..
  change MixedCubicDeepSites.Guarded H T nodeL recv _ S a b v at cover
  obtain ⟨shape,kept,kt,guards,regular⟩ := cover
  have ks : kept⊆Γ := kt.trans (subT.trans (filter_subset ..))
  have guardFee : (T \ kept).card≤H.card*v/21 := (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm .. ▸ guards)
  have td := card_sdiff_add_card_eq_card kt
  change (MixedCubicNative.OnCubic M F G).card≤T.card+(removed.card+2)*v at fee
  have inj : Set.InjOn S (kept : Set K) := by
    intro z hz y hy eq
    apply F.distinct (ks hz) (ks hy)
    apply Polynomial.map_injective _ φ.injective
    change liftPoly (F.scalar z)=liftPoly (F.scalar y)
    rw [(words z (kt hz)).1,(words y (kt hy)).1,eq]
  refine ⟨removed,H,kept,S,loc,off,recv,a,b,D,small,subH,ks,by omega,locator,inj,
    fun z hz=>words z (kt hz),an,ay,by',az,bz,ir,fun z hz=>onLaw z (kt hz),free,fun i mem=>(mem_filter.mp mem).2,?_⟩
  intro r W fits wp room
  have hp : h<p := (show h≤2333 by dsimp [h];omega).trans_lt (by decide)
  obtain ⟨Q,ql,sl,jo,ta,height,hitRows,ordinaryMiss,poleRows⟩ :=
    produce D hp removed H subH recv loc off locator free a b v shape an ir ay.le by' az bz r fits (131071+h-removed.card) W
      (by omega) wp room
  refine ⟨Q,ql,sl,jo,ta,height,?_⟩
  intro z hz t
  have word := (words z (kt hz)).1
  have mark := F.mark z (ks hz)
  have supply := Finset.le_card_sdiff removed mark.bad.support
  obtain ⟨used,usedSub,usedSize⟩ := exists_subset_card_eq (s:=mark.bad.support \ removed)
    ((Nat.sub_le_sub_right mark.bad.agreement removed.card).trans supply)
  have use (i : I) (iok : i∈used) := mem_sdiff.mp (usedSub iok)
  refine ⟨used,fun i iok => mem_sdiff.mpr ⟨mem_univ _,(use i iok).2⟩,usedSize,?_,?_,?_,?_,?_⟩
  · intro i iok
    have orig := (Polynomial.eval_map_apply (p:=F.scalar z) φ (node i)).trans (congrArg φ (mark.scalar_hits i (use i iok).1))
    change (liftPoly (F.scalar z)).eval (nodeL i) = φ (M.word i) at orig
    rw [word,eval_add,eval_mul] at orig
    have ln : loc.eval (nodeL i)≠0 := by
      rw [locator]; exact fun zero => (use i iok).2 ((FrobeniusLocator.Principal.locator_eval_zero_iff nodeL
        (φ.injective.comp node.injective) removed i).mp zero)
    apply (eq_div_iff ln).mpr; linear_combination orig
  · intro i left hit
    obtain ⟨cost,cap,order,site⟩ := MixedCubicMarkedNodes.hit_site t (nodeL i) (recv i) (S z) Q (law a b) _ hit
      (hitRows i left) (noFourth i left)
    exact ⟨cost,cap,order,fun high=>mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,left⟩,(pow_dvd_pow _ high).trans order⟩,site⟩
  · exact (ordinaryMiss t (S z) (onLaw z (kt hz))).1
  · obtain ⟨fail,size,good⟩ := regular z hz
    exact ⟨fail,size,fun i mem miss => (ordinaryMiss t (S z) (onLaw z (kt hz))).2 i miss (good i mem miss)⟩
  · exact poleRows (M.label z) (F.scalar z) (S z) (res z (ks hz)) word

#print axioms selected_row
#print axioms produce
end
end Research6977.NeckCubicRow


namespace Research6977.NeckCubicWordCount
noncomputable section
open Finset Polynomial K1 K1_14 K1_14_1 Lower6960
open CurvatureSquares (Ordinate ordEval zView)
open MixedCubicElimination (JetRow law joint tags)
open MixedCubicMarkedRow (Schedule)
open MixedCubicMarkedPoles (Points)
open MixedCubicStripSum (Fits)
open MixedCubicLedger (Site Certified)
open MixedCubicWordCount (Windows tariff)
open scoped Polynomial Classical BigOperators

private abbrev φ := algebraMap K L

private def code : I ↪ L := ⟨nodeL,φ.injective.comp node.injective⟩

private theorem point_root {h : ℕ} (D : PoleData h) (i : Fin 2) {x : L} (mem : x∈Points D i) :
    (D.block i).IsRoot x :=
  (mem_roots (D.monic i).ne_zero).mp (Multiset.mem_toFinset.mp mem)

/-- Glue the contacts on the actual received coordinates and on the two
blocks. Both native degree credits use exactly the orders later stripped. -/
private theorem word_certificate {h : ℕ} {α : Type*} (D : PoleData h)
    (C H : Finset I) (subH : H⊆univ\C)
    (free : ∀ i j,(D.block i).eval (nodeL j)≠0)
    (recv : I → L) (A B : Ordinate) (an : A≠0) (ir : Irreducible (law A B))
    (ay : A.natDegree=2) (by' : B.natDegree≤3)
    (deepOrders : ∀ i∈H,Polynomial.X^3 ∣
      MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) (nodeL i) (Polynomial.C (Polynomial.C (recv i))) 1 (law A B))
    (T : Finset α) (S : α → L[X]) (tag : α → L) (inj : Set.InjOn S (T:Set α))
    (d : ℕ) (dp : 0<d) (size : ∀ z∈T,(S z).natDegree≤d) (r : Schedule) (Q : JetRow) (W : ℕ)
    (height : MixedCubicWeight.height d Q<W)
    (fits : Fits r (univ\C).card (179720-C.card) H.card d (2*h) W)
    (sites : ∀ z∈T, let t := tag z
      ∃ hits ⊆ univ\C, hits.card=179720-C.card ∧ (∀ i∈hits,(S z).eval (nodeL i)=recv i) ∧
      (∀ i∉C,(S z).eval (nodeL i)=recv i → ∃ cost≤3,
        (Polynomial.X^cost∣MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) (nodeL i)
          (Polynomial.C (Polynomial.C (recv i))) 1 (law A B)) ∧ (3≤cost → i∈H) ∧
        ∀ j,Site t (S z) Q (law A B) (nodeL i) (if i∈H then r.hit+r.extra else r.hit) cost j) ∧
      (∀ i∉C,i∉H → Site t (S z) Q (law A B) (nodeL i) 1 0 0) ∧
      (∃ fail : Finset H,fail.card≤20 ∧ ∀ i∉fail,(S z).eval (nodeL i)≠recv i → ∀ j,
        Site t (S z) Q (law A B) (nodeL i) r.alternate 2 j) ∧
      ∀ i (x:Points D i),let k := (D.block i).rootMultiplicity (x:L)
        ∃ cost≤3*k+1,(∃ b : (MixedCubicPole.Local t)[X],Polynomial.X^cost ∣
          MixedCubicChart.chart (MixedCubicPole.base t) (MixedCubicPole.parameter t) x b k (law A B)) ∧
          ∀ j,Site t (S z) Q (law A B) x (k*r.pole) cost j) :
    ∃ V⊆T, T.card≤V.card+1 ∧ ∀ z∈V,MixedCubicLedger.Certified d r.l Q (law A B) (tag z) (S z) := by
  obtain ⟨exc,subExc,one,credit⟩ := MixedCubicPoleCredit.word_credit T S inj A B an ir ay by' d dp size
  let E := (univ\C).map code
  let deep := H.map code
  let poles := Points D 0∪Points D 1
  let values := Function.extend nodeL recv (fun _=>0)
  have val (i : I) : values (nodeL i)=recv i := code.injective.extend_apply recv _ i
  have memDeep (i : I) : nodeL i∈deep ↔ i∈H := by
    change code i∈H.map code ↔ _
    exact mem_map' code
  have deepSub : deep⊆E := map_subset_map.mpr subH
  have poleSep : Disjoint poles E := by
    apply disjoint_left.mpr
    intro x pole atCode
    obtain ⟨i,_,rfl⟩ := mem_map.mp atCode
    rcases mem_union.mp pole with hx|hx
    · exact free 0 i (point_root D 0 hx)
    · exact free 1 i (point_root D 1 hx)
  let mult (x : L) := if x∈Points D 0 then (D.block 0).rootMultiplicity x else (D.block 1).rootMultiplicity x
  have multAt (i : Fin 2) {x : L} (hx : x∈Points D i) :
      mult x=(D.block i).rootMultiplicity x := by
    fin_cases i
    · exact ite_eq_left hx
    · exact ite_eq_right (fun hm=>disjoint_left.mp (MixedCubicMarkedPoles.apart D) hm hx)
  have multSum : (∑ x∈poles,mult x)=2*h := by
    rw [sum_union (MixedCubicMarkedPoles.apart D)]
    rw [sum_congr rfl (fun _ hx=>multAt 0 hx),sum_congr rfl (fun _ hx=>multAt 1 hx),
      MixedCubicMarkedPoles.multiplicities,MixedCubicMarkedPoles.multiplicities]
    omega
  refine ⟨T\exc,sdiff_subset,?_,?_⟩
  · have eq := card_sdiff_add_card_eq_card subExc
    omega
  intro z hz
  obtain ⟨member,regular⟩ := mem_sdiff.mp hz
  let t := tag z
  obtain ⟨idx,idxSub,idxCount,hitIdx,codeRows,ordinaryRows,⟨fail,failCount,alternateRows⟩,poleRow⟩ := sites z member
  let hits := idx.map code
  let failed := fail.map (⟨fun i : H=>nodeL i,code.injective.comp Subtype.val_injective⟩ : H ↪ L)
  have onHits : ∀ x∈hits,(S z).eval x=values x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    simpa only [show code i=nodeL i from rfl,val] using hitIdx i hi
  have codeReceipt (x : L) : ∃ cost, x∈E → (S z).eval x=values x →
      cost≤3 ∧ (3≤cost → x∈deep) ∧
      (Polynomial.X^cost∣MixedCubicChart.chart Polynomial.C (Polynomial.X : L[X]) x
        (Polynomial.C (Polynomial.C ((S z).eval x))) 1 (law A B)) ∧
      ∀ j, Site t (S z) Q (law A B) x (if x∈deep then r.hit+r.extra else r.hit) cost j := by
    by_cases hx : x∈E ∧ (S z).eval x=values x
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hx.1
      have agrees : (S z).eval (nodeL i)=recv i := by
        simpa only [show code i=nodeL i from rfl,val] using hx.2
      obtain ⟨cost,cap,cut,deepIf,rows⟩ := codeRows i (mem_sdiff.mp hi).2 agrees
      refine ⟨cost,fun _ _=>⟨cap,?_,?_,?_⟩⟩
      · exact fun hc=>(memDeep i).mpr (deepIf hc)
      · exact agrees.symm ▸ cut
      · simpa only [show code i=nodeL i from rfl,memDeep i] using rows
    · exact ⟨0,fun h₁ h₂=>(hx ⟨h₁,h₂⟩).elim⟩
  choose codeCost codePaid using codeReceipt
  have poleReceipt (x : L) : ∃ cost, x∈poles →
      (0<mult x ∧ ∃ (s : L) (b : (MixedCubicPole.Local s)[X]),Polynomial.X^cost ∣
        MixedCubicChart.chart (MixedCubicPole.base s) (MixedCubicPole.parameter s) x b (mult x) (law A B)) ∧
      ∀ j, Site t (S z) Q (law A B) x (mult x*r.pole) cost j := by
    by_cases hx : x∈poles
    · have applyBlock (i : Fin 2) (hi : x∈Points D i) : ∃ cost,
          (0<mult x ∧ ∃ (s : L) (b : (MixedCubicPole.Local s)[X]),Polynomial.X^cost ∣
            MixedCubicChart.chart (MixedCubicPole.base s) (MixedCubicPole.parameter s) x b (mult x) (law A B)) ∧
          ∀ j, Site t (S z) Q (law A B) x (mult x*r.pole) cost j := by
        rw [multAt i hi]
        obtain ⟨cost,_,⟨b,cut⟩,localRows⟩ := poleRow i ⟨x,hi⟩
        exact ⟨cost,⟨(rootMultiplicity_pos (D.monic i).ne_zero).mpr (point_root D i hi),t,b,cut⟩,localRows⟩
      obtain ⟨cost,good⟩ := (mem_union.mp hx).elim (applyBlock 0) (applyBlock 1)
      exact ⟨cost,fun _=>good⟩
    · exact ⟨0,fun hh=>(hx hh).elim⟩
  choose poleCost polePaid using poleReceipt
  have hitSub : hits⊆E := map_subset_map.mpr idxSub
  have costs := credit z member regular hits poles deep codeCost poleCost mult (poleSep.mono_right deepSub)
    (fun x hx=>by
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact ⟨recv i,deepOrders i hi⟩)
    (fun x hx=>by
      obtain ⟨cap,places,div,_⟩ := codePaid x (hitSub hx) (onHits x hx)
      exact ⟨cap,places,fun two=>(pow_dvd_pow _ two).trans div⟩)
    (fun x hx=>(polePaid x hx).1)
  refine MixedCubicStripSum.certified r Q (law A B) t (S z) d W height E hits deep poles failed
    hitSub deepSub poleSep (by simpa only [failed,card_map] using failCount) mult codeCost poleCost values
    (fun x hx agree=>⟨(codePaid x hx agree).1,(codePaid x hx agree).2.2.2⟩) onHits
    ?_ ?_ (fun x hx=>(polePaid x hx).2) (by simpa only [Nat.add_assoc] using costs.1)
    (by simpa only [Nat.add_assoc] using costs.2) ?_
  · intro x hx ordinary
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact ordinaryRows i (mem_sdiff.mp hi).2 (fun hm=>ordinary ((memDeep i).mpr hm))
  · intro x hx clean miss j
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have notFail : (⟨i,hi⟩ : H)∉fail := fun hf=>clean (mem_map.mpr ⟨⟨i,hi⟩,hf,rfl⟩)
    have misses : (S z).eval (nodeL i)≠recv i := fun hit=>miss (hit.trans (val i).symm)
    exact alternateRows ⟨i,hi⟩ notFail misses j
  · simpa only [E,hits,deep,card_map,idxCount,multSum] using fits

/-- The selected cubic has the stated word price as soon as the arithmetic
schedule supplies a common row for each possible family size. -/
theorem count {top u del Γ} (M : P1.ModelAt top u del) (F : P1.FamilyAt 179720 M Γ)
    (lo : 2329≤M.overhead) (hi : M.overhead≤2333) (G : Jet) (gi : Irreducible G) (gs : G.natDegree=1)
    (src : MixedCubicNative.NativeLaw G) (two : src.A.natDegree=2)
    (D : PoleData M.overhead.toNat) (free : ∀ i j,(D.block i).eval (nodeL j)≠0)
    (res : ∀ z∈Γ, MarkResidues D (M.label z) (F.scalar z))
    (budget : ℕ) (coversCompulsory : 17397674102538474+54001*(MixedCubicNative.tagWidth G)≤budget)
    (windows : Windows M.overhead.toNat (MixedCubicNative.tagWidth G) budget) :
    (MixedCubicNative.OnCubic M F G).card ≤ budget := by
  let h := M.overhead.toNat
  let v := MixedCubicNative.tagWidth G
  rcases NeckCubicRow.selected_row M F lo hi G gi gs src two D free res with paid|witnesses
  · exact paid.trans coversCompulsory
  obtain ⟨C,H,T,S,loc,off,recv,A,B,D,small,subH,subT,fees,_,inj,word,an,ay,by',az,bz,ir,on,free,deep,row⟩ := witnesses
  have codeCount : (univ\C).card=262144-C.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    rfl
  have deepCap : H.card≤262144-C.card := by rw [←codeCount]; exact card_le_card subH
  obtain ⟨r,W,width,wp,degreeLo,degreeHi,room,fits,price⟩ := windows C.card small H.card deepCap
  rw [←codeCount] at room fits
  obtain ⟨Q,live,slope,jointCap,tagCap,height,sites⟩ := row r W width wp room
  let d := 131071+h-C.card
  let tag (z : K) := φ (M.label z)
  obtain ⟨V,subV,one,cert⟩ := word_certificate D C H subH free recv A B an ir ay by' deep T S tag inj d (by dsimp [d]; omega)
    (fun z hz=>(word z hz).2) r Q W height fits sites
  have sub : V⊆Γ := subV.trans subT
  have words : RetainedShortening.Word 179720 133503 M.word F.scalar V :=
    ⟨F.distinct.mono sub,fun z hz=>Research6975.PoleHeight.scalar_degree_at M F 2432 (by omega) (sub hz),
      fun z hz=>let m:=F.mark z (sub hz);⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩⟩
  have label : Function.Injective tag := φ.injective.comp (fun _ _ eq=>sub_left_inj.mp eq)
  have bill : V.card≤tariff r v := NeckCubicLedger.count words tag label A B an ir Q live d r.J r.l r.U v
    jointCap slope tagCap ay.le by' az bz degreeLo degreeHi loc off S (fun z hz=>(word z (subV hz)).1)
    (fun z hz=>(word z (subV hz)).2) (fun z hz=>on z (subV hz)) cert
  change (MixedCubicNative.OnCubic M F G).card≤T.card+(C.card+2)*v+H.card*v/21 at fees
  change tariff r v + 1 + (C.card+2)*v + H.card*v/21 ≤ budget at price
  omega

#print axioms count
end
end Research6977.NeckCubicWordCount


namespace Checkpoint.NeckCubicContact
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset K1 K1_14 K1_14_1
open Research6966 PadeNativeQuotient
open Research6977 MixedCubicNative MixedCubicWordCount
open K1_14_2_2_2_1 (seedDegree)
open scoped Classical

/-- Price the actual population of any native primitive cubic satisfying the
two measured seed caps, using the supplied arithmetic interpolation rows. -/
theorem count {top u del Γ} {M : P1.ModelAt top u del}
    (F : P1.FamilyAt 179720 M Γ) (lo : 2329 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2333)
    {G : Pade.Row K1_14_3.SeedField} (N : Native G) (gp : G.primitive)
    (cubic : G.graphDegree = 3) (seed : seedDegree N.poly ≤ 226) (axisCap : axis N.poly 1 ≤ 20)
    (D : PoleData M.overhead.toNat) (free : ∀ i j, (D.block i).eval (nodeL j) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    (budget : ℕ) (coversLinear : NeckCubicLinear.price ≤ budget)
    (windows : Windows M.overhead.toNat (tagWidth N.poly) budget) :
    (OnCubic M F N.poly).card ≤ budget := by
  obtain ⟨src⟩ := integral_native N gp cubic seed
  by_cases low : src.A.natDegree ≤ 1
  · let T := OnCubic M F N.poly
    have subset : T ⊆ Γ := filter_subset ..
    have law (z : K) (hz : z ∈ T) :
        jetAt (Research6975.HighCommonFactor.native src.A src.B) (M.label z) (F.scalar z) = 0 := by
      unfold T OnCubic at hz
      exact MixedCubicNative.mark src (M.label z) (F.scalar z) (mem_filter.mp hz).2
    exact (NeckCubicLinear.linear M F T subset (by omega) (by omega)
      src.A src.B src.A_seed src.B_seed low src.B_degree src.noVertical law).trans coversLinear
  have two : src.A.natDegree = 2 := by have := src.A_degree; omega
  have coversCompulsory : 17397674102538474+54001*(tagWidth N.poly) ≤ budget := by
    apply le_trans _ coversLinear
    change 17397674102538474+54001*(226+2130706433*axis N.poly 1)≤30648000000000552
    omega
  exact NeckCubicWordCount.count M F (by omega) (by omega) N.poly (NativeWitnessBank.irreducible N gp)
    (NativeGraphMarks.slope_degree N gp) src two D free res budget coversCompulsory windows

#print axioms count
end Checkpoint.NeckCubicContact

end Merged_CP_NeckCubicContact

-- merge9 module CP_NeckCubicAffine
section Merged_CP_NeckCubicAffine

set_option Elab.async false
set_option autoImplicit false

namespace Research6977.NeckCubicAffine
open MixedCubicAffineCheck (Affine Box Side)

private structure Span where
  lo : ℤ
  hi : ℤ

private def Span.Has (I : Span) (x : ℤ) : Prop := I.lo≤x ∧ x≤I.hi
private def Span.clipLo (I : Span) (a : ℤ) : Span := ⟨max I.lo a,I.hi⟩
private def Span.clipHi (I : Span) (b : ℤ) : Span := ⟨I.lo,min I.hi b⟩
private def Span.inter (I J : Span) : Span := ⟨max I.lo J.lo,min I.hi J.hi⟩

private theorem Span.memClipLo {I : Span} {x a : ℤ} (p : I.Has x) (q : a≤x) : (I.clipLo a).Has x :=
  ⟨max_le p.1 q,p.2⟩
private theorem Span.memClipHi {I : Span} {x a : ℤ} (p : I.Has x) (q : x≤a) : (I.clipHi a).Has x :=
  ⟨p.1,le_min p.2 q⟩
private theorem Span.memInter {I J : Span} {x : ℤ} (p : I.Has x) (q : J.Has x) : (I.inter J).Has x :=
  ⟨max_le p.1 q.1,le_min p.2 q.2⟩

private structure Piece where
  span : Span
  intercept : ℤ
  slope : ℤ

private def Piece.eval (l : Piece) (x : ℤ) : ℤ := l.intercept+l.slope*x
private def constant (I : Span) (v : ℤ) : List Piece := [⟨I,v,0⟩]
private def lower (I : Span) (a b : ℤ) : List Piece :=
  [⟨I.clipLo (b-a),a,0⟩,⟨I.clipHi (b-a),b,-1⟩]
private def upper (I : Span) (a b : ℤ) : List Piece :=
  [⟨I.clipHi (b-a),a,0⟩,⟨I.clipLo (b-a),b,-1⟩]

private theorem constant_correct {I : Span} {x : ℤ} (hx : I.Has x) (a : ℤ) :
    ∃ l∈constant I a,l.span.Has x ∧ l.eval x=a :=
  ⟨⟨I,a,0⟩,by simp [constant],hx,by simp [Piece.eval]⟩

private theorem lower_correct {I : Span} {x : ℤ} (hx : I.Has x) (a b : ℤ) :
    ∃ l∈lower I a b,l.span.Has x ∧ l.eval x=max a (b-x) := by
  by_cases h : b-a≤x
  · exact ⟨⟨I.clipLo (b-a),a,0⟩,by simp [lower],Span.memClipLo hx h,by simp [Piece.eval,max_eq_left (show b-x≤a by omega)]⟩
  · exact ⟨⟨I.clipHi (b-a),b,-1⟩,by simp [lower],Span.memClipHi hx (by omega),by
      rw [max_eq_right (show a≤b-x by omega)]
      simp [Piece.eval,sub_eq_add_neg]⟩

private theorem upper_correct {I : Span} {x : ℤ} (hx : I.Has x) (a b : ℤ) :
    ∃ l∈upper I a b,l.span.Has x ∧ l.eval x=min a (b-x) := by
  by_cases h : x≤b-a
  · exact ⟨⟨I.clipHi (b-a),a,0⟩,by simp [upper],Span.memClipHi hx h,by simp [Piece.eval,min_eq_left (show a≤b-x by omega)]⟩
  · exact ⟨⟨I.clipLo (b-a),b,-1⟩,by simp [upper],Span.memClipLo hx (by omega),by
      rw [min_eq_right (show b-x≤a by omega)]
      simp [Piece.eval,sub_eq_add_neg]⟩

private def xSpan (b : Box) (s : Option Bool) : Span :=
  let I : Span := ⟨max 0 ((b.dLo:ℤ)-82424),min b.dHi (179720-(b.cLo:ℤ))⟩
  match s with
  | none => I
  | some true => I.clipLo 41650
  | some false => I.clipHi 41662
private def heightPieces (I : Span) (s : Option Bool) (k : ℤ) : List Piece :=
  if 0≤k then
    if s=some true then lower I 6987 48649 else constant I 6987
  else
    if s=some false then upper I 6999 48649 else constant I 6999

private def shortenedPieces (b : Box) (I : Span) (k : ℤ) : List Piece :=
  if 0≤k then constant I b.cLo else upper I b.cHi 179720

private def missPieces (b : Box) (I : Span) (k : ℤ) : List Piece :=
  if 0≤k then lower I 0 b.dLo else upper I 82424 b.dHi

private def Piece.combine (F : Affine) (h c y : Piece) : Piece :=
  ⟨(h.span.inter c.span).inter y.span,
    F.constant+F.height*h.intercept+F.shortened*c.intercept+F.misses*y.intercept,
    F.hits+F.height*h.slope+F.shortened*c.slope+F.misses*y.slope⟩

private theorem Piece.combine_eval (F : Affine) (h c y : Piece) (x : ℤ) :
    (Piece.combine F h c y).eval x=F.eval (h.eval x) (c.eval x) x (y.eval x) := by
  simp only [Piece.combine,Piece.eval,Affine.eval]
  ring

private def Piece.check (l : Piece) : Bool :=
  if l.span.lo≤l.span.hi then decide (0<l.eval l.span.lo) && decide (0<l.eval l.span.hi) else true

private theorem Piece.positive {l : Piece} {x : ℤ} (checked : l.check=true) (hx : l.span.Has x) :
    0<l.eval x := by
  simp only [Piece.check,ite_eq_left (hx.1.trans hx.2),Bool.and_eq_true,decide_eq_true_eq] at checked
  by_cases hs : 0≤l.slope
  · exact checked.1.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 hs) _)
  · exact checked.2.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hs)) _)

def check (b : Box) (s : Option Bool) (F : Affine) : Bool :=
  let I := xSpan b s
  (heightPieces I s F.height).all fun h =>
    (shortenedPieces b I F.shortened).all fun c =>
      (missPieces b I F.misses).all fun y => (Piece.combine F h c y).check

private theorem height_min {I : Span} {h x k : ℤ} (hx : I.Has x) (s : Option Bool)
    (lo : 6987≤h) (hi : h≤6999) (side : Side s h x) :
    ∃ l∈heightPieces I s k,l.span.Has x ∧ k*l.eval x≤k*h := by
  by_cases hk : 0≤k
  · by_cases positive : s=some true
    · subst s
      obtain ⟨l,mem,live,eq⟩ := lower_correct hx 6987 48649
      simp only [heightPieces,ite_eq_left hk]
      exact ⟨l,mem,live,mul_le_mul_of_nonneg_left (eq.symm ▸ max_le lo (show 48649-x≤h by
        have : 48649≤h+x:=side; omega)) hk⟩
    · obtain ⟨l,mem,live,eq⟩ := constant_correct hx 6987
      simp only [heightPieces,ite_eq_left hk,ite_eq_right positive]
      exact ⟨l,mem,live,mul_le_mul_of_nonneg_left (eq.symm ▸ lo) hk⟩
  · have neg := le_of_not_ge hk
    by_cases negative : s=some false
    · subst s
      obtain ⟨l,mem,live,eq⟩ := upper_correct hx 6999 48649
      simp only [heightPieces,ite_eq_right hk]
      exact ⟨l,mem,live,mul_le_mul_of_nonpos_left (eq.symm ▸ le_min hi (show h≤48649-x by
        have : h+x≤48649:=side; omega)) neg⟩
    · obtain ⟨l,mem,live,eq⟩ := constant_correct hx 6999
      simp only [heightPieces,ite_eq_right hk,ite_eq_right negative]
      exact ⟨l,mem,live,mul_le_mul_of_nonpos_left (eq.symm ▸ hi) neg⟩

private theorem shortened_min (b : Box) {I : Span} {c x k : ℤ} (hx : I.Has x)
    (cl : (b.cLo:ℤ)≤c) (ch : c≤b.cHi) (xh : x+c≤179720) :
    ∃ l∈shortenedPieces b I k,l.span.Has x ∧ k*l.eval x≤k*c := by
  by_cases hk : 0≤k
  · obtain ⟨l,mem,live,eq⟩ := constant_correct hx b.cLo
    simp only [shortenedPieces,ite_eq_left hk]
    exact ⟨l,mem,live,mul_le_mul_of_nonneg_left (eq.symm ▸ cl) hk⟩
  · obtain ⟨l,mem,live,eq⟩ := upper_correct hx b.cHi 179720
    simp only [shortenedPieces,ite_eq_right hk]
    exact ⟨l,mem,live,mul_le_mul_of_nonpos_left (eq.symm ▸ le_min ch (by omega)) (le_of_not_ge hk)⟩

private theorem miss_min (b : Box) {I : Span} {y x k : ℤ} (hx : I.Has x)
    (yl : 0≤y) (yh : y≤82424) (dl : (b.dLo:ℤ)≤x+y) (dh : x+y≤b.dHi) :
    ∃ l∈missPieces b I k,l.span.Has x ∧ k*l.eval x≤k*y := by
  by_cases hk : 0≤k
  · obtain ⟨l,mem,live,eq⟩ := lower_correct hx 0 b.dLo
    simp only [missPieces,ite_eq_left hk]
    exact ⟨l,mem,live,mul_le_mul_of_nonneg_left (eq.symm ▸ max_le yl (by omega)) hk⟩
  · obtain ⟨l,mem,live,eq⟩ := upper_correct hx 82424 b.dHi
    simp only [missPieces,ite_eq_right hk]
    exact ⟨l,mem,live,mul_le_mul_of_nonpos_left (eq.symm ▸ le_min yh (by omega)) (le_of_not_ge hk)⟩

/-- On each clipped interval the lower envelope is linear, so its two
endpoint values certify the entire interval. -/
theorem positive (b : Box) (s : Option Bool) (F : Affine) (checked : check b s F=true)
    {h c x y : ℤ} (hl : 6987≤h) (hh : h≤6999) (cl : (b.cLo:ℤ)≤c) (ch : c≤b.cHi)
    (xl : 0≤x) (xh : x+c≤179720) (yl : 0≤y) (yh : y≤82424) (dl : (b.dLo:ℤ)≤x+y)
    (dh : x+y≤b.dHi) (side : Side s h x) : 0<F.eval h c x y := by
  have base : (⟨max 0 ((b.dLo:ℤ)-82424),min b.dHi (179720-(b.cLo:ℤ))⟩ : Span).Has x :=
    ⟨max_le xl (by omega),le_min (by omega) (by omega)⟩
  have hx : (xSpan b s).Has x := by
    rcases s with _|s
    · exact base
    cases s
    · exact Span.memClipHi base (by have : h+x≤48649:=side; omega)
    · exact Span.memClipLo base (by have : 48649≤h+x:=side; omega)
  obtain ⟨a,ha,ai,al⟩ := height_min hx s hl hh side (k:=F.height)
  obtain ⟨p,hp,pi,pl⟩ := shortened_min b hx cl ch xh (k:=F.shortened)
  obtain ⟨q,hq,qi,ql⟩ := miss_min b hx yl yh dl dh (k:=F.misses)
  simp only [check,List.all_eq_true] at checked
  have answer := Piece.positive (checked a ha p hp q hq) (Span.memInter (Span.memInter ai pi) qi)
  rw [Piece.combine_eval] at answer
  unfold Affine.eval at answer ⊢
  omega

#print axioms positive
end Research6977.NeckCubicAffine

end Merged_CP_NeckCubicAffine

-- merge9 module CP_NeckCubicArithmetic
section Merged_CP_NeckCubicArithmetic

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Research6977.NeckCubicArithmetic
open Finset K1
open MixedCubicMarkedRow (Schedule poleRate)
open MixedCubicRationalSite (invoice)
open MixedCubicWordCount (tariff)
open MixedCubicAffineCheck (Affine Box Side)
open scoped BigOperators

structure Shape where
  J : ℕ
  l : ℕ
  m : ℕ
  r : ℕ
  s : ℕ
  g : ℕ

def Shape.drop (s : Shape) : ℕ := s.m+s.s-s.l-s.g+1
def Shape.e (s : Shape) : ℕ := s.J+2*s.l

def shape (i : Fin 18) : Shape :=
  match i.val with
  | 0 => ⟨45,9,32,47,5,5⟩
  | 1 => ⟨44,9,31,47,5,5⟩
  | 2 => ⟨38,7,26,41,4,5⟩
  | 3 => ⟨46,6,30,45,3,1⟩
  | 4 => ⟨38,5,24,39,4,4⟩
  | 5 => ⟨35,5,22,36,3,3⟩
  | 6 => ⟨57,3,35,55,3,1⟩
  | 7 => ⟨47,8,31,47,4,1⟩
  | 8 => ⟨48,5,30,48,5,4⟩
  | 9 => ⟨53,5,33,51,3,1⟩
  | 10 => ⟨53,5,33,52,4,1⟩
  | 11 => ⟨42,8,30,45,5,5⟩
  | 12 => ⟨56,3,33,53,10,10⟩
  | 13 => ⟨43,8,30,46,6,6⟩
  | 14 => ⟨40,8,29,44,4,4⟩
  | 15 => ⟨40,8,29,44,5,5⟩
  | 16 => ⟨41,8,29,44,6,6⟩
  | _ => ⟨42,8,30,45,6,6⟩

theorem legal (i : Fin 18) :
    let s := shape i
    0<s.l ∧ s.l≤s.J ∧ 3≤s.J-(s.m-s.l) ∧ 0<s.g ∧ s.drop≤s.J ∧ s.l≤s.J-s.drop ∧
      s.drop+s.g≤s.m+s.s-s.l+1 ∧ 0<s.r ∧ s.g+s.l≤s.m+s.s ∧ 3≤s.e ∧ s.e<64 := by
  fin_cases i <;> decide +kernel

def schedule (i : Fin 18) (U : ℕ) : Schedule :=
  let s := shape i
  have h := legal i
  ⟨s.J,s.l,U,s.m,s.s,s.g,s.r,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
    h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1⟩

structure LayerCount where
  terms : ℕ
  moment : ℕ
  deriving DecidableEq

def LayerCount.fee (l : LayerCount) (u U : ℕ) : ℕ := l.terms*(U+1)+u*l.moment

structure Metrics where
  slots : ℕ
  ordinate : ℕ
  slope : ℕ
  hit : ℕ
  deep : ℕ
  free : ℕ
  multiples : ℕ
  alternate : LayerCount
  simple : LayerCount
  repeated : LayerCount
  deriving DecidableEq

def slots (s : Shape) := ∑ q∈range (s.J+1), (min q s.l+1)
def ordinate (s : Shape) := ∑ q∈range (s.J+1), (min q s.l+1)*q
def slope (s : Shape) := ∑ q∈range (s.J+1),∑ j∈range (min q s.l+1), j
def layerCount (k r J l : ℕ) : LayerCount :=
  ⟨∑ q∈range (J+1),TraceLineArithmetic.layer l k r q,
    ∑ q∈range (J+1),TraceLineArithmetic.layer l k r q*(J+l-q)⟩
def fibreWidth (B l : ℕ) : ℕ := ∑ j∈range (l+1), (B+1-j)

def exactMetrics (s : Shape) : Metrics :=
  let F := s.J-(s.m-s.l)
  ⟨slots s,ordinate s,slope s,(layerCount 1 s.m s.J s.l).terms,
    (layerCount 1 (s.m+s.s) s.J s.l).terms,
    fibreWidth F s.l,fibreWidth (F-3) (s.l-1),
    layerCount 1 s.g (s.J-s.drop) s.l,layerCount 1 s.r s.J s.l,layerCount 2 s.r s.J s.l⟩

def metrics (i : Fin 18) : Metrics :=
  match i.val with
  | 0 => ⟨415,10230,1785,4125,5650,185,144,⟨98,2395⟩,⟨9325,333980⟩,⟨18564,667032⟩⟩
  | 1 => ⟨405,9780,1740,3850,5325,185,144,⟨98,2395⟩,⟨9289,324367⟩,⟨18515,648076⟩⟩
  | 2 => ⟨284,5872,952,2220,3020,132,98,⟨80,1714⟩,⟨5785,171046⟩,⟨11545,341895⟩⟩
  | 3 => ⟨308,7532,896,2716,3325,140,105,⟨7,154⟩,⟨6378,224968⟩,⟨12696,449446⟩⟩
  | 4 => ⟨219,4426,530,1495,2071,105,75,⟨41,807⟩,⟨4128,118471⟩,⟨8235,236816⟩⟩
  | 5 => ⟨201,3760,485,1243,1630,99,70,⟨26,493⟩,⟨3489,93166⟩,⟨6957,186206⟩⟩
  | 6 => ⟨226,6608,334,2324,2750,98,66,⟨4,94⟩,⟨5844,239424⟩,⟨11674,478778⟩⟩
  | 7 => ⟨396,10068,1524,3552,4614,189,148,⟨9,216⟩,⟨8614,318558⟩,⟨17128,636086⟩⟩
  | 8 => ⟨279,7036,680,2395,3310,129,95,⟨41,930⟩,⟨6378,227368⟩,⟨12726,454544⟩⟩
  | 9 => ⟨309,8566,755,2926,3511,141,105,⟨6,147⟩,⟨7243,286842⟩,⟨14441,573349⟩⟩
  | 10 => ⟨309,8566,755,2926,3718,141,105,⟨6,141⟩,⟨7536,296084⟩,⟨15034,591906⟩⟩
  | 11 => ⟨351,8043,1344,3309,4614,153,116,⟨89,1952⟩,⟨7774,255794⟩,⟨15506,511204⟩⟩
  | 12 => ⟨222,6380,328,2060,3540,102,69,⟨174,4146⟩,⟨5420,220240⟩,⟨10826,440396⟩⟩
  | 13 => ⟨360,8430,1380,3309,4902,162,124,⟨122,2764⟩,⟨8152,273620⟩,⟨16262,546856⟩⟩
  | 14 => ⟨333,7296,1272,3075,4065,144,108,⟨59,1251⟩,⟨7369,231103⟩,⟨14712,461976⟩⟩
  | 15 => ⟨333,7296,1272,3075,4334,144,108,⟨89,1863⟩,⟨7369,231103⟩,⟨14712,461976⟩⟩
  | 16 => ⟨342,7665,1308,3075,4613,153,116,⟨122,2642⟩,⟨7405,238760⟩,⟨14768,477136⟩⟩
  | _ => ⟨351,8043,1344,3309,4901,153,116,⟨122,2642⟩,⟨7774,255794⟩,⟨15506,511204⟩⟩

theorem metrics_eq (i : Fin 18) : metrics i=exactMetrics (shape i) := by
  fin_cases i <;> decide +kernel

private theorem invoice_eq (u k r J l U : ℕ) :
    invoice u k r J l U=(layerCount k r J l).fee u U := by
  let A (q : ℕ) := TraceLineArithmetic.layer l k r q
  let I := range (J+1)
  change (∑ q∈I,(U+u*(J+l-q)+1)*A q)=(∑ q∈I,A q)*(U+1)+u*(∑ q∈I,A q*(J+l-q))
  calc
    _ = ∑ q∈I,(A q*(U+1)+u*(A q*(J+l-q))) := by
      apply sum_congr rfl
      intro q _
      ring
    _ = _ := by rw [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]

def Metrics.ordinary (M : Metrics) (U v : ℕ) :=
  M.hit*(U+1)+(M.free*(U+1)-M.multiples*(U-v+1))
def Metrics.deepFee (M : Metrics) (U v : ℕ) := M.deep*(U+1)+M.alternate.fee v U
def Metrics.poles (M : Metrics) (U : ℕ) :=
  max (2*M.simple.fee 1 U) (M.repeated.fee 1 U)+max (2*M.simple.fee p U) (M.repeated.fee p U)

theorem ordinary_eq (i : Fin 18) (U v : ℕ) :
    (schedule i U).ordinaryFee v=(metrics i).ordinary U v := by
  rw [metrics_eq]
  unfold Metrics.ordinary exactMetrics Schedule.ordinaryFee MixedCubicFibre.count fibreWidth
  rw [invoice_eq]
  simp [LayerCount.fee,schedule]

theorem deep_eq (i : Fin 18) (U v : ℕ) : (schedule i U).deepFee v=(metrics i).deepFee U v := by
  rw [metrics_eq]
  unfold Metrics.deepFee exactMetrics Schedule.deepFee
  rw [invoice_eq,invoice_eq]
  simp [LayerCount.fee,schedule,Schedule.drop,Shape.drop]

theorem poles_eq (i : Fin 18) (U : ℕ) :
    poleRate 1 (schedule i U).pole (schedule i U).J (schedule i U).l U+
      poleRate p (schedule i U).pole (schedule i U).J (schedule i U).l U=(metrics i).poles U := by
  rw [metrics_eq]
  simp only [poleRate,invoice_eq,Metrics.poles,exactMetrics,schedule]

theorem metrics_pos (i : Fin 18) : 0<(metrics i).slots ∧ (metrics i).slope≤(metrics i).ordinate := by
  fin_cases i <;> decide +kernel

private def hh : Affine := ⟨0,1,0,0,0⟩
private def cc : Affine := ⟨0,0,1,0,0⟩
private def xx : Affine := ⟨0,0,0,1,0⟩
private def yy : Affine := ⟨0,0,0,0,1⟩

private def heightBound (s : Shape) (j : ℕ) (first : Bool) : Affine :=
  let a := Affine.const 539160-(3:ℤ) • cc
  let d := Affine.const 393213+hh-(3:ℤ) • cc
  let P := (2:ℤ) • hh
  let base := (s.m:ℤ) • a+(s.r:ℤ) • P+(3*(s.s:ℤ)) • xx
  let y := (3:ℤ) • yy
  let bonus := if j=0 then Affine.const 247272+((s.g-1:ℕ):ℤ) • y
    else
      let credit := if first then (3:ℤ) • d-Affine.const 3-(2:ℤ) • a-(3:ℤ) • P+y
        else (2:ℤ) • d-Affine.const 3-a-(4:ℤ) • P+y-(3:ℤ) • xx
      (j:ℤ) • credit+((s.g-2*j:ℕ):ℤ) • y
  base+bonus-Affine.const (60*(s.g:ℤ))

def surplus (i : Fin 18) (U v j : ℕ) (first : Bool) : Affine :=
  let M := metrics i
  let n := Affine.const 786432-(3:ℤ) • cc
  let d := Affine.const 393213+hh-(3:ℤ) • cc
  let D := (3:ℤ) • (xx+yy)
  (2:ℤ) • (((U:ℤ)+1) • ((M.slots:ℤ) • heightBound (shape i) j first-
      (M.ordinate:ℤ) • d+Affine.const (3*(M.slope:ℤ)))-
    (M.ordinary U v:ℤ) • (n-D)-(M.deepFee U v:ℤ) • D)-
    (M.poles U:ℤ) • hh

def check (b : Box) (i : Fin 18) (U v : ℕ) : Bool :=
  NeckCubicAffine.check b none (surplus i U v 0 true) &&
    (List.range (shape i).l).all (fun k=>
      NeckCubicAffine.check b (some true) (surplus i U v (k+1) true) &&
      NeckCubicAffine.check b (some false) (surplus i U v (k+1) false))

def allowance (s : Shape) (a d P x y : ℕ) (j : ℕ) (first : Bool) : ℤ :=
  let base := (s.m:ℤ)*a+s.r*P+s.s*x
  let bonus := if j=0 then 82424+((s.g-1:ℕ):ℤ)*y
    else
      let credit := if first then 3*(d:ℤ)-1-2*a-3*P+y else 2*(d:ℤ)-1-a-4*P+y-x
      j*credit+((s.g-2*j:ℕ):ℤ)*y
  base+bonus-20*s.g

private theorem eval_surplus (i : Fin 18) (U v j h c x y : ℕ) (first : Bool)
    (hc : c<54000) (hd : x+y≤262144-c) :
    let M := metrics i
    let a := 179720-c
    let d := 131071+h-c
    let W := allowance (shape i) a d (2*h) x y j first
    (surplus i U v j first).eval (3*(h:ℤ)) c x y =
      3*(2*(((U:ℤ)+1)*((M.slots:ℤ)*W-(M.ordinate:ℤ)*d+(M.slope:ℤ))-
        (262144-c-(x+y):ℕ)*(M.ordinary U v:ℤ)-(x+y:ℕ)*(M.deepFee U v:ℤ))-
        h*(M.poles U:ℤ)) := by
  have ca : (c:ℤ)≤179720 := by omega
  have cd : (c:ℤ)≤131071+h := by omega
  have cn : (c:ℤ)≤262144 := by omega
  have cD : (x:ℤ)+y≤262144-c := by omega
  by_cases zero : j=0
  · simp only [surplus,heightBound,allowance,ite_eq_left zero]
    simp only [Affine.eval_scale,Affine.eval_sub,Affine.eval_add,Affine.eval_const]
    simp only [hh,cc,xx,yy,Affine.eval,zero_mul,one_mul,zero_add,add_zero]
    push_cast [Nat.cast_sub (show c≤179720 by omega), Nat.cast_sub (show c≤131071+h by omega),
      Nat.cast_sub (show c≤262144 by omega), Nat.cast_sub hd]
    ring
  · cases first <;> simp only [surplus,heightBound,allowance,ite_eq_right zero,Bool.false_eq_true,ite_false,ite_true]
    all_goals
      simp only [Affine.eval_scale,Affine.eval_sub,Affine.eval_add,Affine.eval_const]
      simp only [hh,cc,xx,yy,Affine.eval,zero_mul,one_mul,zero_add,add_zero]
      push_cast [Nat.cast_sub (show c≤179720 by omega), Nat.cast_sub (show c≤131071+h by omega),
        Nat.cast_sub (show c≤262144 by omega), Nat.cast_sub hd]
      ring

theorem surplus_pos (b : Box) (i : Fin 18) (U v j h c x y : ℕ) (first : Bool)
    (checked : check b i U v=true) (part : b.Covers c (x+y)) (lo : 2329≤h) (hi : h≤2333)
    (hc : c<54000) (hd : x+y≤262144-c) (hit : x≤179720-c) (miss : y≤82424)
    (hj : j≤(shape i).l) (side : j=0 ∨ Side (some first) (3*(h:ℤ)) x) :
    let M := metrics i
    let a := 179720-c
    let d := 131071+h-c
    let W := allowance (shape i) a d (2*h) x y j first
    0<2*(((U:ℤ)+1)*((M.slots:ℤ)*W-(M.ordinate:ℤ)*d+(M.slope:ℤ))-
       (262144-c-(x+y):ℕ)*(M.ordinary U v:ℤ)-(x+y:ℕ)*(M.deepFee U v:ℤ))-h*(M.poles U:ℤ) := by
  simp only [Box.Covers] at part
  have region (s : Option Bool) (any : NeckCubicAffine.check b s (surplus i U v j first)=true)
      (p : Side s (3*(h:ℤ)) x) : 0<(surplus i U v j first).eval (3*(h:ℤ)) c x y :=
    NeckCubicAffine.positive b s _ any (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) p
  have positive : 0<(surplus i U v j first).eval (3*(h:ℤ)) c x y := by
    simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at checked
    by_cases zero : j=0
    · subst j
      cases first
      · exact region none (by simpa [surplus,heightBound] using checked.1) trivial
      · exact region none checked.1 trivial
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
      have verified := checked.2 k (by omega)
      cases first
      · exact region (some false) verified.2 (side.resolve_left (by omega))
      · exact region (some true) verified.1 (side.resolve_left (by omega))
  rw [eval_surplus i U v j h c x y first hc hd] at positive
  omega

#print axioms surplus_pos
end Research6977.NeckCubicArithmetic

end Merged_CP_NeckCubicArithmetic

-- merge9 module CP_NeckCubicScheduleCover
section Merged_CP_NeckCubicScheduleCover

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Research6977.NeckCubicScheduleCover
open Finset K1 NeckCubicArithmetic
open MixedCubicAffineCheck (Box Side)
open MixedCubicMarkedRow (Schedule poleRate)
open MixedCubicWordCount (Windows tariff)
open scoped BigOperators

def budget (k : ℕ) : ℕ := if k≤16 then 37000000000000000 else 45000000000000000
def width (k : ℕ) : ℕ := 226+p*k

private theorem signed_source_le (i : Fin 18) (U W d : ℕ) :
    ((U:ℤ)+1)*(((metrics i).slots:ℤ)*W-((metrics i).ordinate:ℤ)*d+((metrics i).slope:ℤ)) ≤
      ↑(∑ q∈range ((shape i).J+1),∑ j∈range (min q (shape i).l+1),(U+1)*(W+j-d*q)) := by
  rw [metrics_eq]
  let s := shape i
  let I := range (s.J+1)
  let J (q : ℕ) := range (min q s.l+1)
  have count (q : ℕ) : ((J q).card:ℤ)=((min q s.l:ℕ):ℤ)+1 := by simp [J]
  let A (q : ℕ) : ℤ := ((min q s.l:ℕ):ℤ)+1
  have exactCount :
      (∑ q∈I,∑ j∈J q,((U:ℤ)+1)*((W:ℤ)+j-d*q)) =
      ((U:ℤ)+1)*((∑ q∈I,A q)*W-(∑ q∈I,A q*q)*d+(∑ q∈I,∑ j∈J q,(j:ℤ))) := by
    have inner (q : ℕ) : (∑ j∈J q,((W:ℤ)+j-d*q)) = A q*W-(A q*q)*d+∑ j∈J q,(j:ℤ) := by
      rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,count]
      dsimp only [A]
      ring
    simp only [←mul_sum,inner,sum_add_distrib,sum_sub_distrib,←sum_mul]
  unfold exactMetrics slots ordinate NeckCubicArithmetic.slope
  change ((U:ℤ)+1)*((↑(∑ q∈I,(min q s.l+1)):ℤ)*W-
    (↑(∑ q∈I,(min q s.l+1)*q):ℤ)*d+↑(∑ q∈I,∑ j∈J q,j)) ≤ _
  push_cast
  simp only [A,Nat.cast_min] at exactCount
  rw [←exactCount]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq : ((d*q:ℕ):ℤ)=(d:ℤ)*q := Nat.cast_mul ..
  omega

private def invoice (M : Metrics) (U v h n deep : ℕ) : ℕ :=
  2*((n-deep)*M.ordinary U v+deep*M.deepFee U v)+h*M.poles U

private theorem height_exists (i : Fin 18) (U v h c D : ℕ)
    (cFit : c<54000)
    (positive : ∀ x≤min (179720-c) D,D-x≤82424 →
      ∀ j≤(shape i).l, ∀ first : Bool, (j=0 ∨ Side (some first) (3*(h:ℤ)) x) →
      let a := 179720-c
      let d := 131071+h-c
      let M := metrics i
      0<2*(((U:ℤ)+1)*((M.slots:ℤ)*allowance (shape i) a d (2*h) x (D-x) j first-M.ordinate*d+M.slope)-
          (262144-c-D:ℕ)*(M.ordinary U v:ℤ)-D*(M.deepFee U v:ℤ))-
          h*(M.poles U:ℤ)) :
    ∃ W, 0<W ∧ (schedule i U).Room h (262144-c) D v (131071+h-c) W ∧
      MixedCubicStripSum.Fits (schedule i U) (262144-c) (179720-c) D (131071+h-c) (2*h) W := by
  let M := metrics i
  let s := shape i
  let a := 179720-c
  let d := 131071+h-c
  let n := 262144-c
  let cash := invoice M U v h n D
  let step := 2*(U+1)*M.slots
  let due := cash+2*(U+1)*(M.ordinate*d-M.slope)
  let W := due/step+1
  have shift : M.slope≤M.ordinate*d := (metrics_pos i).2.trans (Nat.le_mul_of_pos_right _ (by dsimp [d];omega))
  have stepPos : 0<step := Nat.mul_pos (by positivity) (metrics_pos i).1
  have dueW : due<step*W := by
    rw [Nat.mul_comm step W,←Nat.div_lt_iff_lt_mul stepPos]
    exact Nat.lt_succ_self _
  have dueLower : due/step*step≤due := Nat.div_mul_le_self _ _
  have spend (V : ℤ) :
      2*(((U:ℤ)+1)*((M.slots:ℤ)*V-(M.ordinate:ℤ)*d+M.slope))-(cash:ℤ) =
        (step:ℤ)*V-(due:ℤ) := by
    dsimp only [step,due]
    push_cast [Nat.cast_sub shift]
    ring
  refine ⟨W,Nat.succ_pos _,?_,?_⟩
  · unfold Schedule.Room
    rw [ordinary_eq,deep_eq]
    change 2*((n-D)*M.ordinary U v+D*M.deepFee U v)+h*
      (poleRate 1 (schedule i U).pole (schedule i U).J (schedule i U).l U+
       poleRate p (schedule i U).pole (schedule i U).J (schedule i U).l U) < _
    rw [poles_eq]
    have bound := signed_source_le i U W d
    have nat : (due:ℤ)<(step:ℤ)*W := by exact_mod_cast dueW
    have excess : (cash:ℤ)<2*(((U:ℤ)+1)*((M.slots:ℤ)*W-M.ordinate*d+M.slope)) := by
      exact sub_pos.mp ((spend W).symm ▸ sub_pos.mpr nat)
    have twice := mul_le_mul_of_nonneg_left bound (by decide : (0:ℤ)≤2)
    change cash < _
    exact_mod_cast excess.trans_le twice
  · have bound (x : ℕ) (hx : x≤min a D) (hy : D-x≤82424)
        (j : ℕ) (hj : j≤s.l) (first : Bool) (side : j=0 ∨ Side (some first) (3*(h:ℤ)) x) :
        (W:ℤ)≤allowance s a d (2*h) x (D-x) j first := by
      let V := allowance s a d (2*h) x (D-x) j first
      have room := positive x hx hy j hj first side
      have eq := spend V
      have bill : (cash:ℤ)=2*((n-D:ℕ)*(M.ordinary U v:ℤ)+D*(M.deepFee U v:ℤ))+h*(M.poles U:ℤ) := by
        dsimp only [cash,invoice]
        push_cast
        rfl
      rw [bill] at eq
      have clear : (due:ℤ)<(step:ℤ)*V := by
        change 0<2*(((U:ℤ)+1)*((M.slots:ℤ)*V-M.ordinate*d+M.slope)-
          (n-D:ℕ)*(M.ordinary U v:ℤ)-D*(M.deepFee U v:ℤ))-h*(M.poles U:ℤ) at room
        omega
      let K := due/step
      have lo : (K:ℤ)*(step:ℤ)≤(due:ℤ) := by
        rw [←Nat.cast_mul]
        exact Int.ofNat_le.mpr dueLower
      by_contra! small
      have wVal : (W:ℤ)=(K:ℤ)+1 := by
        change ((K+1:ℕ):ℤ)=(K:ℤ)+1
        simp only [Nat.cast_add,Nat.cast_one]
      rw [wVal] at small
      have up : V≤(K:ℤ) := by omega
      have z := mul_le_mul_of_nonneg_left up (show 0≤(step:ℤ) by positivity)
      exact clear.not_ge (z.trans (by rw [mul_comm]; exact lo))
    have aFit : a≤n := by dsimp [a,n]; omega
    have margin : n-a=82424 := by dsimp [a,n]; omega
    have da : 1≤2*d := by dsimp [d];omega
    have da' : 1≤3*d := by dsimp [d];omega
    refine ⟨(legal i).2.2.2.2.2.2.2.2.1,?_⟩
    intro x hx hy
    change x≤min a D at hx
    change D-x≤n-a at hy
    rw [margin] at hy
    let y := D-x
    have zero := bound x hx hy 0 (Nat.zero_le _) true (Or.inl rfl)
    change (W:ℤ) ≤ _ at zero
    dsimp only [allowance] at zero
    simp only [ite_true] at zero
    have zeroTest : W+20*s.g≤s.m*a+s.r*(2*h)+s.s*x+82424+(s.g-1)*y := by
      change (W:ℤ) ≤ (s.m:ℤ)*a+s.r*(2*h:ℕ)+s.s*x+ (82424+((s.g-1:ℕ):ℤ)*y)-20*s.g at zero
      exact_mod_cast (show (W:ℤ)+20*s.g≤(s.m:ℤ)*a+s.r*(2*h:ℕ)+s.s*x+82424+((s.g-1:ℕ):ℤ)*y by
        omega)
    refine ⟨?_,?_⟩
    · change W+20*s.g≤s.m*a+s.r*(2*h)+s.s*x+(n-a)+(s.g-1)*y
      rwa [margin]
    intro j hj jpos
    have hj' : j≤s.l := hj
    have nonzero : j≠0 := by omega
    by_cases first : 48649≤3*(h:ℤ)+x
    · left
      have pass := bound x hx hy j hj' true (Or.inr first)
      simp only [allowance,ite_eq_right nonzero,ite_true] at pass
      change (W:ℤ) ≤ (s.m:ℤ)*a+s.r*(2*h:ℕ)+s.s*x+
        ((j:ℤ)*(3*(d:ℤ)-1-2*a-3*(2*h:ℕ)+y)+((s.g-2*j:ℕ):ℤ)*y)-20*s.g at pass
      change W+20*s.g+j*(2*a+3*(2*h)) ≤ s.m*a+s.r*(2*h)+s.s*x+j*(3*d-1+y)+(s.g-2*j)*y
      zify [da']
      push_cast at pass
      nlinarith only [pass]
    · right
      have pass := bound x hx hy j hj' false (Or.inr (show 3*(h:ℤ)+x≤48649 by omega))
      simp only [allowance,ite_eq_right nonzero,Bool.false_eq_true,ite_false] at pass
      change (W:ℤ) ≤ (s.m:ℤ)*a+s.r*(2*h:ℕ)+s.s*x+
        ((j:ℤ)*(2*(d:ℤ)-1-a-4*(2*h:ℕ)+y-x)+((s.g-2*j:ℕ):ℤ)*y)-20*s.g at pass
      change W+20*s.g+j*(a+4*(2*h)+x) ≤ s.m*a+s.r*(2*h)+s.s*x+j*(2*d-1+y)+(s.g-2*j)*y
      zify [da]
      push_cast at pass
      nlinarith only [pass]

private def guardCap (b : Box) : ℕ := b.cHi+ (min b.dHi (262144-b.cLo)+20)/21+3

def checkRow (b : Box) (k fee : ℕ) (i : Fin 18) (U : ℕ) : Bool :=
  decide (width k≤U ∧ tariff (schedule i U) (width k)+guardCap b*width k+1≤fee) &&
    NeckCubicArithmetic.check b i U (width k)

private theorem row_valid (h k fee c D : ℕ) (b : Box) (i : Fin 18) (U : ℕ)
    (lo : 2329≤h) (hi : h≤2333) (cFit : c<54000) (dFit : D≤262144-c) (box : b.Covers c D)
    (verified : checkRow b k fee i U=true) :
    ∃ (r : MixedCubicMarkedRow.Schedule) (W : ℕ), width k≤r.U ∧ 0<W ∧ 3≤r.J+2*r.l ∧ r.J+2*r.l<64 ∧
      r.Room h (262144-c) D (width k) (131071+h-c) W ∧
      MixedCubicStripSum.Fits r (262144-c) (179720-c) D (131071+h-c) (2*h) W ∧
      tariff r (width k)+1+(c+2)*width k+D*width k/21≤fee := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at verified
  let v := width k
  obtain ⟨W,pos,room,fits⟩ := height_exists i U v h c D cFit (by
    intro x hx hy j hj first side
    have xD := (le_min_iff.mp hx).2
    have total : x+(D-x)=D := Nat.add_sub_of_le xD
    have ok := surplus_pos b i U v j h c x (D-x) first verified.2 (total.symm ▸ box)
      lo hi cFit (total.symm ▸ dFit) (le_min_iff.mp hx).1 hy hj side
    simpa only [total] using ok)
  obtain ⟨fw,paid⟩ := verified.1
  change tariff (schedule i U) v+guardCap b*v+1≤fee at paid
  have shape := legal i
  refine ⟨schedule i U,W,fw,pos,shape.2.2.2.2.2.2.2.2.2.1,shape.2.2.2.2.2.2.2.2.2.2,room,fits,?_⟩
  let guards := (min b.dHi (262144-b.cLo)+20)/21
  have dh : D≤min b.dHi (262144-b.cLo) := le_min box.2.2.2 (dFit.trans (Nat.sub_le_sub_left box.1 _))
  have pay : D*v/21≤guards*v := by
    have cap : min b.dHi (262144-b.cLo)≤21*guards := by dsimp [guards];omega
    have spend := Nat.mul_le_mul_right v (dh.trans cap)
    have rewrite : 21*guards*v=(guards*v)*21 := by ac_rfl
    rw [rewrite] at spend
    exact (Nat.div_le_div_right spend).trans_eq (Nat.mul_div_cancel _ (by decide))
  have sh := Nat.mul_le_mul_right v (show c+2≤b.cHi+3 by have hh := box.2.1; omega)
  have expand : guardCap b*v=(b.cHi+3)*v+guards*v := by
    rw [←Nat.add_mul]
    congr 1
    dsimp [guardCap,guards]
    omega
  change tariff (schedule i U) v+1+(c+2)*v+D*v/21≤fee
  omega

inductive Plan where
  | row (i : Fin 18) (U : ℕ)
  | empty
  | splitShortened (mid : ℕ) (left right : Plan)
  | splitDeep (mid : ℕ) (left right : Plan)

def Plan.checkAt (k fee : ℕ) (b : Box) : Plan → Bool
  | .row i U => checkRow b k fee i U
  | .empty => decide (262144<b.cLo+b.dLo)
  | .splitShortened mid left right =>
    left.checkAt k fee {b with cHi:=min b.cHi mid} && right.checkAt k fee {b with cLo:=max b.cLo (mid+1)}
  | .splitDeep mid left right =>
    left.checkAt k fee {b with dHi:=min b.dHi mid} && right.checkAt k fee {b with dLo:=max b.dLo (mid+1)}

private theorem Plan.locate (plan : Plan) (k fee : ℕ) (b : Box) (h c D : ℕ)
    (lo : 2329≤h) (hi : h≤2333) (cFit : c<54000) (dFit : D≤262144-c)
    (inBox : b.Covers c D) (verified : plan.checkAt k fee b=true) :
    ∃ (r : MixedCubicMarkedRow.Schedule) (W : ℕ), width k≤r.U ∧ 0<W ∧ 3≤r.J+2*r.l ∧ r.J+2*r.l<64 ∧
      r.Room h (262144-c) D (width k) (131071+h-c) W ∧
      MixedCubicStripSum.Fits r (262144-c) (179720-c) D (131071+h-c) (2*h) W ∧
      tariff r (width k)+1+(c+2)*width k+D*width k/21≤fee := by
  induction plan generalizing b with
  | row i U => exact row_valid h k fee c D b i U lo hi cFit dFit inBox verified
  | empty =>
    simp only [Plan.checkAt,decide_eq_true_eq] at verified
    have ⟨a,_,d,_⟩ := inBox
    omega
  | splitShortened mid left right useLeft useRight =>
    obtain ⟨a,boundC,d,boundD⟩ := inBox
    simp only [Plan.checkAt,Bool.and_eq_true] at verified
    by_cases left : c≤mid
    · exact useLeft {b with cHi:=min b.cHi mid} ⟨a,le_min boundC left,d,boundD⟩ verified.1
    · exact useRight {b with cLo:=max b.cLo (mid+1)} ⟨max_le a (by omega),boundC,d,boundD⟩ verified.2
  | splitDeep mid left right useLeft useRight =>
    obtain ⟨a,boundC,d,boundD⟩ := inBox
    simp only [Plan.checkAt,Bool.and_eq_true] at verified
    by_cases left : D≤mid
    · exact useLeft {b with dHi:=min b.dHi mid} ⟨a,boundC,d,le_min boundD left⟩ verified.1
    · exact useRight {b with dLo:=max b.dLo (mid+1)} ⟨a,boundC,max_le d (by omega),boundD⟩ verified.2

def full : Box := ⟨0,53999,0,262144⟩

theorem windowsAt (k fee : ℕ) (plan : Plan) (valid : plan.checkAt k fee full=true) (h : ℕ)
    (lo : 2329≤h) (hi : h≤2333) : Windows h (width k) fee := by
  intro c hc D hd
  exact plan.locate k fee full h c D lo hi hc hd (by simp [full,Box.Covers];omega) valid

def Plan.check (k : ℕ) (b : Box) (plan : Plan) : Bool := plan.checkAt k (budget k) b

theorem windows (k : ℕ) (plan : Plan) (valid : plan.check k full=true) (h : ℕ)
    (lo : 2329≤h) (hi : h≤2333) : Windows h (width k) (budget k) :=
  windowsAt k (budget k) plan valid h lo hi

#print axioms windows
end Research6977.NeckCubicScheduleCover

end Merged_CP_NeckCubicScheduleCover

-- merge9 module CP_NeckCubicScheduleTable00
section Merged_CP_NeckCubicScheduleTable00

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Research6977.NeckCubicScheduleTable
open NeckCubicScheduleCover

private def plan0 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 1041432107659)
        (.splitDeep 32768
          (.row 3 1229317560855)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 1041432107621)
                (.splitDeep 40960
                  (.row 3 1229317560953)
                  (.splitShortened 37124
                    (.row 3 1229317560976)
                    (.row 8 1229317561176))))
              (.row 4 1797163394544))
            (.splitDeep 49152
              (.row 8 1229317561075)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1797163394511)
                    (.row 8 1229317561123))
                  (.row 4 1797163394470))
                (.row 8 1229317561069))))))
      (.splitShortened 26999
        (.row 2 1530443413064)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 1041432107563)
            (.row 4 1797163394378))
          (.row 5 2045781265395))))
    (.row 2 1530443412753)

theorem width0 : ∃ plan : Plan, plan.check 0 full = true :=
  ⟨plan0, by decide +kernel⟩

private def plan1 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 1020449195217)
        (.splitDeep 32768
          (.row 3 1212599890084)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 1020091158774)
                (.splitDeep 40960
                  (.row 3 1213527977143)
                  (.splitShortened 37124
                    (.row 3 1213739292160)
                    (.row 8 1215631074805))))
              (.row 4 1781995203027))
            (.splitDeep 49152
              (.row 8 1214675378749)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1781686277470)
                    (.row 8 1215125617780))
                  (.row 4 1781296627646))
                (.row 8 1214620160754))))))
      (.splitShortened 26999
        (.row 2 1512598570421)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 1019545947835)
            (.row 4 1780436500240))
          (.row 5 2028030405001))))
    (.row 2 1509668848765)

theorem width1 : ∃ plan : Plan, plan.check 1 full = true :=
  ⟨plan1, by decide +kernel⟩

private def plan2 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 999466282775)
        (.splitDeep 32768
          (.row 3 1195882219313)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 998750209926)
                (.splitDeep 40960
                  (.row 3 1197738393333)
                  (.splitShortened 37124
                    (.row 3 1198161023344)
                    (.row 8 1201944588433))))
              (.row 4 1766827011511))
            (.splitDeep 49152
              (.row 8 1200033196422)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1766209160429)
                    (.row 8 1200933674436))
                  (.row 4 1765429860823))
                (.row 8 1199922760440))))))
      (.splitShortened 26999
        (.row 2 1494753727778)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 997659788106)
            (.row 4 1763709606101))
          (.row 5 2010279544607))))
    (.row 2 1488894284777)

theorem width2 : ∃ plan : Plan, plan.check 2 full = true :=
  ⟨plan2, by decide +kernel⟩

private def plan3 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 978483370332)
        (.splitDeep 32768
          (.row 3 1179164548543)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 977409261079)
                (.splitDeep 40960
                  (.row 3 1181948809522)
                  (.splitShortened 37124
                    (.row 3 1182582754528)
                    (.row 8 1188258102062))))
              (.row 4 1751658819994))
            (.splitDeep 49152
              (.row 8 1185391014096)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1750732043388)
                    (.row 8 1186741731093))
                  (.row 4 1749563093999))
                (.splitDeep 57344
                  (.row 8 1185308187111)
                  (.row 9 999194067888)))))))
      (.splitShortened 26999
        (.row 2 1476908885136)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 975773628378)
            (.row 4 1746982711962))
          (.row 5 1992528684213))))
    (.row 2 1468119720789)

theorem width3 : ∃ plan : Plan, plan.check 3 full = true :=
  ⟨plan3, by decide +kernel⟩

private def plan4 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 957500457890)
        (.splitDeep 32768
          (.row 3 1162446877772)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 956068312231)
                (.splitDeep 40960
                  (.row 3 1166159225712)
                  (.splitShortened 37124
                    (.row 3 1167004485712)
                    (.row 8 1174571615690))))
              (.row 4 1736490628478))
            (.splitDeep 49152
              (.row 8 1170748831770)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1735254926346)
                    (.row 8 1172549787750))
                  (.row 4 1733696327175))
                (.splitDeep 57344
                  (.row 8 1170638395790)
                  (.row 9 985114721054)))))))
      (.splitShortened 26999
        (.row 2 1459064042493)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 0 953887468649)
            (.splitDeep 81920
              (.row 4 1730579128834)
              (.row 5 1975512956435)))
          (.row 5 1974777823819))))
    (.row 2 1447345156801)

theorem width4 : ∃ plan : Plan, plan.check 4 full = true :=
  ⟨plan4, by decide +kernel⟩

end Research6977.NeckCubicScheduleTable

end Merged_CP_NeckCubicScheduleTable00

-- merge9 module CP_NeckCubicScheduleTable05
section Merged_CP_NeckCubicScheduleTable05

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Research6977.NeckCubicScheduleTable
open NeckCubicScheduleCover

private def plan5 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 936517545448)
        (.splitDeep 32768
          (.row 3 1145729207001)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 934727363384)
                (.splitDeep 40960
                  (.row 3 1150369641902)
                  (.splitShortened 37124
                    (.row 3 1151426216896)
                    (.row 8 1160885129319))))
              (.row 4 1721322436962))
            (.splitDeep 49152
              (.row 8 1156106649444)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1719777809305)
                    (.row 8 1158357844407))
                  (.row 4 1717829560352))
                (.splitDeep 57344
                  (.row 8 1155968604469)
                  (.row 9 971035374219)))))))
      (.splitShortened 26999
        (.row 2 1441219199850)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 1 965521184486)
            (.splitDeep 81920
              (.row 4 1713933062445)
              (.row 5 1957945879190)))
          (.row 5 1957026963425))))
    (.row 2 1426570592813)

theorem width5 : ∃ plan : Plan, plan.check 5 full = true :=
  ⟨plan5, by decide +kernel⟩

private def plan6 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 915534633006)
        (.splitDeep 32768
          (.row 3 1129011536230)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 913386414536)
                (.splitDeep 40960
                  (.row 3 1134580058091)
                  (.splitShortened 37124
                    (.row 3 1135847948081)
                    (.row 8 1147198642947))))
              (.row 4 1706154245445))
            (.splitDeep 49152
              (.row 8 1141464467117)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1704300692264)
                    (.row 8 1144165901064))
                  (.row 4 1701962793528))
                (.splitDeep 57344
                  (.row 8 1141298813149)
                  (.row 9 956956027385)))))))
      (.splitShortened 26999
        (.row 2 1423374357208)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 1 943546656518)
            (.splitDeep 81920
              (.row 4 1697286996057)
              (.row 5 1940378801946)))
          (.row 5 1939276103031))))
    (.row 2 1405796028825)

theorem width6 : ∃ plan : Plan, plan.check 6 full = true :=
  ⟨plan6, by decide +kernel⟩

private def plan7 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 894551720564)
        (.splitDeep 32768
          (.row 3 1112293865459)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 892045465689)
                (.splitDeep 40960
                  (.row 3 1118790474281)
                  (.splitShortened 37124
                    (.row 3 1120269679265)
                    (.splitDeep 45056
                      (.row 7 904208568282)
                      (.row 3 1118597211319)))))
              (.row 4 1690986053929))
            (.splitDeep 49152
              (.row 8 1126822284791)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1688823575223)
                    (.row 8 1129973957721))
                  (.row 4 1686096026705))
                (.splitDeep 57344
                  (.row 8 1126629021828)
                  (.row 9 942876680551)))))))
      (.splitShortened 26999
        (.row 2 1405529514565)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1933944742558)
            (.splitDeep 81920
              (.row 4 1680640929669)
              (.row 5 1922811724701)))
          (.row 5 1921525242637))))
    (.row 2 1385021464837)

theorem width7 : ∃ plan : Plan, plan.check 7 full = true :=
  ⟨plan7, by decide +kernel⟩

private def plan8 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 873568808121)
        (.splitDeep 32768
          (.row 3 1095576194689)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 870704516842)
                (.splitDeep 40960
                  (.row 3 1103000890471)
                  (.splitShortened 37124
                    (.row 3 1104691410449)
                    (.splitDeep 45056
                      (.row 7 884605205493)
                      (.row 3 1102780018514)))))
              (.row 4 1675817862412))
            (.splitDeep 49152
              (.row 8 1112180102465)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.row 4 1673346458182)
                    (.row 8 1115782014377))
                  (.row 4 1670229259881))
                (.splitDeep 57344
                  (.row 8 1111959230508)
                  (.row 9 928797333716)))))))
      (.splitShortened 26999
        (.row 2 1387684671923)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1917968096412)
            (.splitDeep 81920
              (.row 4 1663994863280)
              (.splitShortened 47249
                (.row 5 1911606371934)
                (.row 4 1663348241269))))
          (.row 5 1903774382243))))
    (.row 2 1364246900849)

theorem width8 : ∃ plan : Plan, plan.check 8 full = true :=
  ⟨plan8, by decide +kernel⟩

private def plan9 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 852585895679)
        (.splitDeep 32768
          (.row 3 1078858523918)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 849363567994)
                (.splitDeep 40960
                  (.row 3 1087211306661)
                  (.splitShortened 37124
                    (.row 3 1089113141633)
                    (.splitDeep 45056
                      (.row 7 865001842704)
                      (.row 3 1086962825709)))))
              (.row 4 1660649670896))
            (.splitDeep 49152
              (.row 8 1097537920138)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 920498745593)
                      (.row 3 1084564028835))
                    (.row 8 1101590071034))
                  (.row 4 1654362493058))
                (.splitDeep 57344
                  (.row 8 1097289439187)
                  (.row 9 914717986882)))))))
      (.splitShortened 26999
        (.row 2 1369839829280)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1901991450265)
            (.splitDeep 81920
              (.row 4 1647348796892)
              (.splitShortened 47249
                (.row 5 1894834510238)
                (.row 4 1646621347130))))
          (.row 5 1886023521849))))
    (.row 2 1343472336861)

theorem width9 : ∃ plan : Plan, plan.check 9 full = true :=
  ⟨plan9, by decide +kernel⟩

end Research6977.NeckCubicScheduleTable

end Merged_CP_NeckCubicScheduleTable05

-- merge9 module CP_NeckCubicScheduleTable10
section Merged_CP_NeckCubicScheduleTable10

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

namespace Research6977.NeckCubicScheduleTable
open NeckCubicScheduleCover

private def plan10 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 831602983237)
        (.splitDeep 32768
          (.row 4 1633124458261)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 828022619147)
                (.splitDeep 40960
                  (.row 3 1071421722850)
                  (.splitShortened 37124
                    (.row 4 1649781598538)
                    (.splitDeep 45056
                      (.row 7 845398479915)
                      (.row 3 1071145632905)))))
              (.row 4 1645481479380))
            (.splitDeep 49152
              (.row 8 1082895737812)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 907061705275)
                      (.row 3 1068480303047))
                    (.row 8 1087398127691))
                  (.row 4 1638495726234))
                (.splitDeep 57344
                  (.row 8 1082619647867)
                  (.row 9 900638640048)))))))
      (.splitShortened 26999
        (.row 2 1351994986637)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1886014804119)
            (.splitDeep 81920
              (.row 4 1630702730504)
              (.splitShortened 47249
                (.row 5 1878062648542)
                (.row 4 1629894452991))))
          (.row 5 1868272661455))))
    (.row 2 1322697772873)

theorem width10 : ∃ plan : Plan, plan.check 10 full = true :=
  ⟨plan10, by decide +kernel⟩

private def plan11 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 810620070795)
        (.splitDeep 32768
          (.row 4 1616720564645)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 806681670299)
                (.splitDeep 40960
                  (.row 3 1055632139040)
                  (.splitShortened 37124
                    (.row 4 1635043418933)
                    (.splitDeep 45056
                      (.row 7 825795117126)
                      (.row 3 1055328440100)))))
              (.row 4 1630313287863))
            (.splitDeep 49152
              (.row 8 1068253555486)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 893624664957)
                      (.row 3 1052396577260))
                    (.row 9 891269541042))
                  (.row 4 1622628959411))
                (.splitDeep 57344
                  (.row 8 1067949856546)
                  (.row 9 886559293213)))))))
      (.splitShortened 26999
        (.row 2 1334150143995)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1870038157972)
            (.splitDeep 81920
              (.row 4 1614056664115)
              (.splitShortened 47249
                (.row 5 1861290786847)
                (.row 4 1613167558853))))
          (.row 5 1850521801061))))
    (.row 2 1301923208885)

theorem width11 : ∃ plan : Plan, plan.check 11 full = true :=
  ⟨plan11, by decide +kernel⟩

private def plan12 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 789637158353)
        (.splitDeep 32768
          (.row 4 1600316671030)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 785340721452)
                (.splitDeep 40960
                  (.row 3 1039842555230)
                  (.splitShortened 37124
                    (.row 4 1620305239328)
                    (.splitDeep 45056
                      (.row 8 1065245378685)
                      (.row 3 1039511247296)))))
              (.row 4 1615145096347))
            (.splitDeep 49152
              (.row 8 1053611373160)
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 880187624638)
                      (.row 3 1036312851472))
                    (.row 9 877618398552))
                  (.row 4 1606762192587))
                (.splitDeep 57344
                  (.row 8 1053280065226)
                  (.row 9 872479946379)))))))
      (.splitShortened 26999
        (.row 2 1316305301352)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1854061511826)
            (.splitDeep 81920
              (.row 4 1597410597727)
              (.splitShortened 47249
                (.row 5 1844518925151)
                (.row 4 1596440664714))))
          (.row 5 1832770940667))))
    (.row 2 1281148644897)

theorem width12 : ∃ plan : Plan, plan.check 12 full = true :=
  ⟨plan12, by decide +kernel⟩

private def plan13 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 768654245911)
        (.splitDeep 32768
          (.row 4 1583912777415)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 763999772605)
                (.splitDeep 40960
                  (.row 8 1051752155274)
                  (.splitShortened 37124
                    (.row 4 1605567059722)
                    (.splitDeep 45056
                      (.row 8 1051572696810)
                      (.row 3 1023694054491)))))
              (.row 4 1599976904830))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1045181214590)
                (.splitDeep 40960
                  (.row 8 1039328107761)
                  (.splitShortened 50624
                    (.row 8 1042075202712)
                    (.row 6 914407089395))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.row 9 866750584320)
                      (.row 3 1020229125685))
                    (.row 9 863967256061))
                  (.row 4 1590895425764))
                (.splitDeep 57344
                  (.row 8 1038610273905)
                  (.row 9 858400599545)))))))
      (.splitShortened 26999
        (.row 2 1298460458709)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1838084865679)
            (.splitDeep 81920
              (.row 4 1580764531339)
              (.splitShortened 47249
                (.row 5 1827747063455)
                (.row 4 1579713770575))))
          (.row 5 1815020080273))))
    (.row 2 1260374080909)

theorem width13 : ∃ plan : Plan, plan.check 13 full = true :=
  ⟨plan13, by decide +kernel⟩

private def plan14 : Plan :=
  .splitDeep 131072
    (.splitDeep 65536
      (.splitShortened 26999
        (.row 0 747671333468)
        (.splitDeep 32768
          (.row 4 1567508883800)
          (.splitShortened 40499
            (.splitDeep 49152
              (.splitShortened 33749
                (.row 0 742658823757)
                (.splitDeep 40960
                  (.row 8 1038093277897)
                  (.splitShortened 37124
                    (.row 4 1590828880117)
                    (.splitDeep 45056
                      (.row 8 1037900014936)
                      (.row 3 1007876861687)))))
              (.row 4 1584808713314))
            (.splitDeep 49152
              (.splitShortened 47249
                (.row 8 1031016880241)
                (.splitDeep 40960
                  (.row 8 1024713534429)
                  (.splitShortened 50624
                    (.row 8 1027671944374)
                    (.row 6 904635934053))))
              (.splitShortened 47249
                (.splitDeep 57344
                  (.splitShortened 43874
                    (.splitDeep 53248
                      (.splitShortened 42187
                        (.row 3 1006010635246)
                        (.row 8 1034168553147))
                      (.row 3 1004145399897))
                    (.row 9 850316113571))
                  (.row 4 1575028658940))
                (.splitDeep 57344
                  (.row 8 1023940482585)
                  (.row 9 844321252710)))))))
      (.splitShortened 26999
        (.row 2 1280615616067)
        (.splitDeep 98304
          (.splitShortened 40499
            (.row 5 1822108219533)
            (.splitDeep 81920
              (.row 4 1564118464950)
              (.splitShortened 47249
                (.row 5 1810975201760)
                (.row 4 1562986876437))))
          (.row 5 1797269219879))))
    (.row 2 1239599516921)

theorem width14 : ∃ plan : Plan, plan.check 14 full = true :=
  ⟨plan14, by decide +kernel⟩

end Research6977.NeckCubicScheduleTable

end Merged_CP_NeckCubicScheduleTable10
