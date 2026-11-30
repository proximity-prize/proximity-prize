import ProximityPrize.SubmissionBinaryLower.PrefixEraseOrigin6407
import ProximityPrize.SubmissionBinaryLower.PrefixGlobalSpending6407
set_option Elab.async false

-- merged module PrefixChartJoin6407
section Merged_PrefixChartJoin6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Prefix
open B6407HardScalarResidual (fits)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

variable {L Off : Type} [Field L] [CharP L 2] [Fintype Off]

theorem join_three_charts (ι : K→+*L) (u : I→K) (S : Finset (K[X])) (v : Counts)
    (pd : ∀ P∈S,P.natDegree≤1048575) (fitHi : ∀ P∈S,(fits u P).card≤1482749)
    (mass : v.n0+v.n1+v.n2+v.n3=2097152) (lo : 5242874≤v.W) (hi : v.W≤5872020)
    (x : I↪L) (xx : ∀ i,x i=ι (BinaryIRSProfile.domain i))
    (z : Off↪L) (apart : ∀ i j,x i≠z j)
    (origOrder : I→Fin 4)
    (origCost : I→ℕ) (offCost : Off→ℕ) (inftyCost : ℕ)
    (origValue : I→K[X] → ℕ) (offValue : Off→K[X] → ℕ) (inftyValue : K[X] → ℕ)
    (origFit : I→K[X] → ℕ)
    (O : ∀ i, CenterBlock S (fun P => taylor (x i) (P.map ι))
      (some (origOrder i)) (origCost i) (origValue i) (origFit i))
    (original : ∀ i,(O i).keys)
    (originalKey : ∀ i,(original i).val=[ι (u i)])
    (originalPos : ∀ i,0<(O i).center (original i))
    (E : ∀ j, CenterBlock S (fun P => taylor (z j) (P.map ι)) none (offCost j) (offValue j) (fun _ => 0))
    (U : CenterBlock S (fun P => reflect 1048575 (P.map ι)) none inftyCost inftyValue (fun _ => 0))
    (cost : (∑ i,origCost i)+(∑ j,offCost j)+inftyCost≤9*v.W-25*1048575+5)
    (earn : ∀ P∈S,(∑ i,origValue i P)+(∑ j,offValue j P)+inftyValue P=v.W-1048575+1)
    (fit : ∀ P∈S,(∑ i,origFit i P)=(fits u P).card)
    (levels : ∀ b,(∑ i,siteCenterBudget (origOrder i) b)=
      siteCenterBudget 0 b*v.n0+siteCenterBudget 1 b*v.n1+
        siteCenterBudget 2 b*v.n2+siteCenterBudget 3 b*v.n3) :
    Nonempty (CenterReceipt u S v) := by
  classical
  let J := I⊕(Off⊕Unit)
  let places : J→Option L := Sum.elim (fun i => some (x i))
    (Sum.elim (fun i => some (z i)) (fun _ => none))
  have inj : Function.Injective places := by
    intro a b e
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (x.injective (Option.some.inj e))
    · rcases b with b|b
      · exact False.elim (apart _ _ (Option.some.inj e))
      · cases e
    · rcases a with a|a
      · exact False.elim (apart _ _ (Option.some.inj e).symm)
      · cases e
    · rcases a with a|a <;> rcases b with b|b
      · exact congrArg (fun x : Off => Sum.inr (Sum.inl x)) (z.injective (Option.some.inj e))
      · cases e
      · cases e
      · cases a; cases b; rfl
  let o : J→Option (Fin 4) := Sum.elim (fun i => some (origOrder i)) (fun _ => none)
  let c : J→ℕ := Sum.elim origCost (Sum.elim offCost (fun _ => inftyCost))
  let r : J→K[X] → ℕ := Sum.elim origValue (Sum.elim offValue (fun _ => inftyValue))
  let b : J→K[X] → ℕ := Sum.elim origFit (fun _ _ => 0)
  let A (i : J) : CenterBlock S (fun P => chartSection ι P (places i)) (o i) (c i) (r i) (b i) :=
    Sum.rec O (fun j => Sum.rec E (fun _ => U) j) i
  let oJ : I↪((i : J) × (A i).keys) :=
    ⟨fun i => ⟨.inl i,original i⟩,fun a b e => Sum.inl.inj (congrArg Sigma.fst e)⟩
  have cp : (∑ i : J,c i)≤9*v.W-25*1048575+5 := by
    change (∑ i : I⊕(Off⊕Unit),_)≤_
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [c,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    omega
  have eq (P : K[X]) (hp : P∈S) : (∑ i : J,r i P)=v.W-1048575+1 := by
    change (∑ i : I⊕(Off⊕Unit),_)=_
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [r,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    simpa only [add_assoc] using earn P hp
  have dc : (∑ i : J,if (o i).isSome then (1:ℕ) else 0)=2097152 := by
    change (∑ i : I⊕(Off⊕Unit),_)=_
    rw [Fintype.sum_sum_type]
    simp only [o,Sum.elim_inl,Sum.elim_inr,Option.isSome_some,Option.isSome_none,
      Bool.false_eq_true,if_true,if_false,Finset.sum_const_zero,add_zero,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id,BinaryIRSProfile.card_index]
  have mc (a : Bool) :
      (∑ i : J,(o i).elim 0 (fun k => siteCenterBudget k a))=
      siteCenterBudget 0 a*v.n0+siteCenterBudget 1 a*v.n1+
        siteCenterBudget 2 a*v.n2+siteCenterBudget 3 a*v.n3 := by
    change (∑ i : I⊕(Off⊕Unit),_)=_
    rw [Fintype.sum_sum_type]
    simp only [o,Sum.elim_inl,Sum.elim_inr,Option.elim,Finset.sum_const_zero,add_zero]
    exact levels a
  have bc (P : K[X]) (hp : P∈S) : (∑ i : J,b i P)=(fits u P).card := by
    change (∑ i : I⊕(Off⊕Unit),_)=_
    rw [Fintype.sum_sum_type]
    simp only [b,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
    exact fit P hp
  have recKey (i : I) : places (oJ i).1=some (ι (BinaryIRSProfile.domain i)) ∧
      (oJ i).2.val=[ι (u i)] := ⟨congrArg some (xx i),originalKey i⟩
  exact center_from_blocks ι u S v pd fitHi mass lo hi ⟨places,inj⟩ o c r b A oJ
    recKey originalPos cp dc mc eq bc

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixChartJoin6407

-- merged module PrefixProfileNativeBlocks6407
section Merged_PrefixProfileNativeBlocks6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Prefix B6401ContactKerD B6407Table4Common
open B6407HardScalarResidual (fits)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

variable {L : Type} [Field L] [CharP L 2] [IsAlgClosed L]

noncomputable def fitAt (u : I→K) (i : I) (P : K[X]) : ℕ :=
  if i∈fits u P then 1 else 0

private theorem fit_total (u : I→K) (P : K[X]) :
    (∑ i,fitAt u i P)=(fits u P).card := by
  unfold fitAt
  rw [←Finset.sum_filter]
  simp

private theorem order_center_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (b : Bool) :
    (∑ i : I,siteCenterBudget ⟨D.k i,by have := cap i; omega⟩ b)=
       siteCenterBudget 0 b*D.n0+siteCenterBudget 1 b*D.n1+
       siteCenterBudget 2 b*D.n2+siteCenterBudget 3 b*D.n3 := by
  have parts (i : I) : siteCenterBudget ⟨D.k i,by have := cap i; omega⟩ b =
      (if D.k i=0 then siteCenterBudget 0 b else 0)+
      (if D.k i=1 then siteCenterBudget 1 b else 0)+
      (if D.k i=2 then siteCenterBudget 2 b else 0)+
      (if 3≤D.k i then siteCenterBudget 3 b else 0) := by
    have h := cap i
    rcases (show D.k i=0 ∨ D.k i=1 ∨ D.k i=2 ∨ D.k i=3 by omega) with e|e|e|e
    · have g : (⟨D.k i,by omega⟩ : Fin 4)=0 := Fin.ext e
      simp [g,e]
    · have g : (⟨D.k i,by omega⟩ : Fin 4)=1 := Fin.ext e
      simp [g,e]
    · have g : (⟨D.k i,by omega⟩ : Fin 4)=2 := Fin.ext e
      simp [g,e]
    · have g : (⟨D.k i,by omega⟩ : Fin 4)=3 := Fin.ext e
      simp [g,e]
  simp_rw [parts,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  unfold KerD45Data.n0 KerD45Data.n1 KerD45Data.n2 KerD45Data.n3
  ring

/-- Complete the nonuniform incidence count from verified local receiver
blocks. All off-receiver charts, infinity, and global tally are constructed. -/
theorem center_from_receiver_blocks (ι : K→+*L) (u : I→K) (S : Finset (K[X]))
    (D₀ : KerD45Data) (cap : ∀ i,D₀.k i≤3) (lo : 5242874≤D₀.W_F) (hi : D₀.W_F≤5872020)
    (pd : ∀ P∈S,P.natDegree≤1048575)
    (fitHi : ∀ P∈S,(fits u P).card≤1482749)
    (f h : BiPoly L) (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (ir : Irreducible (C f+C h*X : ContactPoly L))
    (fw : WeightedCap 1048575 D₀.W_F f) (hw : WeightedCap 1048575 (D₀.W_F-1048575+1) h)
    (hit : (∃ j,(f.coeff j)≠0 ∧ (f.coeff j).natDegree+j*1048575=D₀.W_F) ∨
      (∃ j,(h.coeff j)≠0 ∧ (h.coeff j).natDegree+j*1048575=D₀.W_F-1048575+1))
    (rn : resultant f h 5 4≠0)
    (rd : (resultant f h 5 4).natDegree≤9*D₀.W_F-25*1048575+5)
    (graphs : ∀ P∈S, f.eval (P.map ι)=h.eval (P.map ι)*(P.map ι).derivative ∧
      h.eval (P.map ι)≠0)
    (localData : ∀ i : I,let x := ι (BinaryIRSProfile.domain i)
      ∃ B : CenterBlock S (fun P => taylor x (P.map ι))
        (some ⟨D₀.k i,by have := cap i; omega⟩)
        (rootMultiplicity x (resultant f h 5 4))
        (fun P => rootMultiplicity x (h.eval (P.map ι))) (fitAt u i),
        ∃ o : B.keys,o.val=[ι (u i)] ∧ 0<B.center o) :
    Nonempty (CenterReceipt u S (countsOf D₀)) := by
  classical
  let WF := D₀.W_F
  let H := WF-1048575+1
  let D := 9*WF-25*1048575+5
  let R := resultant f h 5 4
  let x : I↪L := BinaryIRSProfile.domain.trans ⟨ι,ι.injective⟩
  let recv : Finset L := Finset.univ.map x
  let evalH (P : K[X]) := h.eval (P.map ι)
  let off := (S.biUnion fun P => (evalH P).roots.toFinset) \ recv
  let sites := recv∪off
  have dis : Disjoint recv off := Finset.disjoint_left.mpr fun _ h e =>
    (Finset.mem_sdiff.mp e).2 h
  have inc (P : K[X]) (hP : P∈S) : (evalH P).roots.toFinset⊆sites := by
    intro z hz
    by_cases ex : z∈recv
    · exact Finset.mem_union_left _ ex
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P,hP,hz⟩,ex⟩)
  have pd' (P : K[X]) (hP : P∈S) : (P.map ι).natDegree≤1048575 :=
    natDegree_map_le.trans (pd P hP)
  have hv (P : K[X]) (hP : P∈S) : (evalH P).natDegree≤H :=
    eval_degree_le_of_cap _ _ _ _ (pd' P hP) hw
  have rm (P : K[X]) (hP : P∈S) (a : L) : rootMultiplicity a (evalH P)≤H := by
    have d := (natDegree_le_of_dvd (pow_rootMultiplicity_dvd (evalH P) a) (graphs P hP).2).trans (hv P hP)
    simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using d
  have sumPlace (g : L→ℕ) : (∑ a∈sites,g a)=(∑ i : I,g (x i))+(∑ j : off,g j.val) := by
    unfold sites recv
    rw [Finset.sum_union dis,Finset.sum_map,subtype_weight_sum off g]
  have costSum : (∑ i : I,rootMultiplicity (x i) R)+(∑ j : off,rootMultiplicity j.val R)+
      (D-R.natDegree)≤D := by
    have h := place_orders_budget R rn D rd sites (rootMultiplicity · R) (D-R.natDegree)
      (fun z _ => pow_rootMultiplicity_dvd _ _) (by
        have e : D-R.natDegree=rootMultiplicity 0 (reflect D R) := (reflection_order R D rn rd).symm
        rw [e]
        simpa using pow_rootMultiplicity_dvd (reflect D R) 0)
    rw [sumPlace] at h
    exact h
  have earnSum (P : K[X]) (hP : P∈S) :
      (∑ i : I,rootMultiplicity (x i) (evalH P))+(∑ j : off,rootMultiplicity j.val (evalH P))+
        (H-(evalH P).natDegree)=H := by
    have h := finite_rootMultiplicity_sum (evalH P) (graphs P hP).2 (IsAlgClosed.splits _)
      sites (inc P hP)
    rw [sumPlace] at h
    rw [h,Nat.add_sub_of_le (hv P hP)]
  have remote (a : off) : Nonempty (CenterBlock S (fun P => taylor a.val (P.map ι)) none
      (rootMultiplicity a.val R) (fun P => rootMultiplicity a.val (evalH P)) (fun _ => 0)) := by
    obtain ⟨E,earn⟩ := finite_raw_chart H f h a.val fc hc ir rn
    have paid : eventCost E.entries≤rootMultiplicity a.val R := by
      apply (le_rootMultiplicity_iff rn).mpr
      apply (taylor_power_dvd _ _ _).mp
      simpa only [zero_add] using E.spend
    obtain ⟨B,_⟩ := ordinary_chart_block S (fun P => taylor a.val (P.map ι)) _ _
      E.entries E.distinct E.positive E.weight_le E.nonemptyKey paid
      (fun P hP => earn _ (graphs P hP).2 (graphs P hP).1 (rm P hP _))
    exact ⟨B⟩
  have atInfinity : Nonempty (CenterBlock S (fun P => reflect 1048575 (P.map ι)) none
      (D-R.natDegree) (fun P => H-(evalH P).natDegree) (fun _ => 0)) := by
    have prim : residue (infinityChart 1048575 WF f)≠0 ∨ residue (infinityChart 1048575 H h)≠0 :=
      hit.elim (fun e => Or.inl (infinity_cap_primitive _ _ _ e))
        (fun e => Or.inr (infinity_cap_primitive _ _ _ e))
    have bal : WF*4+H*5=D+1048575*(5*4) := by dsimp [WF,H,D]; omega
    obtain ⟨E,earn⟩ := infinity_raw_chart H 1048575 WF H D f h (by decide)
      (by dsimp [WF,H]; omega) bal fc hc.le fw hw rn rd prim
    have paid : eventCost E.entries≤D-R.natDegree := by
      rw [←reflection_order R D rn rd]
      have nn : reflect D R≠0 := fun z => rn (reflect_eq_zero_iff.mp z)
      apply (le_rootMultiplicity_iff nn).mpr
      simpa only [C_0,sub_zero,zero_add] using E.spend
    obtain ⟨B,_⟩ := ordinary_chart_block S (fun P => reflect 1048575 (P.map ι)) _ _
      E.entries E.distinct E.positive E.weight_le E.nonemptyKey paid
      (fun P hP => earn _ (pd' P hP) (graphs P hP).2 (graphs P hP).1 (by omega))
    exact ⟨B⟩
  choose O key mk pos using localData
  let emb : off↪L := ⟨Subtype.val,Subtype.val_injective⟩
  have apart (i : I) (j : off) : x i≠emb j := by
    intro e
    apply (Finset.mem_sdiff.mp j.property).2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,e⟩
  exact join_three_charts ι u S (countsOf D₀) pd fitHi D₀.n_sum_eq_N lo hi x (fun _ => rfl)
    emb apart (fun i => ⟨D₀.k i,by have := cap i; omega⟩)
    (fun i => rootMultiplicity (x i) R) (fun j => rootMultiplicity j.val R) (D-R.natDegree)
    (fun i P => rootMultiplicity (x i) (evalH P)) (fun j P => rootMultiplicity j.val (evalH P))
    (fun P => H-(evalH P).natDegree) (fitAt u) O key mk pos
    (fun j => Classical.choice (remote j)) (Classical.choice atInfinity)
    costSum earnSum (fun P _ => fit_total u P) (order_center_sum D₀ cap)

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixProfileNativeBlocks6407
