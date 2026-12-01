import ProximityPrize.SubmissionBinaryLower.PrefixExactOrder6407
import ProximityPrize.SubmissionBinaryLower.PrefixGlobalCount6407
import ProximityPrize.SubmissionBinaryLower.PrefixGlobalSpending6407
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401KerDOrders
open B6407HardScalarResidual (fits)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2] [IsAlgClosed L]

/-- The native uniform count from the local regular opening and the degree
caps of the slope-linear graph equation, over the algebraic closure. -/
theorem uniform_list_from_geometry (ι : K→+*L) (u : I→K) (S : Finset (K[X]))
    (WF : ℕ) (lower : 5504993≤WF) (upper : WF≤5511879)
    (pd : ∀ P∈S,P.natDegree≤1048575)
    (shell : ∀ P∈S,1482269≤(fits u P).card ∧ (fits u P).card≤1482749)
    (f h : BiPoly L) (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (ir : Irreducible (C f+C h*X : ContactPoly L))
    (fw : WeightedCap 1048575 WF f) (hw : WeightedCap 1048575 (WF-1048575+1) h)
    (hit : (∃ j,(f.coeff j)≠0 ∧ (f.coeff j).natDegree+j*1048575=WF) ∨
      (∃ j,(h.coeff j)≠0 ∧ (h.coeff j).natDegree+j*1048575=WF-1048575+1))
    (rn : resultant f h 5 4≠0)
    (rd : (resultant f h 5 4).natDegree≤9*WF-25*1048575+5)
    (graphs : ∀ P∈S, f.eval (P.map ι)=h.eval (P.map ι)*(P.map ι).derivative ∧
      h.eval (P.map ι)≠0)
    (regular : ∀ i : I,let x := ι (BinaryIRSProfile.domain i)
      let y := ι (u i)
      OrdinaryOrder (shiftBi x y h) 3 ∧
      OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5 ∧
      ∃ a : L,a≠0 ∧ residue (shiftBi x y h)=monomial 4 a) :
    S.card≤19124761562659934 := by
  classical
  let H := WF-1048575+1
  let D := 9*WF-25*1048575+5
  let R := resultant f h 5 4
  let point : I↪L := BinaryIRSProfile.domain.trans ⟨ι,ι.injective⟩
  let receiver : Finset L := Finset.univ.map point
  let fitset (P : K[X]) : Finset L := (fits u P).map point
  let evalH (P : K[X]) : L[X] := h.eval (P.map ι)
  let sites := receiver∪S.biUnion (fun P => (evalH P).roots.toFinset)
  have inc : receiver⊆sites := Finset.subset_union_left
  have fitinc (P : K[X]) : fitset P⊆receiver := Finset.map_subset_map.mpr (Finset.subset_univ _)
  have cover (P : K[X]) (hP : P∈S) : (evalH P).roots.toFinset⊆sites := by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P,hP,hx⟩)
  have hp (P : K[X]) (hP : P∈S) : (P.map ι).natDegree≤1048575 :=
    natDegree_map_le.trans (pd P hP)
  have hd (P : K[X]) (hP : P∈S) : (evalH P).natDegree≤H :=
    eval_degree_le_of_cap _ _ _ _ (hp P hP) hw
  have finiteOrd (P : K[X]) (hP : P∈S) (x : L) : rootMultiplicity x (evalH P)≤H := by
    have l := (natDegree_le_of_dvd (pow_rootMultiplicity_dvd (evalH P) x) (graphs P hP).2).trans (hd P hP)
    simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using l
  have hinf : residue (infinityChart 1048575 WF f)≠0 ∨ residue (infinityChart 1048575 H h)≠0 :=
    hit.elim (fun e => Or.inl (infinity_cap_primitive _ _ _ e))
      (fun e => Or.inr (infinity_cap_primitive _ _ _ e))
  have bal : WF*4+H*5=D+1048575*(5*4) := by
    dsimp [H,D]
    omega
  obtain ⟨EInf,earnInf⟩ := infinity_raw_chart H 1048575 WF H D f h (by decide)
    (by dsimp [H]; omega) bal fc hc.le fw hw rn rd hinf
  have each (x : L) :
      ∃ E : ChartEvents (taylor x R) (if x∈receiver then 11 else 0),
        (x∈receiver → ∀ e∈E.entries,1<e.1.length) ∧
        ∀ P∈S,eventReward E.entries (taylor x (P.map ι))+(if x∈fitset P then 3 else 0)=
          rootMultiplicity x (evalH P) := by
    by_cases xr : x∈receiver
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp xr
      obtain ⟨ho,ko,a,an,fib⟩ := regular i
      obtain ⟨E,deep,earn⟩ := finite_regular_chart H f h (point i) (ι (u i)) a fc hc an rn ho ko fib
      rw [if_pos xr]
      refine ⟨E,fun _ => deep,?_⟩
      intro P hP
      have c : point i∈fitset P ↔ (P.map ι).eval (point i)=ι (u i) := by
        have idx : point i∈fitset P ↔ i∈fits u P := by
          simp only [fitset,Finset.mem_map]
          exact ⟨fun ⟨j,h,e⟩ => point.injective e ▸ h,fun h => ⟨i,h,rfl⟩⟩
        rw [idx]
        change (i∈Finset.univ.filter (fun i => P.eval (BinaryIRSProfile.domain i)=u i)) ↔ _
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        change _↔(P.map ι).eval (ι (BinaryIRSProfile.domain i))=ι (u i)
        rw [eval_map,eval₂_at_apply,ι.injective.eq_iff]
      have e := earn (P.map ι) (graphs P hP).2 (graphs P hP).1 (finiteOrd P hP _)
      by_cases w : point i∈fitset P
      · simp only [if_pos w] 
        simpa only [if_pos (c.mp w)] using e
      · simp only [if_neg w]
        simpa only [if_neg (fun t => w (c.mpr t))] using e
    · obtain ⟨E,e⟩ := finite_raw_chart H f h x fc hc ir rn
      rw [if_neg xr]
      refine ⟨E,fun contra => False.elim (xr contra),?_⟩
      intro P hP
      rw [if_neg (fun s => xr (fitinc P s)),add_zero]
      exact e _ (graphs P hP).2 (graphs P hP).1 (finiteOrd P hP _)
  choose FinE deep earn using each
  let place := sites.insertNone
  let ev (x : Option L) := x.elim EInf.entries (fun t => (FinE t).entries)
  have finspend (x : L) (_ : x∈sites) :
      (X-C x)^(eventCost (ev (some x))+(if x∈receiver then 11 else 0))∣R := by
    apply (taylor_power_dvd x _ _).mp
    rw [add_comm]
    exact (FinE x).spend
  have infspend : X^(eventCost (ev none))∣reflect D R := by
    change X^(eventCost EInf.entries)∣reflect D R
    simpa only [zero_add] using EInf.spend
  have budget₀ := aggregate_place_cost R rn D rd sites receiver inc
    (fun b => eventCost (ev b)) finspend infspend
  have cards : receiver.card=2097152 := by
    simp [receiver,BinaryIRSProfile.card_index]
  have budget : (∑ b : place,eventCost (ev b.val))≤B6407WeightedPrefix.squaredBudget WF := by
    rw [B6407WeightedPrefix.native_squaredBudget WF lower]
    change (∑ b : place,eventCost (ev b.val))≤D-11*2097152
    rw [Finset.univ_eq_attach (s := place),Finset.sum_attach place (fun x => eventCost (ev x))]
    unfold place
    rw [Finset.sum_insertNone]
    rw [cards] at budget₀
    omega
  have dis (b : place) : (ev b.val).Pairwise (fun a c => a.1≠c.1) := by
    cases b.val
    · exact EInf.distinct
    · exact (FinE _).distinct
  have pos (b : place) : ∀ e∈ev b.val,0<e.2 := by
    cases b.val
    · exact EInf.positive
    · exact (FinE _).positive
  have non (b : place) : ∀ e∈ev b.val,e.1≠[] := by
    cases b.val
    · exact EInf.nonemptyKey
    · exact (FinE _).nonemptyKey
  have ap (i : I) (b : place) (e : b.val=some (ι (BinaryIRSProfile.domain i))) :
      ∀ t∈ev b.val,1<t.1.length := by
    rw [e]
    exact deep (point i) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  apply native_prefix_count_from_places ι u S WF lower upper pd shell place (fun b => ev b.val)
    dis pos non ap budget
  intro P hP
  have inf : eventReward (ev none) (reflect 1048575 (P.map ι))=H-(evalH P).natDegree :=
      earnInf _ (hp P hP) (graphs P hP).2 (graphs P hP).1 (by omega)
  have fee := aggregate_place_reward (evalH P) (graphs P hP).2
      (IsAlgClosed.splits _) H (hd P hP) sites (fitset P) (cover P hP)
      ((fitinc P).trans inc) (fun b => eventReward (ev b) (chartSection ι P b))
      (fun x _ => earn x P hP) inf
  rw [Finset.univ_eq_attach (s := place),Finset.sum_attach place
    (fun x => eventReward (ev x) (chartSection ι P x))]
  unfold place
  rw [Finset.sum_insertNone]
  rw [show (fits u P).card=(fitset P).card from (Finset.card_map _).symm]
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
