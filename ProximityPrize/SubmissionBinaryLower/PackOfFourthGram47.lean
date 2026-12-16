import ProximityPrize.SubmissionBinaryLower.GroupOfFourthChartGuard47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthOverlay47

-- Source unit FourthHighDeck47.lean
section UnitOfFourthHighDeck47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

variable [Infinite L]

theorem chart_cap47 {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:ChartEvents (taylor x r) n) :
    n+eventCost E.entries≤ rootMultiplicity x r := by
  have tn : taylor x r≠0 := fun z => rn ((taylorEquiv x).injective (by simpa using z))
  rw [←rootMultiplicity_taylorLow47 _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
  exact E.spend

theorem chart_single47 {r:L[X]} {x:L} (rn:r≠0) {n:ℕ} (E:ChartEvents (taylor x r) n)
    (long:∀e∈E.entries,1< e.1.length) (y:L) (v:ℕ) (large:9000≤ v) :
    ∃d:Deck L,d.cost+9425^2*n≤9425^2*rootMultiplicity x r+v^2 ∧
      [y]∈d.keys ∧ d.wt [y]=v ∧ ∀P:L[X],
        d.reward (taylor x P)=9425*eventReward E.entries (taylor x P)+(if P.eval x=y then v else 0) ∧
        d.count (taylor x P)≤ eventReward E.entries (taylor x P)+(if P.eval x=y then 1 else 0) := by
  obtain ⟨d,c,rwds,keys,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
  have no : [y] ∉ d.keys := by
    intro hy
    obtain ⟨m,hm⟩ := (keys _).mp hy
    have := long _ hm
    simp at this
  let e : Deck L := ⟨{[y]},fun _=>v,by simp,fun _ _=>large⟩
  refine ⟨d.overlay e,?_,?_,?_,?_⟩
  · have cap := chart_cap47 rn E
    rw [Deck.overlay_cost,c]
    simp only [e,Deck.cost,Finset.sum_singleton,if_neg no,mul_zero,add_zero]
    omega
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))
  · simp [Deck.overlay,e,no]
  · intro P
    have h : keyMatches [y] (taylor x P) ↔ P.eval x=y := by
      simp [keyMatches,coeff_zero_eq_eval_zero,taylor_apply]
    obtain ⟨r,k⟩:=rwds (taylor x P)
    refine ⟨?_,(Deck.overlay_count _ _ _).trans (Nat.add_le_add k ?_)⟩
    · rw [Deck.overlay_reward,r]
      simp only [e,Deck.reward,Finset.sum_singleton,h]
    · simp only [e,Deck.count,Finset.sum_singleton,h,le_refl]

theorem regular_deck47 (B:ℕ) (f h:BiPoly L) (x y a:L)
    (fc:f.natDegree≤5) (hc:h.natDegree=4) (regular:a≠0) (rn:resultant f h 5 4≠0)
    (ho:OrdinaryOrder (shiftBi x y h) 3)
    (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (fibre:residue (shiftBi x y h)=monomial 4 a) :
    ∃d:Deck L,d.cost≤9425^2*rootMultiplicity x (resultant f h 5 4)+3997485086 ∧
      [y]∈d.keys ∧ d.wt [y]=70531 ∧ ∀P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        rootMultiplicity x (h.eval P)≤ B →
        9425*rootMultiplicity x (h.eval P)+(if P.eval x=y then 42256 else 0)≤ d.reward (taylor x P) ∧
        d.count (taylor x P)+(if P.eval x=y then 2 else 0)≤ rootMultiplicity x (h.eval P) := by
  obtain ⟨E,long,rwd⟩ := finite_regular_chart B f h x y a fc hc regular rn ho ko fibre
  obtain ⟨d,c,key,wt,e⟩ := chart_single47 rn E long y 70531 (by decide)
  refine ⟨d,by omega,key,wt,?_⟩
  intro P hn eq cap
  obtain ⟨r,k⟩:=e P
  have := rwd P hn eq cap
  split_ifs at * <;> omega

theorem third_deck47 (B:ℕ) (f h:BiPoly L) (x y:L)
    (fc:f.natDegree≤5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
    (ho:OrdinaryOrder (shiftBi x y h) 5)
    (he:¬OrdinaryOrder (shiftBi x y h) 6)
    (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 7) :
    ∃d:Deck L,d.cost≤9425^2*rootMultiplicity x (resultant f h 5 4)+7423911875 ∧
      ∀P:L[X],P.eval x=y → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        rootMultiplicity x (h.eval P)≤ B →
        9425*rootMultiplicity x (h.eval P)+42256+10619≤ d.reward (taylor x P) ∧
        d.count (taylor x P)+2≤ rootMultiplicity x (h.eval P) := by
  obtain ⟨E,long,rwd⟩ := finite_third_chart B f h x y fc hc rn ho he ko
  obtain ⟨d,c,_,_,e⟩ := chart_single47 rn E long y 100000 (by decide)
  refine ⟨d,by omega,?_⟩
  intro P fit hn eq cap
  obtain ⟨r,k⟩:=e P
  have := rwd P fit hn eq cap
  simp only [if_pos fit] at r k
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthHighDeck47

-- Source unit FourthOutside47.lean
section UnitOfFourthOutside47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

variable [Infinite L]
private theorem resultant_swappedOutside47 (f h : BiPoly L) : resultant h f 4 5=resultant f h 5 4 := by
  simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
    (resultant_comm h f 4 5)

private theorem nonzero_of_resultantOutside47 (f h : BiPoly L) (hz : resultant f h 5 4≠0) :
    f≠0 ∧ h≠0 := by
  constructor
  · intro e
    apply hz
    rw [e,resultant_zero_left]
    simp
  · intro e
    apply hz
    rw [e,resultant_zero_right]
    simp

theorem outside_chart47 (B : ℕ) (f h : BiPoly L) (x : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (prim : residue (shiftBi x 0 f) ≠ 0 ∨ residue (shiftBi x 0 h) ≠ 0) (rn : resultant f h 5 4≠0)
    :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 0,
    ∀ P : L[X],
      h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B →
      eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P) := by
  let fₓ := shiftBi x 0 f
  let hₓ := shiftBi x 0 h
  have hd : hₓ.natDegree=4 := (shift_degree h x 0).trans hc
  have fd : fₓ.natDegree≤5 := (shift_degree f x 0).le.trans fc
  have en : resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4) := by
    rw [shift_resultant_exact_left h f x 0 4 5 hc fc,resultant_swappedOutside47]
    simp [taylor_apply,add_comm]
  have nz : resultant fₓ hₓ 5 4≠0 := by
    rw [←resultant_swappedOutside47,en]
    exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
  obtain ⟨fne,hne⟩ := nonzero_of_resultantOutside47 _ _ nz
  have hh : h≠0 := (nonzero_of_resultantOutside47 _ _ rn).2
  obtain ⟨E⟩ := local_receipt B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
    prim.symm
  refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
  · simpa only [zero_add,←en] using E.spend
  · intro P hn graph bound
    have he : hₓ.eval (taylor x P)=taylor x (h.eval P) := by
      simpa only [C_0,sub_zero] using shifted_eval P h x 0
    have fe : fₓ.eval (taylor x P)=taylor x (f.eval P) := by
      simpa only [C_0,sub_zero] using shifted_eval P f x 0
    have hn' : hₓ.eval (taylor x P)≠0 := by
      rw [he]
      exact fun z => hn ((taylorEquiv x).injective (by simpa using z))
    have eq : fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative := by
      rw [he,fe,graph,taylor_mul,taylor_derivative]
    have er : commonEvalOrder hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P) := by
      rw [graph_reward hₓ fₓ _ _ hn' eq,he]
      exact rootMultiplicity_taylorLow47 _ _ hn
    exact (E.earn _ hn' (by rw [er]; exact bound)).trans er


theorem outside_deck47 (B:ℕ) (f h:BiPoly L) (x:L)
    (fc:f.natDegree≤5) (hc:h.natDegree=4)
    (prim:residue (shiftBi x 0 f) ≠ 0 ∨ residue (shiftBi x 0 h) ≠ 0)
    (rn:resultant f h 5 4≠0) :
    ∃d:Deck L,d.cost≤9425^2*rootMultiplicity x (resultant f h 5 4) ∧
      ∀P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        rootMultiplicity x (h.eval P)≤ B →
        9425*rootMultiplicity x (h.eval P)≤ d.reward (taylor x P) ∧
        d.count (taylor x P)≤ rootMultiplicity x (h.eval P) := by
  obtain ⟨E,earn⟩:=outside_chart47 B f h x fc hc prim rn
  obtain ⟨d,c,rwds,_,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
  have cap := chart_cap47 rn E
  refine ⟨d,by omega,?_⟩
  intro P hn eq bound
  obtain ⟨r,k⟩:=rwds (taylor x P)
  rw [earn P hn eq bound] at r k
  exact ⟨r.ge,k⟩

theorem infinity_deck47 (B w W H D : ℕ) (f h:BiPoly L)
    (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
    (fc:f.natDegree≤5) (hc:h.natDegree≤4)
    (fw:WeightedCap w W f) (hw:WeightedCap w H h)
    (rn:resultant f h 5 4≠0) (rd:(resultant f h 5 4).natDegree≤ D)
    (prim:residue (infinityChart w W f)≠0 ∨ residue (infinityChart w H h)≠0) :
    ∃d:Deck L,d.cost≤9425^2*(D-(resultant f h 5 4).natDegree) ∧
      ∀P:L[X],P.natDegree≤ w → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
        H-(h.eval P).natDegree≤ B →
        9425*(H-(h.eval P).natDegree)≤ d.reward (reflect w P) ∧
        d.count (reflect w P)≤ H-(h.eval P).natDegree := by
  obtain ⟨E,earn⟩:=infinity_raw_chart B w W H D f h wpos balanceW balance fc hc fw hw rn rd prim
  obtain ⟨d,c,rwds,_,_⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
  have cap : eventCost E.entries ≤ D-(resultant f h 5 4).natDegree := by
    have nonzero : reflect D (resultant f h 5 4)≠0 := fun h=>rn (reflect_eq_zero_iff.mp h)
    rw [←reflection_order _ _ rn rd,le_rootMultiplicity_iff nonzero,C_0,sub_zero]
    simpa only [zero_add] using E.spend
  refine ⟨d,by omega,?_⟩
  intro P pd hn eq bound
  obtain ⟨r,k⟩:=rwds (reflect w P)
  rw [earn P pd hn eq bound] at r k
  exact ⟨r.ge,k⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthOutside47

-- Source unit FourthGram47.lean
section UnitOfFourthGram47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

variable {I J R:Type*} (S:Finset I) (Q:Finset J) (V:Finset R)
variable (f:I→ J→ℤ) (g:I→ R→ℤ)

def gram (Q:Finset J) (f:I→ J→ℤ) (s t:I) : ℤ := ∑k∈Q,f s k*f t k

theorem mixed :
    (∑i∈S,∑j∈S,gram Q f i j*gram V g i j) =
    ∑k∈Q,∑l∈V,(∑i∈S,f i k*g i l)^2 := by
  calc
    _ = ∑p∈S×ˢS,∑q∈Q×ˢV, (f p.1 q.1*g p.1 q.2)*(f p.2 q.1*g p.2 q.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _=> Finset.sum_congr rfl fun j _=>?_
      unfold gram
      rw [Finset.sum_product,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _=>?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _=>?_
      ring
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_product]
      refine Finset.sum_congr rfl fun k _=> Finset.sum_congr rfl fun l _=>?_
      rw [Finset.sum_product,pow_two,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _=>?_
      rw [Finset.mul_sum]

theorem cube : 0 ≤ ∑i∈S,∑j∈S,gram Q f i j^3 := by
  let h (i:I) (p:J×J) := f i p.1*f i p.2
  have eq (i j:I) : gram Q f i j^3 = gram Q f i j*gram (Q×ˢQ) h i j := by
    rw [pow_succ',pow_two]
    apply congrArg ((gram Q f i j)*·)
    unfold gram
    rw [Finset.sum_mul,Finset.sum_product]
    refine Finset.sum_congr rfl fun k _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _=>?_
    simp only [h]
    ring
  simp_rw [eq]
  rw [mixed]
  exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem gram_nonneg (i:I) : 0 ≤ gram Q f i i :=
  Finset.sum_nonneg fun _ _=>mul_self_nonneg _

theorem square (T:Finset J) (sub:T⊆Q) (size:T.card≤2097152)
    (diag:∀i∈S,4000000000000000≤ gram T f i i) :
    ((S.card:ℤ)*4000000000000000)^2 ≤ 2097152*(∑i∈S,∑j∈S,gram Q f i j^2) := by
  let d (k:J) := ∑i∈S,f i k*f i k
  have row : (S.card:ℤ)*4000000000000000 ≤ ∑k∈T,d k := by
    unfold d
    rw [Finset.sum_comm]
    simpa [gram] using Finset.sum_le_sum diag
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _=> (1:ℤ)) d
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  have bound : (∑k∈T,d k^2) ≤ ∑i∈S,∑j∈S,gram Q f i j^2 := by
    simp_rw [pow_two]
    rw [mixed]
    have more : (∑k∈T,d k*d k)≤∑k∈Q,d k*d k :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _=>mul_self_nonneg _
    apply more.trans
    refine Finset.sum_le_sum fun k hk=>?_
    rw [←pow_two]
    exact Finset.single_le_sum (f:=fun l=> (∑i∈S,f i k*f i l)^2)
      (fun _ _=>sq_nonneg _) hk
  apply (pow_le_pow_left₀ (by positivity) row 2).trans
  apply cs.trans
  exact mul_le_mul (by exact_mod_cast size) bound
    (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by decide)

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthGram47
