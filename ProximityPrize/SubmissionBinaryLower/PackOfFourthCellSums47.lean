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

-- Source unit FourthSphere47.lean
section UnitOfFourthSphere47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

variable {I J:Type*} (S:Finset I) (Q:Finset J) (f:I→ J→ℤ)

def phi (x:ℤ) := x^3+6750000000000*x^2-4*2250000000000^3
def top : ℤ := 8000000000000000*(8004500000000000)^2

theorem phi_eq (x:ℤ) : phi x=(x-2250000000000)*(x+4500000000000)^2 := by
  unfold phi
  ring

theorem phi_upper (diag:∀i∈S,gram Q f i i≤8000000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ gram Q f i j≤2250000000000) :
    (∑i∈S,∑j∈S,phi (gram Q f i j)) ≤ (S.card:ℤ)*top := by
  have hp (i:I) (hi:i∈S) : (∑j∈S,phi (gram Q f i j))≤ top := by
    calc
      _ ≤ ∑j∈S,if i=j then top else 0 := by
        refine Finset.sum_le_sum fun j hj=>?_
        rw [phi_eq]
        split_ifs with h
        · subst j
          have a := diag i hi
          have b := gram_nonneg Q f i
          refine mul_le_mul ?_ ?_ (sq_nonneg _) (by decide)
          · omega
          · exact pow_le_pow_left₀ (by omega) (by omega) _
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair _ hi _ hj h)) (sq_nonneg _)
      _ = top := by simp [hi]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hp

theorem cardinal (T:Finset J) (sub:T⊆Q) (size:T.card≤2097152)
    (lower:∀i∈S,4000000000000000≤ gram T f i i)
    (diag:∀i∈S,gram Q f i i≤8000000000000000)
    (pair:∀i∈S,∀j∈S,i≠j→ gram Q f i j≤2250000000000) :
    S.card≤90000000000 := by
  have u := phi_upper S Q f diag pair
  simp only [phi,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,top] at u
  have c := cube S Q f
  have q := square S Q f T sub size lower
  by_contra fail
  have nn : (90000000000:ℤ)*(S.card:ℤ)<(S.card:ℤ)^2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_right (by omega) (by omega)
  have n : (0:ℤ)<(S.card:ℤ) := by omega
  linarith only [u,c,q,nn,n]

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthSphere47

-- Source unit FourthCoord47.lean
section UnitOfFourthCoord47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

abbrev Coord (L:Type*) := Σ _ : Option L, List L

noncomputable def read (P:L[X]) (k:Option L) : L[X] :=
  match k with
  | none => reflect 1048575 P
  | some z => taylor z P

def earned (P:L[X]) (k:Coord L) : Prop := keyMatches k.2 (read P k.1)

variable (s:Finset (Option L)) (d:Option L→ Deck L)

noncomputable def active : Finset (Coord L) := s.sigma fun k=>(d k).keys

noncomputable def value (P:L[X]) (k:Coord L) : ℤ :=
  (if earned P k then 100000 else 0)-((d k.1).wt k.2:ℤ)

noncomputable def shared (P Q:L[X]) : Finset (Coord L) :=
  (active s d).filter fun k=>earned P k ∧ earned Q k

noncomputable def bank := ∑k∈s,(d k).cost
noncomputable def gain (P:L[X]) := ∑k∈s,(d k).reward (read P k)
noncomputable def hits (P:L[X]) := ∑k∈s,(d k).count (read P k)

theorem shared_self (P:L[X]) : (shared s d P P).card=hits s d P := by
  unfold shared active hits Deck.count
  rw [Finset.card_filter,Finset.sum_sigma]
  simp only [earned,and_self]

theorem shared_le (P Q:L[X]) (p:P.natDegree≤1048575) (q:Q.natDegree≤1048575)
    (ne:P≠Q) : (shared s d P Q).card≤1048575 := by
  have pos (k:Coord L) (hk:k∈shared s d P Q) : 0< k.2.length := by
    have mem := (Finset.mem_sigma.mp (Finset.mem_filter.mp hk).1).2
    exact List.length_pos_iff.mpr ((d k.1).pos _ mem)
  refine shared_prefix_count P Q _ p q ne (shared s d P Q) Sigma.fst (fun k=>k.2.length-1) ?_ ?_
  · rintro ⟨i,u⟩ hu ⟨j,v⟩ hv eq
    have pu := pos _ hu
    have pv := pos _ hv
    have up := (Finset.mem_filter.mp hu).2.1
    have vp := (Finset.mem_filter.mp hv).2.1
    change (i,u.length-1)=(j,v.length-1) at eq
    obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    change 0< u.length at pu
    change 0< v.length at pv
    have h : u=v := by
      refine List.ext_get (by omega) ?_
      intro a ha hb
      exact (up ⟨a,ha⟩).symm.trans (vp ⟨a,hb⟩)
    rw [h]
  · intro k hk
    have lg := pos _ hk
    obtain ⟨up,vp⟩ := (Finset.mem_filter.mp hk).2
    have h : X^(k.2.length-1+1)∣read P k.1-read Q k.1 := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      have u : i< k.2.length := by omega
      rw [coeff_sub,sub_eq_zero]
      exact (up ⟨i,u⟩).trans (vp ⟨i,u⟩).symm
    cases e : k.1 with
    | none => simpa [e,read,reflect_sub] using h
    | some z => simpa [e,read,map_sub] using h

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthCoord47

-- Source unit FourthCoordGram47.lean
section UnitOfFourthCoordGram47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

namespace Sphere47

variable (s:Finset (Option L)) (d:Option L→ Deck L)

theorem gram_id (P Q:L[X]) :
    gram (active s d) (value d) P Q =
      (bank s d:ℤ)+10000000000*((shared s d P Q).card:ℤ)-
        100000*((gain s d P:ℤ)+(gain s d Q:ℤ)) := by
  unfold gram bank shared gain active Deck.cost Deck.reward
  rw [Finset.card_filter,Finset.sum_sigma,Finset.sum_sigma]
  push_cast
  simp only [Finset.mul_sum, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [value,earned]
  by_cases hp : keyMatches k (read P i) <;> by_cases hq : keyMatches k (read Q i) <;> simp [hp,hq] <;> ring

theorem scalar_deck47 (S:Finset (L[X]))
    (deg:∀P∈S,P.natDegree≤1048575)
    (clean:∀P∈S,bank s d+10000000000*1048575≤200000*gain s d P+2250000000000)
    (self:∀P∈S,hits s d P≤1848350)
    (T:Finset (Coord L)) (sub:T⊆active s d) (size:T.card≤2097152)
    (lower:∀P∈S,4000000000000000≤ gram T (value d) P P) :
    S.card≤90000000000 := by
  apply cardinal S (active s d) (value d) T sub size lower
  · intro P hp
    rw [gram_id,shared_self]
    have := clean P hp
    have := self P hp
    omega
  · intro P hp Q hq ne
    rw [gram_id]
    have cp := clean P hp
    have cq := clean Q hq
    have u := shared_le s d P Q (deg P hp) (deg Q hq) ne
    omega

end Sphere47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthCoordGram47

-- Source unit FourthCell47.lean
section UnitOfFourthCell47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

noncomputable def flag (p:Prop) := if p then (1:ℕ) else 0
noncomputable def exceptional (D:KerD45Data) (i:I) := flag (D.k i=2 ∧ a D i=0)
noncomputable def one (D:KerD45Data) (i:I) := flag (D.k i=1)
noncomputable def zero (D:KerD45Data) (i:I) := flag (D.k i=0)
noncomputable def three (D:KerD45Data) (i:I) := flag (3≤ D.k i)
noncomputable def hit (D:KerD45Data) (P:L[X]) (i:I) := flag (P.eval (x i)=y D i)
noncomputable def fits (D:KerD45Data) (P:L[X]) := Finset.univ.filter fun i=>P.eval (x i)=y D i
noncomputable def regular (D:KerD45Data) := Finset.univ.filter fun i=>D.k i=2 ∧ a D i≠0
noncomputable abbrev resultant47 (D:KerD45Data) := resultant (f D) (h D) 5 4

def Member (D:KerD45Data) (P:L[X]) : Prop :=
  P.natDegree≤1048575 ∧ (h D).eval P≠0 ∧ (f D).eval P=(h D).eval P*P.derivative

structure Cell (D:KerD45Data) (i:I) (d:Deck L) (c:ℕ) : Prop where
  spend : d.cost+3104700318*zero D i+1065256734*one D i ≤
    9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+
      7000000*exceptional D i+200000*c
  mark : i∈regular D → [y D i]∈d.keys ∧ d.wt [y D i]=70531
  earn : ∀ P:L[X], Member D P → rootMultiplicity (x i) ((h D).eval P) ≤ H D →
    9425*rootMultiplicity (x i) ((h D).eval P)+42256*hit D P i+10619*three D i+c ≤
      d.reward (taylor (x i) P) ∧
    d.count (taylor (x i) P)+2*hit D P i ≤
      rootMultiplicity (x i) ((h D).eval P)+4*(zero D i+one D i+exceptional D i)

def ExceptionReady47 (D:KerD45Data) := ∀ i:I,D.k i=2 → a D i=0 → ∃d c,Cell D i d c

theorem low_cell47 (ct:ChartNative47 D) (i:I) (lo:D.k i≤1) : ∃d c,Cell D i d c := by
  obtain ⟨m,shape,fo,ho,exactm⟩:=ct.low i lo
  obtain ⟨d,c,r⟩:=finite_low_deck47 (H D) (f D) (h D) (x i) (y D i)
    ct.fc ct.hc (ct.prim _) ct.rn (D.k i) m lo shape fo ho exactm (ct.hodd i) (ct.fodd i)
  have k2:D.k i≠2:=by omega
  have k3:¬3≤ D.k i:=by omega
  refine ⟨d,0,?_,?_,?_⟩
  · simp only [zero,one,three,exceptional,flag,resultant47,k2,k3,false_and,if_false]
    split_ifs at * <;> omega
  · simp [regular,k2]
  · rintro P ⟨_,pn,eq⟩ cap
    obtain ⟨g,b⟩:=r P pn eq cap
    simp only [hit,zero,one,three,exceptional,flag,k2,k3,false_and,if_false]
    split_ifs at * <;> omega

theorem regular_cell47 (ct:ChartNative47 D) (i:I) (k:D.k i=2) (u:a D i≠0) :
    ∃d c,Cell D i d c := by
  obtain ⟨fib,_,ho,ko,_⟩:=ct.two i k
  obtain ⟨d,c,key,wt,r⟩:=regular_deck47 (H D) (f D) (h D) (x i) (y D i) (a D i)
    ct.fc ct.hc u ct.rn ho ko fib
  refine ⟨d,0,?_,fun _=>⟨key,wt⟩,?_⟩
  · simpa [zero,one,three,exceptional,flag,resultant47,k,u] using c
  · rintro P ⟨_,pn,eq⟩ cap
    obtain ⟨g,b⟩:=r P pn eq cap
    simp [hit,zero,one,three,exceptional,flag,k,u]
    split_ifs at * <;> omega

private theorem third_cost47 (d n:ℕ) (c:d≤9425^2*n+7423911875) :
  d+3104700318*0+1065256734*0 ≤ 9425^2*n+3997485086+3426426789*1+7000000*0+200000*0 := by
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.add_assoc]
    exact c
private theorem third_reward47 (n r b:ℕ) (r0:9425*n+42256+10619≤ r) (k:b+2≤ n) :
  9425*n+42256*1+10619*1+0≤ r ∧ b+2*1≤ n+4*(0+0+0):=by omega

theorem third_cell47 (ct:ChartNative47 D) (i:I) (k:D.k i=3) :
    ∃d c,Cell D i d c := by
  obtain ⟨ho,he,ko⟩:=ct.three i k
  obtain ⟨d,c,r⟩:=third_deck47 (H D) (f D) (h D) (x i) (y D i)
    ct.fc ct.hc ct.rn ho he ko
  have zz : zero D i=0:=by simp [zero,flag,k]
  have oo : one D i=0:=by simp [one,flag,k]
  have tt : three D i=1:=by simp [three,flag,k]
  have ee : exceptional D i=0:=by simp [exceptional,flag,k]
  refine ⟨d,0,?_,?_,?_⟩
  · rw [zz,oo,tt,ee]
    exact third_cost47 _ _ c
  · simp [regular,k]
  · rintro P ⟨_,pn,eq⟩ cap
    have fit:=ct.force i k P eq
    obtain ⟨g,b⟩:=r P fit pn eq cap
    have hh : hit D P i=1:=by simp [hit,flag,fit]
    rw [zz,oo,tt,ee,hh]
    exact third_reward47 _ _ _ g b

theorem cells47 (ct:ChartNative47 D) (exc:ExceptionReady47 D) (cap:∀i,D.k i≤3) :
    ∀i:I,∃d c,Cell D i d c := by
  intro i
  by_cases lo:D.k i≤1
  · exact low_cell47 ct i lo
  by_cases k:D.k i=2
  · by_cases u:a D i=0
    · exact exc i k u
    · exact regular_cell47 ct i k u
  · have := cap i
    exact third_cell47 ct i (by omega)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthCell47

-- Source unit FourthCellSums47.lean
section UnitOfFourthCellSums47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

noncomputable abbrev err (D:KerD45Data) := ∑i,exceptional D i

structure Area (D:KerD45Data) : Prop where
  low : D.n0+D.n1≤7152
  high : D.n3≤5070
  exc : D.n0+D.n1+D.n3+err D≤57222
  cap : H D≤4500300
  ok : 325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-
     1065256734*(D.n1:ℤ)+1302626789*(D.n3:ℤ)+7000000*((err D:ℤ)+D.n0+D.n1+D.n3)+8451200000*80≤2250000000000
  dense : H D+4*err D+6*(D.n0+D.n1)≤4717000

theorem flag_sum (p:I→ Prop) [DecidablePred p] : (∑i,flag (p i))=(Finset.univ.filter p).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums0 (D:KerD45Data) : (∑i,zero D i)=D.n0 := by
  unfold KerD45Data.n0 zero
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums1 (D:KerD45Data) : (∑i,one D i)=D.n1 := by
  unfold KerD45Data.n1 one
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sums3 (D:KerD45Data) : (∑i,three D i)=D.n3 := by
  unfold KerD45Data.n3 three
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun _ _=> by unfold flag; split_ifs <;> rfl

theorem sumsH (D:KerD45Data) (P:L[X]) : (∑i,hit D P i)=(fits D P).card := flag_sum _

theorem sumsR (D:KerD45Data) :
    (regular D).card + D.n0+D.n1+D.n3+err D=2097152 := by
  rw [←sums0,←sums1,←sums3,regular,←flag_sum]
  unfold err
  simp only [←Finset.sum_add_distrib]
  calc
    _ = ∑_i:I,(1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold zero one three exceptional flag
      by_cases a0:a D i=0
      · simp only [a0,ne_eq,not_true_eq_false,and_false,and_true,if_false]
        split_ifs <;> omega
      · simp only [a0,ne_eq,not_false_eq_true,and_false,and_true,if_false]
        split_ifs <;> omega
    _ = _ := by simp [BinaryIRSProfile.card_index]

theorem reg_card (ar:Area D) : 2039930 ≤ (regular D).card ∧ (regular D).card≤2097152 := by
  have := sumsR D
  obtain ⟨l,h,e,_⟩:=ar
  omega

theorem cell_cost47 (d:I→ Deck L) (c:I→ℕ) (u:∀i,Cell D i (d i) (c i)) :
    (∑i,(d i).cost)+3104700318*D.n0+1065256734*D.n1 ≤
    9425^2*(∑i,rootMultiplicity (x i) (resultant47 D))+3997485086*2097152+3426426789*D.n3+
      7000000*err D+200000*∑i,c i := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(u i).spend)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,Finset.sum_const,
    Finset.card_univ,BinaryIRSProfile.card_index,smul_eq_mul] at h
  rw [Nat.mul_comm 3997485086 2097152]
  exact h

theorem member_cap (ct:ChartNative47 D) (P:L[X]) (m:Member D P) :
    ((h D).eval P).natDegree≤ H D :=
  eval_degree_le_of_cap 1048575 _ _ _ m.1 ct.hw

theorem mult_cap (ct:ChartNative47 D) (P:L[X]) (m:Member D P) (z:L) :
    rootMultiplicity z ((h D).eval P) ≤ H D := by
  have ld := natDegree_le_of_dvd (pow_rootMultiplicity_dvd ((h D).eval P) z) m.2.1
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at ld
  exact ld.trans (member_cap ct P m)

theorem cell_gain47 (ct:ChartNative47 D) (d:I→ Deck L) (c:I→ℕ) (u:∀i,Cell D i (d i) (c i))
    (P:L[X]) (m:Member D P) :
    9425*(∑i,rootMultiplicity (x i) ((h D).eval P))+42256*(fits D P).card+10619*D.n3+(∑i,c i) ≤
      ∑i,(d i).reward (taylor (x i) P) ∧
    (∑i,(d i).count (taylor (x i) P))+2*(fits D P).card ≤
      (∑i,rootMultiplicity (x i) ((h D).eval P))+4*(D.n0+D.n1+err D) := by
  have k (i:I):=(u i).earn P m (mult_cap ct P m _)
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(k i).1)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(k i).2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,sums0,sums1,sums3,sumsH] at a b
  exact ⟨a,b⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthCellSums47
