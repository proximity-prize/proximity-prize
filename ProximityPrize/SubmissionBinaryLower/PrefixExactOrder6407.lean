import ProximityPrize.SubmissionBinaryLower.PrefixLocalReceipt6407
import ProximityPrize.SubmissionBinaryLower.PrefixNativeRewards6407
import ProximityPrize.SubmissionBinaryLower.PrefixNativeOpening6407
import ProximityPrize.SubmissionBinaryLower.PrefixPrimitive6407
import ProximityPrize.SubmissionBinaryLower.PrefixInfinityResultant6407
import ProximityPrize.SubmissionBinaryLower.PrefixOverlap6407
import Mathlib.Algebra.Polynomial.Expand
set_option Elab.async false

-- merged module PrefixChartReceipts6407
section Merged_PrefixChartReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2] [Infinite L]

structure ChartEvents (r : L[X]) (initial : ℕ) where
  entries : List (Event L)
  distinct : entries.Pairwise (fun x y => x.1≠y.1)
  positive : ∀ e∈entries,0<e.2
  nonemptyKey : ∀ e∈entries,e.1≠[]
  spend : X^(initial+eventCost entries)∣r
  weight_le : ∀ j∈entries,j.2≤5

private theorem resultant_swapped (f h : BiPoly L) : resultant h f 4 5=resultant f h 5 4 := by
  simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
    (resultant_comm h f 4 5)

private theorem nonzero_of_resultant (f h : BiPoly L) (hz : resultant f h 5 4≠0) :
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

private theorem rootMultiplicity_taylor0 (p : L[X]) (x : L) (pn : p≠0) :
    rootMultiplicity 0 (taylor x p)=rootMultiplicity x p := by
  have tn : taylor x p≠0 := fun z => pn ((taylorEquiv x).injective (by simpa using z))
  have e (m : ℕ) : m≤rootMultiplicity 0 (taylor x p) ↔ m≤rootMultiplicity x p := by
    rw [le_rootMultiplicity_iff tn,le_rootMultiplicity_iff pn,C_0,sub_zero]
    exact taylor_power_dvd _ _ _
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

theorem finite_raw_chart (B : ℕ) (f h : BiPoly L) (x : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (ir : Irreducible (C f+C h*X : ContactPoly L)) (rn : resultant f h 5 4≠0) :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 0, ∀ P : L[X],
      h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤B →
      eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P) := by
  let fₓ := shiftBi x 0 f
  let hₓ := shiftBi x 0 h
  have hd : hₓ.natDegree=4 := (shift_degree h x 0).trans hc
  have fd : fₓ.natDegree≤5 := (shift_degree f x 0).le.trans fc
  have en : resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4) := by
    rw [shift_resultant_exact_left h f x 0 4 5 hc fc,resultant_swapped]
    simp [taylor_apply,add_comm]
  have nz : resultant fₓ hₓ 5 4≠0 := by
    rw [←resultant_swapped,en]
    exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
  obtain ⟨fne,hne⟩ := nonzero_of_resultant _ _ nz
  have hh : h≠0 := (nonzero_of_resultant _ _ rn).2
  obtain ⟨E⟩ := local_receipt B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
    ((spatial_shift_primitive f h hh ir x).symm)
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
      exact rootMultiplicity_taylor0 _ _ hn
    exact (E.earn _ hn' (by rw [er]; exact bound)).trans er

theorem infinity_cap_primitive (w H : ℕ) (q : BiPoly L)
    (hit : ∃ j,(q.coeff j)≠0 ∧ (q.coeff j).natDegree+j*w=H) :
    residue (infinityChart w H q)≠0 := by
  obtain ⟨j,hj,e⟩ := hit
  have le : j*w≤H := by omega
  intro zero
  have key := congrArg (fun p : L[X] => p.coeff j) zero
  change ((infinityChart w H q).map (evalRingHom 0)).coeff j=0 at key
  rw [coeff_map,infinity_coeff] at key
  change (reflect (H-j*w) (q.coeff j)).eval 0=0 at key
  rw [←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega : 0≤H-j*w),Nat.sub_zero,
    show H-j*w=(q.coeff j).natDegree by omega,coeff_natDegree] at key
  exact hj (leadingCoeff_eq_zero.mp key)

theorem infinity_raw_chart (B w W H D : ℕ) (f h : BiPoly L)
    (wpos : 0<w) (balanceW : W=H+(w-1)) (balance : W*4+H*5=D+w*(5*4))
    (fc : f.natDegree≤5) (hc : h.natDegree≤4)
    (fw : WeightedCap w W f) (hw : WeightedCap w H h)
    (rn : resultant f h 5 4≠0) (rd : (resultant f h 5 4).natDegree≤D)
    (prim : residue (infinityChart w W f)≠0 ∨ residue (infinityChart w H h)≠0) :
    ∃ E : ChartEvents (reflect D (resultant f h 5 4)) 0, ∀ P : L[X],
      P.natDegree≤w → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
      H-(h.eval P).natDegree≤B →
      eventReward E.entries (reflect w P)=H-(h.eval P).natDegree := by
  let fInf := infinityChart w W f
  let hInf := infinityChart w H h
  have en : resultant hInf fInf 4 5=reflect D (resultant f h 5 4) := by
    rw [resultant_swapped]
    exact infinity_resultant f h w W H 5 4 D fw hw rd balance
  have nz : resultant fInf hInf 5 4≠0 := by
    rw [←resultant_swapped,en]
    exact fun z => rn (reflect_eq_zero_iff.mp z)
  obtain ⟨fne,hne⟩ := nonzero_of_resultant _ _ nz
  obtain ⟨E⟩ := local_receipt B hInf fInf 4 5 (by decide) (by decide)
    ((infinity_ordinate w H h).trans hc) ((infinity_ordinate w W f).trans fc)
    hne fne prim.symm
  refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
  · simpa only [zero_add,←en] using E.spend
  · intro P pd hn root b
    have he : hInf.eval (reflect w P)=reflect H (h.eval P) := infinity_eval w H h P pd hw
    have hn' : hInf.eval (reflect w P)≠0 := by
      rw [he]
      exact fun z => hn (reflect_eq_zero_iff.mp z)
    have eq : fInf.eval (reflect w P)=hInf.eval (reflect w P)*
        (C (w:L)*reflect w P+X*(reflect w P).derivative) := by
      unfold fInf hInf
      rw [balanceW] at fw ⊢
      exact infinity_graph w H wpos f h P pd fw hw root
    have er : commonEvalOrder hInf fInf (reflect w P)=H-(h.eval P).natDegree := by
      rw [graph_reward hInf fInf _ _ hn' eq,he]
      exact reflection_order _ _ hn (eval_degree_le_of_cap _ _ _ _ pd hw)
    exact (E.earn _ hn' (by rw [er]; exact b)).trans er

theorem finite_regular_chart (B : ℕ) (f h : BiPoly L) (x y a : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4) (regular : a≠0)
    (rn : resultant f h 5 4≠0)
    (ho : OrdinaryOrder (shiftBi x y h) 3)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (fibre : residue (shiftBi x y h)=monomial 4 a) :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 11,
      (∀ e∈E.entries,1<e.1.length) ∧ ∀ P : L[X],
      h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤B →
      eventReward E.entries (taylor x P)+ (if P.eval x=y then 3 else 0) =
        rootMultiplicity x (h.eval P) := by
  obtain ⟨V,W,_,_,ex,dv,dw,det⟩ := open_regular_at f h x y a fc hc regular ho ko fibre
  have eq : (X:L[X])^11*resultant V W 4 5=taylor x (resultant f h 5 4) := by
    simpa [taylor_apply,add_comm] using det
  have resn : resultant W V 5 4≠0 := by
    intro z
    have t : resultant V W 4 5=0 := (resultant_swapped W V).trans z
    rw [t,mul_zero] at eq
    exact rn ((taylorEquiv x).injective (by simpa using eq.symm))
  obtain ⟨wn,vn⟩ := nonzero_of_resultant W V resn
  have blow_le (q : BiPoly L) : (blow q).natDegree≤q.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [blow_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
  have vD : V.natDegree≤4 := by
    have lh := (blow_le (shiftBi x y h)).trans ((shift_degree h x y).le.trans hc.le)
    rw [dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) vn,natDegree_pow,natDegree_C,
      mul_zero,zero_add] at lh
    exact lh
  have wD : W.natDegree≤5 := by
    have fw : (corrected (shiftBi x y f) (shiftBi x y h)).natDegree≤5 := by
      unfold corrected
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le _ _).trans ((shift_degree f x y).le.trans fc)
      · have t := natDegree_mul_le (p := (X : BiPoly L)) (q := shiftBi x y h)
        rw [natDegree_X,shift_degree,hc] at t
        exact t
    have bw := (blow_le _).trans fw
    rw [dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
      mul_zero,zero_add] at bw
    exact bw
  have wr : residue W≠0 := reduced_nonzero_of_exact _ _ _ ko ex dw
  obtain ⟨R⟩ := local_receipt B V W 4 5 (by decide) (by decide) vD wD vn wn (Or.inr wr)
  let entries := R.events.map (fun e => (y::e.1,e.2))
  have pos (e : Event L) (he : e∈entries) : 1<e.1.length := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have len := List.length_pos_iff.mpr (R.nonemptyKey _ hj)
    simpa only [List.length_cons] using Nat.succ_lt_succ len
  refine ⟨⟨entries,?_,?_,?_,?_,?_⟩,pos,?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} ne eq => ne (List.cons.inj eq).2) R.distinct
  · intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact R.positive j hj
  · intro e he z
    have t := pos e he
    rw [z,List.length_nil] at t
    omega
  · change X^(11+eventCost entries)∣_
    have e : eventCost entries=eventCost R.events := by simp [eventCost,entries,List.map_map,Function.comp_def]
    rw [e,pow_add,←eq]
    exact mul_dvd_mul dvd_rfl R.spend
  · intro j hj
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hj
    exact (R.weightUpper e hm).trans (by decide)
  · intro P hn graph bd
    by_cases fit : P.eval x=y
    · obtain ⟨U,sec,un,ord⟩ := regular_opening_reward f h V W P x y fit graph hn ho ko dv dw
      have cut : commonEvalOrder V W U≤B := by omega
      have pp : taylor x P=C y+X*U := by rw [sec]; ring
      change eventReward entries (taylor x P)+_ = _
      rw [prepended_event_reward _ _ _ _ pp,R.earn _ un cut,if_pos fit]
      omega
    · have fn : (taylor x P).eval 0≠y := by simpa [taylor_eval] using fit
      have e : eventReward entries (taylor x P)=0 := prepended_event_no_reward _ _ _ fn
      rw [e,if_neg fit,zero_add]
      symm
      apply rootMultiplicity_eq_zero
      intro root
      have ev := shifted_eval P h x y
      have H := congrArg (eval 0) ev
      rw [eval_residue,fibre,eval_monomial,eval_sub,eval_C,taylor_eval,zero_add,taylor_eval,zero_add] at H
      rw [show (h.eval P).eval x=0 from root] at H
      exact (mul_ne_zero regular (pow_ne_zero _ (sub_ne_zero.mpr fit))) H

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixChartReceipts6407

-- merged module PrefixThirdChart6407
section Merged_PrefixThirdChart6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2]

/-- The order-three opening is the same padded determinant scaling with
total exponents five and seven. -/
theorem third_opening_resultant (f h V W : BiPoly L) (hd : h.natDegree≤4)
    (hv : blow h=C (X:L[X])^5*V)
    (hw : blow (corrected f h)=C (X:L[X])^7*W) :
    (X:L[X])^29*resultant V W 4 5=resultant h f 4 5 := by
  have r : resultant (blow h) (blow (corrected f h)) 4 5=
      (X:L[X])^(4*5)*resultant h (corrected f h) 4 5 :=
    resultant_scale_variable h (corrected f h) 4 5 X X_ne_zero
  rw [hv,hw,←C_pow,←C_pow,resultant_C_mul_left,resultant_C_mul_right,corrected_resultant f h hd] at r
  simp only [←pow_mul,←mul_assoc,←pow_add] at r
  have l : (7*4+5*5:ℕ)=24+29 := by decide
  have rr : (4*5+4:ℕ)=24 := by decide
  have eq : (X:L[X])^24*(X^29*resultant V W 4 5)=X^24*resultant h f 4 5 := by
    simpa only [l,rr,pow_add,mul_assoc] using r
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq

/-- An arbitrary pure opening of exponents m and m+2 leaves one
slope evaluation and a multiple of it on every fitting graph. -/
theorem pure_opening_evaluation (m : ℕ) (f h V W : BiPoly L) (P : L[X]) (x y : L)
    (fit : P.eval x=y) (root : f.eval P=h.eval P*P.derivative)
    (dv : blow (shiftBi x y h)=C (X:L[X])^m*V)
    (dw : blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:L[X])^(m+2)*W) :
    ∃ U : L[X],X*U=taylor x P-C y ∧ (X:L[X])^m*V.eval U=taylor x (h.eval P) ∧
      V.eval U∣W.eval U := by
  have first : (taylor x P-C y).eval 0=0 := by simp [taylor_eval,fit]
  obtain ⟨U,u⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using first)
  have s1 := congrArg (fun p : BiPoly L => p.eval U) dv
  have s2 := congrArg (fun p : BiPoly L => p.eval U) dw
  have e : (C (X:L[X])*X : BiPoly L).eval U=taylor x P-C y := by
    rw [eval_mul,eval_C,eval_X]
    exact u.symm
  simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at s1
  simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at s2
  have s2' : X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^(m+2)*W.eval U := by
    unfold corrected at s2
    simpa only [eval_add,eval_mul,eval_C,eval_X,shifted_eval] using s2
  rw [root,taylor_mul,taylor_derivative] at s2'
  have rem : X^2∣taylor x P-C y+X*(taylor x P).derivative := by
    rw [X_pow_dvd_iff]
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · simp [coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero,fit]
    · rw [coeff_add,coeff_sub]
      have e : (X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1 := by
        rw [mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
        simp
      simp [e,CharTwo.add_self_eq_zero]
  obtain ⟨D,d⟩ := rem
  have w : X^(m+2)*W.eval U=X^(m+2)*(V.eval U*D) := by
    rw [←s2']
    calc
      _ = taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative) := by ring
      _ = _ := by rw [s1,d,pow_add]; ring
  exact ⟨U,u.symm,s1.symm,⟨D,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) w⟩⟩

theorem pure_opening_reward (m : ℕ) (f h V W : BiPoly L) (P : L[X]) (x y : L)
    (fit : P.eval x=y) (root : f.eval P=h.eval P*P.derivative) (nz : h.eval P≠0)
    (dv : blow (shiftBi x y h)=C (X:L[X])^m*V)
    (dw : blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:L[X])^(m+2)*W) :
    ∃ U : L[X],X*U=taylor x P-C y ∧ V.eval U≠0 ∧
      m+commonEvalOrder V W U=rootMultiplicity x (h.eval P) := by
  obtain ⟨U,sec,eq,dvd⟩ := pure_opening_evaluation m f h V W P x y fit root dv dw
  have vn : V.eval U≠0 := by
    intro h0
    rw [h0,mul_zero] at eq
    exact nz ((taylorEquiv x).injective (by simpa using eq.symm))
  have er (j : ℕ) : j≤commonEvalOrder V W U ↔ j+m≤rootMultiplicity x (h.eval P) := by
    rw [commonEvalOrder_powers V W U vn,show j+m=m+j by omega,le_rootMultiplicity_iff nz,
      ←taylor_power_dvd,←eq,pow_add]
    rw [mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
    exact ⟨fun ⟨h,_⟩ => h,fun h => ⟨h,h.trans dvd⟩⟩
  have lo := (er (commonEvalOrder V W U)).mp le_rfl
  have hi : rootMultiplicity x (h.eval P)≤m+commonEvalOrder V W U := by
    by_contra! g
    exact (Nat.not_succ_le_self _) ((er (commonEvalOrder V W U+1)).mpr (by omega))
  exact ⟨U,sec,vn,by omega⟩

theorem finite_third_chart [Infinite L] (B : ℕ) (f h : BiPoly L) (x y : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (rn : resultant f h 5 4≠0)
    (ho : OrdinaryOrder (shiftBi x y h) 5)
    (he : ¬OrdinaryOrder (shiftBi x y h) 6)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 7) :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 29,
      (∀ e∈E.entries,1<e.1.length) ∧ ∀ P : L[X],
      P.eval x=y → h.eval P≠0 → f.eval P=h.eval P*P.derivative →
      rootMultiplicity x (h.eval P)≤B →
      eventReward E.entries (taylor x P)+5=rootMultiplicity x (h.eval P) := by
  let sf := shiftBi x y f
  let sh := shiftBi x y h
  obtain ⟨V,dv⟩ := blow_divisible sh 5 ho
  obtain ⟨W,dw⟩ := blow_divisible (corrected sf sh) 7 ko
  have hs : sh.natDegree=4 := (shift_degree h x y).trans hc
  have resEq : (X:L[X])^29*resultant V W 4 5=taylor x (resultant f h 5 4) := by
    rw [third_opening_resultant sf sh V W hs.le dv dw]
    change resultant (shiftBi x y h) (shiftBi x y f) 4 5=_
    rw [shift_resultant_exact_left h f x y 4 5 hc fc]
    have sw : resultant h f 4 5 = resultant f h 5 4 := by
      simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using resultant_comm h f 4 5
    rw [sw]
    simp [taylor_apply,add_comm]
  have resn : resultant V W 4 5≠0 := by
    intro z
    rw [z,mul_zero] at resEq
    exact rn ((taylorEquiv x).injective (by simpa using resEq.symm))
  have vn : V≠0 := by
    intro hz
    apply resn
    rw [hz,resultant_zero_left]
    simp
  have wn : W≠0 := by
    intro hz
    apply resn
    rw [hz,resultant_zero_right]
    simp
  have blow_le (q : BiPoly L) : (blow q).natDegree≤q.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [blow_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
  have vD : V.natDegree≤4 := by
    have e := (blow_le sh).trans hs.le
    rw [dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) vn,natDegree_pow,natDegree_C,
      mul_zero,zero_add] at e
    exact e
  have wD : W.natDegree≤5 := by
    have fw : (corrected sf sh).natDegree≤5 := by
      unfold corrected
      apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le _ _).trans ((shift_degree f x y).le.trans fc)
      · have t := natDegree_mul_le (p := (X : BiPoly L)) (q := sh)
        rw [natDegree_X,hs] at t
        exact t
    have bw := (blow_le _).trans fw
    rw [dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
      mul_zero,zero_add] at bw
    exact bw
  have vr : residue V≠0 := reduced_nonzero_of_exact _ _ _ ho he dv
  obtain ⟨R⟩ := local_receipt B V W 4 5 (by decide) (by decide) vD wD vn wn (Or.inl vr)
  let entries := R.events.map (fun e => (y::e.1,e.2))
  have pos (e : Event L) (he : e∈entries) : 1<e.1.length := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have len := List.length_pos_iff.mpr (R.nonemptyKey _ hj)
    simpa only [List.length_cons] using Nat.succ_lt_succ len
  refine ⟨⟨entries,?_,?_,?_,?_,?_⟩,pos,?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} ne eq => ne (List.cons.inj eq).2) R.distinct
  · intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact R.positive j hj
  · intro e he z
    have t := pos e he
    rw [z,List.length_nil] at t
    omega
  · change X^(29+eventCost entries)∣_
    have e : eventCost entries=eventCost R.events := by simp [eventCost,entries,List.map_map,Function.comp_def]
    rw [e,pow_add,←resEq]
    exact mul_dvd_mul dvd_rfl R.spend
  · intro j hj
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hj
    exact (R.weightUpper e hm).trans (by decide)
  · intro P fit hn graph bd
    obtain ⟨U,sec,un,ord⟩ := pure_opening_reward 5 f h V W P x y fit graph hn dv dw
    have cut : commonEvalOrder V W U≤B := by omega
    have pp : taylor x P=C y+X*U := by rw [sec]; ring
    change eventReward entries (taylor x P)+_ = _
    rw [prepended_event_reward _ _ _ _ pp,R.earn _ un cut]
    omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixThirdChart6407

-- merged module PrefixTangent6407
section Merged_PrefixTangent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2]

theorem residual_coefficient (p q : BiPoly L) (m j : ℕ) (jm : j≤m)
    (eq : blow p=C (X:L[X])^m*q) :
    (residue q).coeff j=(p.coeff j).coeff (m-j) := by
  have eqn := congrArg (fun p : BiPoly L => p.coeff j) eq
  simp only [blow_coeff,←C_pow,coeff_C_mul] at eqn
  have pows : (X:L[X])^j*(p.coeff j)=(X:L[X])^j*(X^(m-j)*(q.coeff j)) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le jm]
    exact eqn
  have e := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) pows
  have ce := congrArg (fun q : L[X] => q.coeff (m-j)) e
  have ec : ((X:L[X])^(m-j)*q.coeff j).coeff (m-j)=(q.coeff j).coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul (q.coeff j) (m-j) 0
  rw [ec] at ce
  rw [residue,coeff_map]
  exact (coeff_zero_eq_eval_zero _).symm.trans ce.symm

theorem residual_even (p q : BiPoly L) (m : ℕ)
    (zero : ∀ j,j%2=1 → j≤m → (p.coeff j).coeff (m-j)=0)
    (eq : blow p=C (X:L[X])^m*q) :
    ∀ j,j%2=1 → (residue q).coeff j=0 := by
  intro j e
  by_cases h : j≤m
  · rw [residual_coefficient p q m j h eq,zero j e h]
  · exact coeff_eq_zero_of_natDegree_lt ((reduced_degree_le _ _ _ eq).trans_lt (by omega))

private theorem parity_sum_nonzero (a b : L[X])
    (ae : ∀ i,i%2=1 → a.coeff i=0)
    (be : ∀ i,i%2=1 → b.coeff i=0) (nz : a≠0 ∨ b≠0) :
    a+X*b≠0 := by
  intro z
  have eb (i : ℕ) : b.coeff i=0 := by
    by_cases odd : i%2=1
    · exact be i odd
    · have e := congrArg (fun p : L[X] => p.coeff (i+1)) z
      rw [coeff_add,coeff_X_mul,coeff_zero,ae _ (by omega),zero_add] at e
      exact e
  have hb : b=0 := Polynomial.ext fun i => (eb i).trans (coeff_zero _).symm
  rw [hb,mul_zero,add_zero] at z
  exact nz.elim (fun n => n z) (fun n => n hb)

/-- The nonzero degree-≤m+1 polynomial defining all fitting tangent
slopes when a raw site has even common order m. -/
theorem fitting_tangent_polynomial (m : ℕ) (f h v w : BiPoly L) (x y : L)
    (dv : blow (shiftBi x y f)=C (X:L[X])^m*v)
    (dw : blow (shiftBi x y h)=C (X:L[X])^m*w)
    (ve : ∀ i,i%2=1 → (residue v).coeff i=0)
    (we : ∀ i,i%2=1 → (residue w).coeff i=0)
    (primitive : residue v≠0 ∨ residue w≠0) :
    ∃ G : L[X],G≠0 ∧ G.natDegree≤m+1 ∧ ∀ P : L[X],
      P.eval x=y → f.eval P=h.eval P*P.derivative →
      G.eval ((taylor x P).coeff 1)=0 := by
  let G := residue v+X*residue w
  refine ⟨G,parity_sum_nonzero _ _ ve we primitive,?_,?_⟩
  · apply (natDegree_add_le _ _).trans
    have u := reduced_degree_le _ _ _ dv
    have v := reduced_degree_le _ _ _ dw
    have t := natDegree_mul_le (p := (X:L[X])) (q := residue w)
    rw [natDegree_X] at t
    exact max_le (by omega) (t.trans (by omega))
  · intro P fit eq
    have candidate : (taylor x P-C y).eval 0=0 := by simp [taylor_eval,fit]
    obtain ⟨U,u⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
    have q (a b : BiPoly L) (d : blow (shiftBi x y a)=C (X:L[X])^m*b) :
        (X:L[X])^m*b.eval U=taylor x (a.eval P) := by
      have e : (C (X:L[X])*X : BiPoly L).eval U=taylor x P-C y := by
        rw [eval_mul,eval_C,eval_X]
        exact u.symm
      have t := congrArg (fun a : BiPoly L => a.eval U) d
      simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at t
      exact t.symm
    have order : v.eval U=w.eval U*(taylor x P).derivative := by
      apply mul_left_cancel₀ (pow_ne_zero m X_ne_zero)
      rw [←mul_assoc,q _ _ dv,q _ _ dw,eq,taylor_mul,taylor_derivative]
    have J := congrArg (eval (0:L)) order
    have der : (taylor x P).derivative.eval 0=(taylor x P).coeff 1 := by
      rw [←coeff_zero_eq_eval_zero,coeff_derivative]
      simp
    rw [eval_residue v U,eval_mul,eval_residue w U,der] at J
    have first : U.eval 0=(taylor x P).coeff 1 := by
      have E := congrArg (fun p : L[X] => p.coeff 1) u
      rw [coeff_sub,coeff_C] at E
      have ed : (X*U).coeff 1=U.coeff 0 := by simpa only [Nat.zero_add] using coeff_X_mul U 0
      rw [if_neg (by decide : (1:ℕ)≠0),sub_zero,ed,coeff_zero_eq_eval_zero] at E
      exact E.symm
    rw [first] at J
    simp only [G,eval_add,eval_mul,eval_X,J,mul_comm ((taylor x P).coeff 1),
      CharTwo.add_self_eq_zero]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixTangent6407

-- merged module PrefixNativeTangent6407
section Merged_PrefixNativeTangent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6407Table4Common B6401ContactKerD B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem native_shift_slope_parity (D : KerD45Data) (i : I) (j : ℕ) (odd : j%2=1) :
    (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff j=0 := by
  rw [D.shiftBi_f1_eq,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

theorem native_shift_constant_parity (D : KerD45Data) (i : I) (a b : ℕ)
    (oa : a%2=1) (ob : b%2=1) :
    ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff b).coeff a=0 := by
  rw [D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),zero_add]
  split_ifs
  · rw [←expand_eq_comp_X_pow,coeff_expand (by decide : 0<2)]
    have no : ¬2∣a := by
      intro d
      have e := Nat.mod_eq_zero_of_dvd d
      omega
    rw [if_neg no]
  · simp


end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixNativeTangent6407

-- merged module PrefixExactOrder6407
section Merged_PrefixExactOrder6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

section Common
variable {L : Type*} [CommRing L] [CharP L 2]

private def weighed (Q : LocalPoly L) (m : ℕ) : Prop :=
  ∀ i j,i+2*j<m → twCoeff Q i j=0

private theorem weighed_zero (Q : LocalPoly L) : weighed Q 0 :=
  fun _ _ h => False.elim (by omega)

private theorem weighed_mono {Q : LocalPoly L} {m n : ℕ} (le : m≤n) (h : weighed Q n) :
    weighed Q m := fun _ _ k => h _ _ (k.trans_le le)

private theorem weighed_add {f g : LocalPoly L} {m : ℕ} (hf : weighed f m) (hg : weighed g m) :
    weighed (f+g) m := by
  intro i j q
  have a := hf i j q
  have b := hg i j q
  unfold twCoeff at a b ⊢
  simp [a,b]

private theorem weighed_mul {f g : LocalPoly L} {m n : ℕ} (hf : weighed f m) (hg : weighed g n) :
    weighed (f*g) (m+n) := by
  intro i j q
  unfold twCoeff
  rw [coeff_mul,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro a ha
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro b hb
  have x := Finset.mem_antidiagonal.mp ha
  have y := Finset.mem_antidiagonal.mp hb
  by_cases h : a.1+2*b.1<m
  · have z := hf a.1 b.1 h
    unfold twCoeff at z
    rw [z,zero_mul]
  · have z := hg a.2 b.2 (by omega)
    unfold twCoeff at z
    rw [z,mul_zero]

private theorem weighed_pow {f : LocalPoly L} {n : ℕ} (h : weighed f n) (m : ℕ) :
    weighed (f^m) (n*m) := by
  induction m with
  | zero => simpa using weighed_zero (1:LocalPoly L)
  | succ m ih => simpa only [pow_succ,Nat.mul_succ] using weighed_mul ih h

private theorem weighed_sum {J : Type*} (s : Finset J) (m : ℕ) (f : J→LocalPoly L)
    (each : ∀ j∈s,weighed (f j) m) : weighed (∑ j∈s,f j) m := by
  intro i j ij
  unfold twCoeff
  rw [finsetSum_coeff,finsetSum_coeff]
  exact Finset.sum_eq_zero fun r hr => each r hr i j ij

private noncomputable def locScalar : L→+*LocalPoly L :=
  Polynomial.C.comp (Polynomial.C.comp Polynomial.C)

private noncomputable def locBase (x : L) : L[X]→+*LocalPoly L :=
  eval₂RingHom locScalar (locC x+locT)

private noncomputable def locBi (x y : L) : BiPoly L→+*LocalPoly L :=
  eval₂RingHom (locBase x) (locC y+(locW+locT*locR))

private noncomputable def locContact (x y : L) : ContactPoly L→+*LocalPoly L :=
  eval₂RingHom (locBi x y) locR

private theorem local_expansion (x y : L) {w W : ℕ} (fc : KerDIdx w W 1→L) :
    expand _ 2 (∑ e,locC (fc e)*kerDLocalPoly x y e.val)=
      locContact x y (∑ e,cC (fc e)*kerDBasisPoly e.val) := by
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  have t : (expand (L[X][X]) 2 (locT : LocalPoly L))=locT^2 := by simp [locT]
  have u :
      (expand (L[X][X]) 2 (localU : LocalPoly L))=(locW+locT*locR)^2 := by
    unfold localU
    have z : (2:LocalPoly L)=0 := CharTwo.two_eq_zero
    simp only [map_add,map_mul,map_pow,locW,locR,locT,expand_C,expand_X]
    linear_combination -(C (Polynomial.X:L[X][X])*X*C (C Polynomial.X))*z
  unfold kerDLocalPoly kerDBasisPoly
  simp only [map_mul,map_pow,map_add,u,t,locT,locW,locR,locC,expand_C,expand_X]
  simp [locContact,locBi,locBase,locScalar,cC,cX,cY,cR,locC,locR,locW,locT,
    map_mul,map_pow,map_add,CharTwo.add_self_eq_zero]
  have reduction (r s z u v : LocalPoly L) :
      u+(v+r*s)+(z+s)*r=u+z*r+v := by
    have z : (2:LocalPoly L)=0 := CharTwo.two_eq_zero
    linear_combination r*s*z
  rw [reduction]
  try simp only [CharTwo.add_sq]
  ring_nf
  simp [CharTwo.two_eq_zero]
  ring

private theorem locBi_shift (x y : L) (p : BiPoly L) :
    locBi x y p=locBi 0 0 (shiftBi x y p) := by
  have e₀ : locBase x=(locBase 0).comp (compRingHom (C x+X)) := by
    ext <;> simp [locBase,locScalar,locC,locT]
  let m : BiPoly L→+*BiPoly L := (compRingHom (C (C y)+X)).comp
    (mapRingHom (compRingHom (C x+X)))
  have e : locBi x y=(locBi 0 0).comp m := by
    ext <;> simp [locBi,locBase,locScalar,locC,locW,locT,locR,m,Dvd.dvd]
  change locBi x y p=(locBi 0 0).comp m p
  rw [e]

private theorem map_locContact {M : Type*} [CommRing M] (ι : L→+*M)
    (x y : L) (P : ContactPoly L) :
    B6407MixedRegular.mapCPoly ι (locContact x y P)=
      locContact (ι x) (ι y) (B6407MixedRegular.mapCPoly ι P) := by
  let phi := B6407MixedRegular.mapCPoly ι
  have e : phi.comp (locContact x y) = (locContact (ι x) (ι y)).comp phi := by
    ext <;> simp [phi,B6407MixedRegular.mapCPoly,locContact,locBi,locBase,locScalar,
      locC,locR,locT,locW,map_mul,map_add]
  exact congrArg (fun g : ContactPoly L→+*ContactPoly M => g P) e

/-- Exact localization commutes with a constant seed lift. -/
theorem local_constant_lift {w W : ℕ} (x y : L)
    (f0 : KerDIdx w W 1→L) (f1 : KerDIdx w W 1 → Polynomial L)
    (h :
      (∑ e,cC (f1 e)*kerDBasisPoly e.val)=
        B6407MixedRegular.mapCPoly Polynomial.C (∑ e,cC (f0 e)*kerDBasisPoly e.val)) :
    (∑ e,locC (f1 e)*kerDLocalPoly (C x) (C y) e.val)=
      B6407MixedRegular.mapCPoly Polynomial.C (∑ e,locC (f0 e)*kerDLocalPoly x y e.val) := by
  apply Polynomial.expand_injective (R := L[X][X][X]) (by decide : 0<2)
  let local0 := ∑ e,locC (f0 e)*kerDLocalPoly x y e.val
  let local1 := ∑ e,locC (f1 e)*kerDLocalPoly (C x) (C y) e.val
  let factor := ∑ e,cC (f0 e)*kerDBasisPoly e.val
  let factor' := ∑ e,cC (f1 e)*kerDBasisPoly e.val
  let seed : ContactPoly L→+*ContactPoly L[X] :=
    B6407MixedRegular.mapCPoly Polynomial.C
  change expand _ 2 local1=expand _ 2 (seed local0)
  have e : expand _ 2 local1=locContact (C x) (C y) factor' := local_expansion _ _ _
  have e0 : expand _ 2 local0=locContact x y factor := local_expansion _ _ _
  have eq : factor'=seed factor := h
  have M : seed (locContact x y factor)=locContact (C x) (C y) (seed factor) :=
    map_locContact Polynomial.C x y factor
  have inner : seed (expand _ 2 local0)=expand _ 2 (seed local0) :=
    Polynomial.map_expand
  exact e.trans ((congrArg (locContact (C x) (C y)) eq).trans
    (M.symm.trans ((congrArg seed e0.symm).trans inner)))

end Common

section Field
variable {L : Type*} [Field L] [CharP L 2]

private theorem locBi_order (p : BiPoly L) (m : ℕ)
    (low : OrdinaryOrder p m) : weighed (locBi 0 0 p) m := by
  have wtT : weighed (locT : LocalPoly L) 1 := by
    intro i j small
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i
    subst j
    simp [twCoeff,locT]
  have wtW : weighed (locW : LocalPoly L) 1 := by
    intro i j small
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i
    subst j
    simp [twCoeff,locW]
  have wtU : weighed (locW+locT*locR : LocalPoly L) 1 :=
    weighed_add wtW (by simpa using weighed_mul wtT (weighed_zero (locR:LocalPoly L)))
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine weighed_sum _ _ _ (fun j _ => ?_)
  rw [(p.coeff j).as_sum_range_C_mul_X_pow,map_mul]
  have e : locBi 0 0 (C (∑ i ∈ Finset.range ((p.coeff j).natDegree+1),
      C ((p.coeff j).coeff i)*X^i)) =
      ∑ i ∈ Finset.range ((p.coeff j).natDegree+1),
        locC ((p.coeff j).coeff i)*locT^i := by
    simp [locBi,locBase,locScalar,locC,map_sum,map_mul,map_pow]
  rw [e,Finset.sum_mul]
  refine weighed_sum _ _ _ (fun i _ => ?_)
  by_cases test : m ≤ i+j
  · have z := weighed_mul (weighed_zero (locC ((p.coeff j).coeff i)))
      (weighed_pow wtT i)
    have z' := weighed_mul z (weighed_pow wtU j)
    have h : locBi 0 0 (X^j : BiPoly L) = (locW+locT*locR)^j :=
      by simp [locBi,locC]
    rw [h]
    apply weighed_mono test
    simpa only [one_mul,zero_add] using z'
  · have zero : (p.coeff j).coeff i=0 := low i j (by omega)
    rw [zero]
    simp [locC,zero_mul,weighed,twCoeff]

/-- Ordinary coefficient vanishing on both shifted inputs upgrades the
native contact order. This detects the exact raw common multiplicity. -/
theorem native_order_converse (x y : L) {w W k : ℕ} (fc : KerDIdx w W 1→L)
    (f h : BiPoly L)
    (shape : (∑ e,cC (fc e)*kerDBasisPoly e.val)=(C f+C h*X : ContactPoly L))
    (fo : OrdinaryOrder (shiftBi x y f) (2*k+1))
    (ho : OrdinaryOrder (shiftBi x y h) (2*k+1)) :
    twOrdGE (∑ e,locC (fc e)*kerDLocalPoly x y e.val) (k+1) := by
  let A := ∑ e,locC (fc e)*kerDLocalPoly x y e.val
  have relation : expand (L[X][X]) 2 A=locBi x y f+locBi x y h*locR := by
    have e := local_expansion x y fc
    rw [shape,map_add,map_mul] at e
    simpa [A,locContact] using e
  have e : weighed (expand (L[X][X]) 2 A) (2*k+1) := by
    rw [relation,locBi_shift x y f,locBi_shift x y h]
    apply weighed_add (locBi_order _ _ fo)
    simpa using weighed_mul (locBi_order _ _ ho) (weighed_zero (locR:LocalPoly L))
  intro i j small
  have z := e (2*i) j (by omega)
  unfold twCoeff at z ⊢
  change ((expand (L[X][X]) 2 A).coeff (2*i)).coeff j=0 at z
  rw [coeff_expand_mul' (by decide : 0<2)] at z
  exact z

end Field
end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixExactOrder6407
