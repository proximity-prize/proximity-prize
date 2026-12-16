import ProximityPrize.SubmissionLower.Link24Graph

/-! Lower bounds in the same shifted Hilbert normalization as Proof04.
Each surviving coordinate contributes the reciprocal of its cost.
In particular the estimates apply before taking any geometric branch. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Size87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Link24
noncomputable section

open Part23 MvPolynomial
open Proof04 (up graphEq deg idx rowMap sat)
open Koala6978.Jet4.AlgGeo (cycleWeight liftRow totalDeriv)
open scoped Classical BigOperators

section Projection
variable {k R A:Type*} [Field k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]

theorem project_lower {V:Slices k R} {W:Slices k A} {I:Ideal R}
    (e:A →ₐ[k] R) (inj: ∀ x,e x ∈ I → x = 0)
    (fits: ∀ n,∀ x ∈ W.space n,e x ∈ V.space n)
    {d:ℕ} {t:ℝ} (h:Lower W ⊥ d t):Lower V I d t:=by
  obtain ⟨ht,c,hc⟩:=h
  refine ⟨ht,c,fun n => (hc n).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  apply Nat.cast_le.mpr
  let m:=n+c
  let j:= (Ideal.Quotient.mkₐ k I).comp e
  let l:W.space m →ₗ[k] imageSlice I (V.space m):=
    (j.toLinearMap.domRestrict (W.space m)).codRestrict (imageSlice I (V.space m)) fun x =>
      ⟨e x.val,fits m _ x.property,rfl⟩
  have hl:Function.Injective l:=by
    intro x y hxy
    have eq:Ideal.Quotient.mk I (e x.val) = Ideal.Quotient.mk I (e y.val):=
      congrArg Subtype.val hxy
    exact Subtype.ext (sub_eq_zero.mp (inj (x.val-y.val)
      (by rw [map_sub]; exact Ideal.Quotient.eq.mp eq)))
  exact (Submodule.finrank_map_le (Ideal.Quotient.mkₐ k (⊥ :Ideal A)).toLinearMap
    (W.space m)).trans (LinearMap.finrank_le_finrank_of_injective hl)

end Projection

section Coordinates
variable {k:Type*} [Field k] {s n:ℕ} {v:Caps s}

def front (W:Weights (n+1) s):Weights n s where
  wt i:=W.wt i ∘ Fin.castSucc
  total:=by
    obtain ⟨i,hi⟩:=W.total
    exact ⟨i,funext fun j => congrFun hi j.castSucc⟩

theorem front_box (W:Weights (n+1) s) {x:Jets k n} {a:Caps s}
    (hx:x ∈ (front W).box k a):up x ∈ W.box k a:=by
  apply W.mem_box.mpr
  intro i
  exact (Proof04.wt_up x (W.wt i)).le.trans (((front W).mem_box.mp hx) i)

private theorem free_base (k:Type*) [Field k] (W:Weights 0 s)
    (hv: ∀ i,0 < v i):Lower (W.along k v hv) ⊥ 0 1:=by
  refine ⟨by norm_num,0,fun n => ?_⟩
  let V:=W.box k ((n + 0) • v)
  have one: (1:Jets k 0) ∈ V:=by
    exact W.mem_box.mpr (fun i => by
      change weightedTotalDegree (W.wt i) (1:Jets k 0) ≤ _
      rw [← MvPolynomial.C_1,weightedTotalDegree_C]
      exact Nat.zero_le _)
  let y:imageSlice ⊥ V:= ⟨Ideal.Quotient.mk ⊥ 1,1,one,rfl⟩
  have hy:y ≠ 0:=by
    intro h
    have h' :Ideal.Quotient.mk (⊥ :Ideal (Jets k 0)) 1 = 0:=congrArg Subtype.val h
    exact one_ne_zero (Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp h'))
  letI:Nontrivial (imageSlice ⊥ V):= ⟨y,0,hy⟩
  have pos:0 < Module.finrank k (imageSlice ⊥ V):=Module.finrank_pos
  have dim:1 ≤ H (W.along k v hv) ⊥ (n+0):=pos
  rw [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,one_mul]
  exact_mod_cast dim

/-- A separate numerator and denominator for each coordinate avoids
rounding costs, even when a coordinate costs two units of index. -/
theorem coordinate_lower (k:Type*) [Field k] (W:Weights n s)
    (hv: ∀ j,0 < v j) (p q:Fin n → ℕ) (hp: ∀ i,0 < p i)
    (cost: ∀ i j,q i * W.wt j i ≤ p i * v j) :
    Lower (W.along k v hv) ⊥ n (∏ i,(q i:ℝ) / p i):=by
  induction n with
  | zero => simpa using free_base k W hv
  | succ n ih =>
    let i:=Fin.last n
    let x:Jets k (n+1):=MvPolynomial.X i
    let V:=W.along k v hv
    let E:Jets k n →ₐ[k] Jets k (n+1):=rename Fin.castSucc
    have inj (u:Jets k n) (hu:E u ∈ (⊥ :Ideal (Jets k (n+1))) ⊔ Ideal.span {x}) :
        u = 0:=by
      rw [bot_sup_eq] at hu
      by_contra he
      have hd:=weightedTotalDegree_le_of_dvd (Pi.single i 1:Fin (n+1) → ℕ)
        (Ideal.mem_span_singleton.mp hu) (Proof04.up_ne he)
      change weightedTotalDegree (Pi.single (Fin.last n) 1) (MvPolynomial.X (Fin.last n):Jets k (n+1)) ≤
        weightedTotalDegree (Pi.single (Fin.last n) 1) (up u) at hd
      rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,
        degreeOf_X_self,Proof04.deg_up] at hd
      omega
    have r:RegularMod (⊥ :Ideal (Jets k (n+1))) x:=
      RegularMod.of_prime (inferInstance: (⊥ :Ideal (Jets k (n+1))).IsPrime)
        (fun h => X_ne_zero i (Ideal.mem_bot.mp h))
    have bx:x ^ q i ∈ W.box k (p i • v):=by
      apply W.mem_box.mpr
      intro j
      have hx:weightedTotalDegree (W.wt j) x ≤ W.wt j i:=
        mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
          (X_mem_restrictWeightedDegree _ _ _ le_rfl)
      exact (weightedTotalDegree_pow_le _ _ _).trans
        ((Nat.mul_le_mul_left _ hx).trans (cost i j))
    have h:=ih (front W) (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      (fun j => hp j.castSucc) (fun j => cost j.castSucc)
    have cut:=project_lower (V:=V) (W:= (front W).along k v hv)
      E inj (fun _ _ h => front_box W h) h
    have step:=integrate_cut (F:=V) (r.pow (q i)) (hp i)
      (W.shift_box (v:=v) bx (p i) le_rfl) (power_lower r (q i) cut)
    rw [Fin.prod_univ_castSucc]
    simpa only [i,Function.comp_apply,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using step

/-- Restrict the graph filtration twice. Algebraic independence is used
only in the injection into the quotient by the original graph prime. -/
theorem graph_lower (W:Weights (n+2) s) (hv: ∀ j,0 < v j)
    {f a c:Jets k (n+1)} (hf:Prime f) (hc:c ∉ Ideal.span {f})
    (ht:0 < f.degreeOf (Fin.last n)) (p q:Fin n → ℕ) (hp: ∀ i,0 < p i)
    (cost: ∀ i j,q i * W.wt j i.castSucc.castSucc ≤ p i * v j) :
    Lower (W.along k v hv) (graph f a c) n (∏ i,(q i:ℝ) / p i):=by
  let e:Jets k n →ₐ[k] Jets k (n+2):=
    (rename (Fin.castSucc:Fin (n+1) → Fin (n+2))).comp
      (rename (Fin.castSucc:Fin n → Fin (n+1)))
  exact project_lower (W:= (front (front W)).along k v hv) (V:=W.along k v hv)
    (I:=graph f a c) e (free_coordinates (A:=a) hf hc ht)
    (fun _ _ h => front_box W (front_box (front W) h))
    (coordinate_lower k (front (front W)) hv p q hp cost)

end Coordinates

section Physical

open K1_13 (Row)
open Proof04 (K rowMap_lift flow_eq slope rest rowMap_prime slope_proper)

variable {n b j:ℕ}

def equations (F:Row n):=pairIdeal (rowMap (liftRow F)) (rowMap (totalDeriv F))
def component (F:Row (n+1)):=sat (rowMap (liftRow (slope F))) (equations F)

theorem component_eq (F:Row (n+1)) :
    component F = graph (rowMap F) (rowMap (rest F)) (rowMap (slope F)):=by
  rw [component,equations,rowMap_lift,rowMap_lift,flow_eq] <;> rfl

structure Regular (F:Row (n+1)):Prop where
  irr:Irreducible F
  top:0 < F.degreeOf (Fin.last n)
  small:F.degreeOf (Fin.last n) < K1.p
  arity:n+1 < K1.p

variable {F:Row (n+1)}

theorem Regular.proper (h:Regular F) :
    rowMap (slope F) ∉ Ideal.span {rowMap F}:=
  slope_proper h.irr h.top h.small h.arity

theorem Regular.minimal (h:Regular F) :
    (equations F).IsMinimalPrime (component F):=by
  rw [component_eq,equations,rowMap_lift,flow_eq]
  exact (graph_min _ (rowMap_prime h.irr h.top) h.proper).1

theorem Regular.opened (h:Regular F):rowMap (liftRow (slope F)) ∉ component F:=by
  rw [component_eq,rowMap_lift]
  exact (graph_min _ (rowMap_prime h.irr h.top) h.proper).2

theorem Regular.unique (h:Regular F) {P:Ideal (Jets K (n+2))}
    (hm: (equations F).IsMinimalPrime P) (hd:rowMap (liftRow (slope F)) ∉ P) :
    P = component F:=by
  rw [component_eq]
  rw [equations,rowMap_lift,flow_eq] at hm
  rw [rowMap_lift] at hd
  exact graph_unique (rowMap_prime h.irr h.top) h.proper hm hd

theorem Regular.height (h:Regular F): (component F).height = 2:=by
  have m:=h.minimal
  rw [equations,rowMap_lift,flow_eq] at m
  exact Proof04.pair_height (Proof04.up_prime (rowMap_prime h.irr h.top))
    (Proof04.proper_graph _ h.proper) m

theorem Regular.one (h:Regular F) :
    Part24.lengthAt (equations F) ⟨component F,h.minimal.isPrime⟩ = 1:=
  local_one h.minimal.isPrime h.opened rfl

theorem Regular.weight (h:Regular F):cycleWeight (equations F) (component F) = 1:=
  weight_at (m:=1) h.minimal.isPrime (by rw [Nat.cast_one]; exact h.one)

def plane (hb:0 < b) (hj:0 < j):=
  four.along K ![b,j] (by intro i; fin_cases i; exact hb; exact hj)

def term (F:Row (n+1)) (V:Slices K (Jets K (n+2))):ℝ:=
  (cycleWeight (equations F) (component F):ℝ) * delta V (component F) n

theorem Regular.term_eq (h:Regular F) (V:Slices K (Jets K (n+2))) :
    term F V = delta V (component F) n:=by
  rw [term,h.weight,Nat.cast_one,one_mul]

/-- The coordinates of costs 1/b and 1/min(b,j) remain independent. -/
theorem lower_four {f:Row 3} (h:Regular f) (hb:0 < b) (hj:0 < j) :
    Lower (plane hb hj) (component f) 2 ((b:ℝ) * (min b j:ℕ)):=by
  have hc: ∀ (i:Fin 2) (r:Fin 2),
      (![b,min b j]:Fin 2 → ℕ) i * four.wt r i.castSucc.castSucc ≤
        (![1,1]:Fin 2 → ℕ) i * (![b,j]:Caps 2) r:=by
    intro i r
    fin_cases i <;> fin_cases r <;> simp [four] <;> omega
  rw [component_eq]
  have hx:=graph_lower (n:=2) four (v:= ![b,j])
    (by intro i; fin_cases i; exact hb; exact hj)
    (a:=rowMap (rest f)) (rowMap_prime h.irr h.top) h.proper
    (by rw [Proof04.rowMap_deg]; exact h.top)
    ![1,1] ![b,min b j] (by intro i; fin_cases i <;> decide) hc
  simpa [Fin.prod_univ_two,plane] using hx

theorem upper_four {f:Row 3} (h:Regular f)
    (hb:0 < deg (rowMap f)) (hj:2 ≤ idx (rowMap f)) :
    let b:=deg (rowMap f)
    let j:=idx (rowMap f)
    Upper (plane hb (by omega:0 < j)) (equations f) 2
      (Proof04.pol4 ![b,j] ![b,j] ![b,j+1]):=by
  let b:=deg (rowMap f)
  let j:=idx (rowMap f)
  have fit:rowMap (totalDeriv f) ∈ four.box K ![b,j+1]:=by
    apply four.mem_box.mpr
    intro i
    fin_cases i
    · exact Proof04.flow_bound 1 b 0 (by simp) (fun _ => hb) f
        (Proof04.rowMap_wt f 1).symm.le
    · exact Proof04.flow_bound Fin.val j 1 (fun _ => le_rfl)
        (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) f (Proof04.rowMap_wt f _).symm.le
  have proper:rowMap (totalDeriv f) ∉ Ideal.span {up (rowMap f)}:=by
    rw [flow_eq]
    exact Proof04.proper_graph _ h.proper
  have hv: ∀ i,0 < (![b,j]:Caps 2) i:=by
    intro i
    fin_cases i
    · exact hb
    · exact lt_of_lt_of_le (by decide:0 < 2) hj
  have hU:=Proof04.four_upper hv (Proof04.up_prime (rowMap_prime h.irr h.top)) proper fit
  have he:deg (up (rowMap f)) = b:=Proof04.wt_up _ _
  have hi:idx (up (rowMap f)) = j:=Proof04.wt_up _ _
  rw [he,hi,← rowMap_lift] at hU
  exact hU

theorem regular_four {f:Row 3} (h:Regular f)
    (hb:0 < deg (rowMap f)) (hj:2 ≤ idx (rowMap f)) :
    let b:=deg (rowMap f)
    let j:=idx (rowMap f)
    let v:=plane hb (by omega:0 < j)
    (b:ℝ) * (min b j:ℕ) ≤ term f v ∧
      term f v ≤ Proof04.pol4 ![b,j] ![b,j] ![b,j+1]:=by
  have hu:= (upper_four h hb hj).of_le h.minimal.le
  dsimp only
  rw [h.term_eq]
  exact ⟨hu.at_delta _ (lower_four h hb (by omega)),hu.delta_le⟩

/-- The third coordinate can cost two units of index. Keep that
denominator even when the index cap is one. -/
def floor5 (b j:ℕ):ℝ:=
  ((b-1:ℕ):ℝ) * (min (b-1) (j-2):ℕ) * ((min (2*(b-1)) (j-2):ℕ) / (2:ℝ))

theorem lower_five {f:Row 4} (h:Regular f) (hb:2 ≤ b) (hj:3 ≤ j) :
    Lower (Proof04.chartSlices K hb hj) (component f) 3 (floor5 b j):=by
  let p:Fin 3 → ℕ:= ![1,1,2]
  let q:Fin 3 → ℕ:= ![b-1,min (b-1) (j-2),min (2*(b-1)) (j-2)]
  have cost: ∀ (i:Fin 3) (r:Fin 3),
      q i * five.wt r i.castSucc.castSucc ≤ p i * graphDirection b j r:=by
    intro i r
    fin_cases i <;> fin_cases r <;>
      norm_num [p,q,five,graphDirection,Pi.single_apply] <;> omega
  rw [component_eq]
  have hx:=graph_lower (n:=3) five (graphDirection_pos hb hj)
    (a:=rowMap (rest f)) (rowMap_prime h.irr h.top) h.proper
    (by rw [Proof04.rowMap_deg]; exact h.top)
    p q (by intro i; fin_cases i <;> decide) cost
  simpa [floor5,Proof04.chartSlices,Fin.prod_univ_three,p,q,div_eq_mul_inv,mul_assoc] using hx

theorem regular_five {f:Row 4} (h:Regular f)
    (hb:2 ≤ deg (rowMap f)) (hj:3 ≤ idx (rowMap f)) :
    let b:=deg (rowMap f)
    let j:=idx (rowMap f)
    let v:=Proof04.chartSlices K hb hj
    floor5 b j ≤ term f v ∧ term f v ≤ Proof04.«Z» b j:=by
  have hu:Upper (Proof04.chartSlices K hb hj) (component f) 3
      (Proof04.«Z» (deg (rowMap f)) (idx (rowMap f))):=by
    rw [component_eq]
    exact (Proof04.graph_pair (rowMap_prime h.irr h.top) h.proper hb hj
      (Proof04.flow_five (by omega) hj)).2
  dsimp only
  rw [h.term_eq]
  exact ⟨hu.at_delta _ (lower_five h hb hj),hu.delta_le⟩

end Physical


end
end Koala6979.Link24
