import ProximityPrize.SubmissionLower.Proof04
import ProximityPrize.SubmissionLower.LocalRingGlue
import ProximityPrize.SubmissionLower.Port79_24
import Mathlib.Tactic.LinearCombination

section Pack
/-! A linear graph on the separant open. Clearing the last variable
works before passing to the coefficient field. The localization formula
also applies after adding further equations to the original pair. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Graph87 : ContactRegime87 := ⟨0⟩

namespace Koala6979.Link24
noncomputable section

open Part23 MvPolynomial
open Proof04 (up graphEq sat sat_le le_sat mem_sat)
open Koala6978.Jet4.AlgGeo (cycleLength cycleLength_self cycleWeight)
open scoped Classical ENat

section Clearing
variable {R:Type*} [CommRing R] {n:ℕ}

abbrev inc:MvPolynomial (Fin n) R →+* MvPolynomial (Fin (n+1)) R:=
  (rename Fin.castSucc).toRingHom

/-- Polynomial division with no inversion. In particular, if the
input is physical then the three outputs are physical too. -/
theorem clear_last (a c:MvPolynomial (Fin n) R)
    (x:MvPolynomial (Fin (n+1)) R) :
    ∃ (m:ℕ) (u:MvPolynomial (Fin n) R) (z:MvPolynomial (Fin (n+1)) R),
      inc c ^ m * x = inc u + (inc a + inc c * MvPolynomial.X (Fin.last n)) * z:=by
  induction x using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,C r,0,?_⟩
    simp [inc]
  | add x y hx hy =>
    obtain ⟨i,u,z,hu⟩:=hx
    obtain ⟨j,v,w,hv⟩:=hy
    refine ⟨i+j,c^j*u+c^i*v,inc c^j*z+inc c^i*w,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,pow_add]
    linear_combination inc c ^ j * hu + inc c ^ i * hv
  | mul_X x i hx =>
    obtain ⟨m,u,z,he⟩:=hx
    induction i using Fin.lastCases
    · refine ⟨m+1,-(a*u),inc c*z*MvPolynomial.X (Fin.last n)+inc u,?_⟩
      rw [map_neg,map_mul,pow_succ]
      linear_combination inc c * MvPolynomial.X (Fin.last n) * he
    · rename_i j
      refine ⟨m,u*MvPolynomial.X j,z*MvPolynomial.X j.castSucc,?_⟩
      rw [map_mul,show inc (MvPolynomial.X j:MvPolynomial (Fin n) R) = MvPolynomial.X j.castSucc from
        rename_X _ _,← mul_assoc,he]
      ring

end Clearing

section Graph
variable {k:Type*} [Field k] {n:ℕ} {f a c:Jets k n}

def graph (f a c:Jets k n):=sat (up c) (pairIdeal (up f) (graphEq a c))

/-- The substituted quotient determines the entire saturated ideal.
The reverse inclusion uses only polynomial division and contraction. -/
theorem graph_spec (a:Jets k n) (hf:Prime f) (hc:c ∉ Ideal.span {f}) :
    (graph f a c).IsPrime ∧ ∀ u:Jets k n,up u ∈ graph f a c ↔ u ∈ Ideal.span {f}:=by
  let L:=Localization.Away c
  let j:=algebraMap (Jets k n) L
  let z:L:= -(j a) * IsLocalization.Away.invSelf c
  let e:Jets k (n+1) →+* L:=
    eval₂Hom (j.comp C) (Fin.lastCases z (fun i => j (MvPolynomial.X i)))
  have eu (u:Jets k n):e (up u) = j u:=by
    have he:e.comp up = j:=by
      apply MvPolynomial.ringHom_ext
      · intro t
        simp [e,up]
      · intro i
        simp [e,up]
    exact RingHom.congr_fun he u
  have ex:e (MvPolynomial.X (Fin.last n)) = z:=by
    dsimp only [e]
    rw [eval₂Hom_X',Fin.lastCases_last]
  have eg:e (graphEq a c) = 0:=by
    have hj:j c * IsLocalization.Away.invSelf c = 1:=
      IsLocalization.Away.mul_invSelf c
    rw [graphEq,map_add,map_mul,eu,eu,ex]
    dsimp only [z]
    rw [mul_left_comm (j c),hj,mul_one,add_neg_cancel]
  have hp:= (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let T:= (Ideal.span {f}).map j
  let P:=T.comap e
  have prime:P.IsPrime:= (Proof04.prime_away hp hc).comap e
  have base (u:Jets k n):up u ∈ P ↔ u ∈ Ideal.span {f}:=by
    change e (up u) ∈ T ↔ _
    rw [eu]
    exact ⟨fun h => sat_le hp hc (le_refl (Ideal.span {f})) h,Ideal.mem_map_of_mem j⟩
  let I:=pairIdeal (up f) (graphEq a c)
  have eq:graph f a c = P:=by
    have hg:graphEq a c ∈ P:=show e (graphEq a c) ∈ T from eg.symm ▸ T.zero_mem
    refine le_antisymm (sat_le prime (mt (base c).mp hc) (sup_le
      ((Ideal.span_singleton_le_iff_mem _).mpr ((base f).mpr (Ideal.mem_span_singleton_self _)))
      ((Ideal.span_singleton_le_iff_mem _).mpr hg))) ?_
    intro x hx
    obtain ⟨m,u,w,hw⟩:=clear_last a c x
    change up c ^ m * x = up u + graphEq a c * w at hw
    have hu:up u ∈ P:= (P.add_mem_iff_left (P.mul_mem_right w hg)).mp
      (by rw [← hw]; exact P.mul_mem_left _ hx)
    have hd:=Ideal.mem_span_singleton.mp ((base u).mp hu)
    have h₁:up u ∈ I:=Ideal.mem_sup_left
      (Ideal.mem_span_singleton.mpr (map_dvd up hd))
    refine mem_sat.mpr ⟨m,?_⟩
    rw [hw]
    exact I.add_mem h₁ (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
  rw [eq]
  exact ⟨prime,base⟩

theorem graph_min (a:Jets k n) (hf:Prime f) (hc:c ∉ Ideal.span {f}) :
    (pairIdeal (up f) (graphEq a c)).IsMinimalPrime (graph f a c) ∧
      up c ∉ graph f a c:=by
  obtain ⟨hp,base⟩:=graph_spec a hf hc
  have hd:=mt (base c).mp hc
  exact ⟨(Proof04.minimal_sat hd).mp ⟨⟨hp,le_rfl⟩,fun _ h _ => h.2⟩,hd⟩

theorem graph_unique {P:Ideal (Jets k (n+1))}
    (hf:Prime f) (hc:c ∉ Ideal.span {f})
    (h: (pairIdeal (up f) (graphEq a c)).IsMinimalPrime P) (hd:up c ∉ P) :
    P = graph f a c:=by
  have sub:graph f a c ≤ P:=sat_le h.isPrime hd h.le
  exact le_antisymm (h.2 ⟨(graph_spec a hf hc).1,le_sat _ _⟩ sub) sub

/-- No relation in the first n jets survives on a graph of a row
depending on jet n. This statement is over the full coefficient field. -/
theorem free_coordinates {F A D:Jets k (n+1)} (hf:Prime F)
    (hd:D ∉ Ideal.span {F}) (ht:0 < F.degreeOf (Fin.last n))
    (u:Jets k n) (hu:up (up u) ∈ graph F A D):u = 0:=by
  by_contra ne
  have h:=weightedTotalDegree_le_of_dvd (Pi.single (Fin.last n) 1:Fin (n+1) → ℕ)
    (Ideal.mem_span_singleton.mp (((graph_spec A hf hd).2 _).mp hu)) (Proof04.up_ne ne)
  rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,Proof04.deg_up] at h
  exact ht.not_ge h

end Graph

section Length
variable {R:Type*} [CommRing R] {I P B:Ideal R} {d:R}

/-- On this open one may replace the parent by its saturation even
when the new cut has embedded or extraneous components. -/
theorem local_sup (hb:B.IsPrime) (hd:d ∉ B) (I J:Ideal R) :
    Part24.lengthAt (I ⊔ J) ⟨B,hb⟩ = Part24.lengthAt (sat d I ⊔ J) ⟨B,hb⟩:=by
  letI:=hb
  let L:=Localization.AtPrime B
  let j:=algebraMap R L
  have eq:I.map j = (sat d I).map j:=by
    refine le_antisymm (Ideal.map_mono (le_sat _ _)) (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    obtain ⟨m,hm⟩:=mem_sat.mp hx
    have h:=Ideal.mem_map_of_mem j hm
    rw [map_mul,map_pow] at h
    exact ((I.map j).unit_mul_mem_iff_mem
      (((IsLocalization.AtPrime.isUnit_to_map_iff L B d).mpr hd).pow m)).mp h
  change Module.length L (L ⧸ (I ⊔ J).map j) =
    Module.length L (L ⧸ (sat d I ⊔ J).map j)
  rw [Ideal.map_sup,Ideal.map_sup,eq]

theorem local_one (hp:P.IsPrime) (hd:d ∉ P) (he:sat d I = P) :
    Part24.lengthAt I ⟨P,hp⟩ = 1:=by
  have h:=local_sup hp hd I ⊥
  rw [sup_bot_eq,sup_bot_eq,he] at h
  exact h.trans (@cycleLength_self _ _ P hp)

theorem weight_at (hp:P.IsPrime) {m:ℕ}
    (h:Part24.lengthAt I ⟨P,hp⟩ = (m:ℕ∞)):cycleWeight I P = m:=by
  rw [cycleWeight,dif_pos hp]
  change (Part24.lengthAt I ⟨P,hp⟩).toNat = m
  rw [h,ENat.toNat_natCast]

theorem local_power {g:R} (hp:P.IsPrime) (hb:B.IsPrime) (hd:d ∉ B)
    (he:sat d I = P) (hg:g ∉ P) (h:Part24.lengthAt (Part24.cut P g) ⟨B,hb⟩ = 1)
    (m:ℕ) :
    Part24.lengthAt (Part24.cut I (g^m)) ⟨B,hb⟩ = (m:ℕ∞) ∧
    cycleWeight (Part24.cut I (g^m)) B = m:=by
  have e:=local_sup hb hd I (Ideal.span {g^m})
  rw [he] at e
  have ord:Part24.lengthAt (Part24.cut I (g^m)) ⟨B,hb⟩ = (m:ℕ∞):=by
    refine e.trans ?_
    change Part24.lengthAt (Part24.cut P (g^m)) ⟨B,hb⟩ = _
    rw [Part24.length_cut_pow (Part24.regular_of_proper hp hg),h,mul_one]
  exact ⟨ord,weight_at hb ord⟩

end Length


end
end Koala6979.Link24
end Pack

section Pack
/-! Lower bounds in the same shifted Hilbert normalization as Proof04.
Each surviving coordinate contributes the reciprocal of its cost.
In particular the estimates apply before taking any geometric branch. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Size87 : ContactRegime87 := ⟨0⟩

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
end Pack

section Pack
/-! The regular three-jet factor gives one four-jet surface. A single
rational regular mark makes its scalar extension prime. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Regular87 : ContactRegime87 := ⟨0⟩

namespace Koala6979.Link24
noncomputable section

open MvPolynomial
open K1_13 (Row Geom atJet)
open K1_13_6 (GeoField GeoJets separant toGeneric markIdeal partialFlow
  flowNumerator Invariant)
open Part26 (NativeJets nativeMark extendJets tangent)
open Proof04 (rowMap rowMap_lift rowMap_prime up rest slope)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv coeffDerivRow atJet_liftRow
  totalDeriv_atJet_eq_zero)
open scoped ENat Classical

variable {F:Row 3} {S:Polynomial Geom} {P:Ideal NativeJets}

abbrev row₀ (F:Row 3):=rowMap (liftRow F)
abbrev row₁ (F:Row 3):=rowMap (totalDeriv F)
abbrev pivot (F:Row 3):=rowMap (liftRow (slope F))
def surface (F:Row 3):= (component F).map extendJets

theorem eval_row (R:Row 4) (S:Polynomial Geom) :
    rowMap R ∈ nativeMark S ↔ atJet R S = 0:=by
  let j:=Koala6978.Jet4.polyToGeneric
  have he:MvPolynomial.eval (Part26.nativePoint S) (rowMap R) = j (atJet R S):=by
    rw [Proof04.rowMap,MvPolynomial.eval_map]
    change MvPolynomial.eval₂ j (⇑j ∘ K1_13.jet S) R = _
    rw [← MvPolynomial.eval₂_comp] <;> rfl
  rw [Part26.nativeMark,RingHom.mem_ker,he]
  exact map_eq_zero_iff _ Koala6978.Jet4.polyToGeneric_injective

theorem row_deriv (R:Row 4) (i:Fin 4) :
    pderiv i (rowMap R) = rowMap (pderiv i R):=by
  rw [Proof04.rowMap,pderiv_map]

theorem no_last (x:Row 3):separant (liftRow x) = 0:=by
  apply pderiv_eq_zero_of_notMem_vars
  intro hi
  obtain ⟨i,_,he⟩:=MvPolynomial.mem_vars_rename Fin.castSucc x hi
  exact Fin.castSucc_ne_last i he

theorem linear_form (F:Row 3) :
    totalDeriv F = liftRow (rest F) + liftRow (slope F) * MvPolynomial.X 3:=by
  have inj:Function.Injective (rowMap (n:=4)):=
    MvPolynomial.map_injective _ Koala6978.Jet4.polyToGeneric_injective
  apply inj
  rw [Proof04.flow_eq,map_add,map_mul,rowMap_lift,rowMap_lift]
  exact congrArg (fun t => up (rowMap (rest F)) + up (rowMap (slope F)) * t)
    (MvPolynomial.map_X _ _).symm

theorem sep_flow (F:Row 3):separant (totalDeriv F) = liftRow (slope F):=by
  rw [linear_form,separant,map_add,pderiv_mul,pderiv_X_self,
    show pderiv 3 (liftRow (rest F)) = 0 from no_last _,
    show pderiv 3 (liftRow (slope F)) = 0 from no_last _]
  ring

theorem pivot_eq (F:Row 3):pderiv 3 (row₁ F) = pivot F:=by
  rw [row₁,row_deriv]
  exact congrArg rowMap (sep_flow F)

theorem slope_at (F:Row 3) (S:Polynomial Geom) :
    atJet (slope F) S ≠ 0 ↔ atJet (pderiv 2 F) S ≠ 0:=by
  have hn: ((3:ℕ):Polynomial Geom) ≠ 0:=by
    letI:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
    letI:CharP (Polynomial Geom) K1.p:=
      charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
    intro h
    exact (by decide: ¬ K1.p ∣ 3) ((CharP.cast_eq_zero_iff _ K1.p 3).mp h)
  change atJet (C ((3:ℕ):Polynomial Geom) * pderiv 2 F) S ≠ 0 ↔ _
  unfold atJet
  rw [map_mul,eval_C]
  exact ⟨fun h e => h (by rw [e,mul_zero]),fun h => mul_ne_zero hn h⟩

theorem regular_at (F:Row 3) (S:Polynomial Geom) :
    atJet (separant (totalDeriv F)) S ≠ 0 ↔ atJet (pderiv 2 F) S ≠ 0:=by
  rw [sep_flow,atJet_liftRow,slope_at]

theorem pivot_at (F:Row 3) (S:Polynomial Geom) :
    pivot F ∉ nativeMark S ↔ atJet (pderiv 2 F) S ≠ 0:=by
  rw [pivot,eval_row,atJet_liftRow]
  exact slope_at F S

theorem incidence (hf:atJet F S = 0) (hd:atJet (pderiv 2 F) S ≠ 0) :
    component F ≤ nativeMark S:=by
  change Proof04.sat (pivot F) (equations F) ≤ _
  apply Proof04.sat_le (Part26.nativeMark_maximal S).isPrime ((pivot_at F S).mpr hd)
  rw [equations,Part23.pairIdeal,sup_le_iff,Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem,eval_row,eval_row,atJet_liftRow]
  exact ⟨hf,totalDeriv_atJet_eq_zero hf⟩

theorem transverse (hd:atJet (pderiv 2 F) S ≠ 0) :
    tangent (row₁ F) 2 (row₀ F) ∉ nativeMark S:=by
  have dz:pderiv 3 (row₀ F) = 0:=by
    rw [row₀,row_deriv,show pderiv 3 (liftRow F) = 0 from no_last _,map_zero]
  have dy:pderiv 2 (row₀ F) = rowMap (liftRow (pderiv 2 F)):=by
    rw [row₀,row_deriv]
    exact congrArg rowMap (pderiv_rename (Fin.castSucc_injective 3) (2:Fin 3) F)
  rw [Part26.tangent_apply,dz,mul_zero,sub_zero,pivot_eq,dy]
  apply (Part26.nativeMark_maximal S).isPrime.mul_notMem ((pivot_at F S).mpr hd)
  rw [eval_row,atJet_liftRow]
  exact hd

/-- An extension component under a rational mark contracts to the
original prime. A finite geometric length and flatness suffice. -/
theorem lift_at (hp:P.IsPrime) (hi:P ≤ nativeMark S) :
    ∃ «Z» :Ideal GeoJets,«Z».IsPrime ∧ «Z».comap extendJets = P ∧ «Z» ≤ markIdeal S:=by
  letI: (markIdeal S).IsPrime:=RingHom.ker_isPrime _
  have sub:P.map extendJets ≤ markIdeal S:=by
    rw [Ideal.map_le_iff_le_comap,Part26.mark_comap]
    exact hi
  obtain ⟨«Z»,hz,le⟩:=Ideal.exists_minimalPrimes_le sub
  have ho:P ≤ «Z».comap extendJets:=Ideal.map_le_iff_le_comap.mp hz.le
  have hfin:= (Part23.prime_filtration
    (Part23.four.along GeoField _ (Proof04.direct_pos (by decide:0 < 1) 1))
    (P.map extendJets) ∅ (by simp)).1 «Z» hz
  have ha:=hz.isPrime.comap extendJets
  have hl:=Join14.native_length_le P ha hz.isPrime rfl
  have hm:=Join14.minimal_of_finite ha ho (ne_of_lt (hl.trans_lt (lt_top_iff_ne_top.mpr hfin)))
  exact ⟨«Z»,hz.isPrime,le_antisymm (hm.2 ⟨hp,le_rfl⟩ ho) ho,le⟩

theorem Regular.coprime (h:Regular F):IsRelPrime (row₁ F) (row₀ F):=by
  have prime:Prime (row₀ F):=by
    rw [row₀,rowMap_lift]
    exact Proof04.up_prime (rowMap_prime h.irr h.top)
  apply IsRelPrime.symm
  apply prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rw [← Ideal.mem_span_singleton,row₀,row₁,rowMap_lift,Proof04.flow_eq]
  exact Proof04.proper_graph _ h.proper

/-- One regular incidence rules out a second branch, without choosing
an irreducible factor of the differentiated row. -/
theorem Regular.nonsplit (h:Regular F) (hf:atJet F S = 0)
    (hd:atJet (pderiv 2 F) S ≠ 0): (surface F).IsPrime:=by
  have hi:=incidence hf hd
  have hm: (Ideal.span {row₁ F,row₀ F}).IsMinimalPrime (component F):=by
    rw [Set.pair_comm,← Part23.pairIdeal_eq]
    exact h.minimal
  obtain ⟨«Z»,hz,over,_⟩:=lift_at hm.isPrime hi
  have hs:pderiv 3 (row₁ F) ∉ nativeMark S:=by rw [pivot_eq,pivot_at]; exact hd
  have ha:=transverse hd
  have n:Part26.pairLength (component F) hm.isPrime (row₁ F) (row₀ F) =
      ((1:ℕ):ℕ∞):=by
    change Part24.lengthAt (Ideal.span {row₁ F,row₀ F}) ⟨component F,h.minimal.isPrime⟩ = _
    rw [Set.pair_comm,← Part23.pairIdeal_eq,Nat.cast_one]
    exact h.one
  have hg:row₁ F ∈ component F:=hm.le (Ideal.subset_span (by simp))
  have hq:row₀ F ∈ component F:=hm.le (Ideal.subset_span (by simp))
  rcases Part26.assigned_dichotomy hm h.coprime (fun t => hs (hi t)) n (by decide) 2
      ⟨_,hq,fun t => ha (hi t)⟩ hz over with he | cut
  · rw [surface,he]
    exact hz
  have hsep:pderiv 3 (extendJets (row₁ F)) ∉ markIdeal S:=
    Join14.regular_row ((regular_at F S).mpr hd)
  have bad:= (Join14.cut_at_mark cut over hg hi hsep).1
  rw [Part26.contact,pow_one,sup_eq_left.mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr (hi hg))] at bad
  exact (ha bad).elim

theorem over (F:Row 3): (surface F).comap extendJets = component F:=
  le_antisymm (fun _ hx => Part25.mem_of_base_mem (I:=component F) hx) Ideal.le_comap_map

theorem surface_row (F:Row 3) (x:Row 4):toGeneric x ∈ surface F ↔ rowMap x ∈ component F:=by
  rw [← Join14.extend_row,← Ideal.mem_comap,over] <;> rfl

theorem Regular.assigned (h:Regular F) (hf:atJet F S = 0)
    (hd:atJet (pderiv 2 F) S ≠ 0):Part25.Assigned (component F) S:=
  ⟨surface F,h.nonsplit hf hd,over F,Part26.branch_through_mark
    ((over F).trans_le (incidence hf hd))⟩


end
end Koala6979.Link24
end Pack

section Pack
/-! Differentiation of the physical graph and its simple sections.
All differentiation takes place before extending the coefficients. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Curve87 : ContactRegime87 := ⟨0⟩

namespace Koala6979.Link24
noncomputable section

open MvPolynomial
open K1_13 (Row Geom taylorLength)
open K1_13_6 (GeoJets toGeneric separant coefficientDerivative partialFlow
  flowNumerator Invariant jetNumerator membershipTest nextTest divisorIdeal cycleLength)
open Part26 (NativeJets extendJets)
open Proof04 (up rowMap rowMap_lift rowMap_prime slope rest)
open Koala6978.Jet4.AlgGeo (liftRow totalDeriv coeffDerivRow coeffDerivRow_C
  coeffDerivRow_add coeffDerivRow_mul coeffDerivRow_X cycleWeight cycleLength_pos)
open scoped ENat Classical

variable {F:Row 3} {g:Row 4} {P:Ideal NativeJets} {«Z» W:Ideal GeoJets}

section Flow

private theorem coeff_lift (x:Row 3) :
    coefficientDerivative (liftRow x) = liftRow (coeffDerivRow x):=by
  change coeffDerivRow (liftRow x) = _
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [coeffDerivRow_C,show liftRow (C c:Row 3) = C c from rename_C _ _,coeffDerivRow_C]
    exact (rename_C _ _).symm
  | add x y hx hy => rw [map_add,coeffDerivRow_add,hx,hy,coeffDerivRow_add,map_add]
  | mul_X x i hx =>
    have he:liftRow (MvPolynomial.X i:Row 3) = MvPolynomial.X i.castSucc:=rename_X _ _
    rw [map_mul,coeffDerivRow_mul,hx,coeffDerivRow_mul,he,coeffDerivRow_X,coeffDerivRow_X,
      mul_zero,add_zero,mul_zero,add_zero,map_mul,he]

theorem flow_lift (x:Row 3):partialFlow (liftRow x) = totalDeriv x:=by
  rw [partialFlow,totalDeriv,coeff_lift]
  refine congrArg (fun z:Row 4 => liftRow (coeffDerivRow x) + z) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have he:pderiv i.castSucc (liftRow x) = liftRow (pderiv i x):=
    pderiv_rename (Fin.castSucc_injective 3) i x
  rw [he,Polynomial.C_eq_natCast,mul_right_comm]


private theorem flow_add (g x y:Row 4) :
    flowNumerator g (x+y) = flowNumerator g x + flowNumerator g y:=by
  have h:coefficientDerivative (x+y) = coefficientDerivative x + coefficientDerivative y:=
    coeffDerivRow_add _ _
  simp only [flowNumerator,partialFlow,separant,h,map_add,mul_add,Finset.sum_add_distrib]
  ring

private theorem flow_mul (g x y:Row 4) :
    flowNumerator g (x*y) = flowNumerator g x*y + x*flowNumerator g y:=by
  have h:coefficientDerivative (x*y) =
      coefficientDerivative x*y + x*coefficientDerivative y:=coeffDerivRow_mul _ _
  have hf:partialFlow (x*y) = partialFlow x*y + x*partialFlow y:=by
    unfold partialFlow
    rw [h,add_mul,mul_add x,
      add_add_add_comm (coefficientDerivative x*y),Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_mul]
    ring
  simp only [flowNumerator,hf,separant,pderiv_mul]
  ring

theorem Regular.relation (h:Regular F) (x:Row 4) (hx:rowMap x ∈ component F) :
    ∃ (m:ℕ) (u v:Row 4),liftRow (slope F) ^ m * x =
      liftRow F * u + totalDeriv F * v:=by
  obtain ⟨m,y,v,hy⟩:=clear_last (rest F) (slope F) x
  change liftRow (slope F) ^ m * x =
    liftRow y + (liftRow (rest F) + liftRow (slope F)*MvPolynomial.X 3) * v at hy
  rw [← linear_form] at hy
  have hv:rowMap (totalDeriv F) ∈ component F:=
    h.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have rel:=congrArg rowMap hy
  rw [map_mul,map_add,map_mul] at rel
  have hy' :rowMap (liftRow y) ∈ component F:=
    ((component F).add_mem_iff_left ((component F).mul_mem_right _ hv)).mp
      (by rw [← rel]; exact (component F).mul_mem_left _ hx)
  rw [rowMap_lift,component_eq] at hy'
  have hd:= ((graph_spec (rowMap (rest F)) (rowMap_prime h.irr h.top) h.proper).2 _).mp hy'
  obtain ⟨u,hu⟩:= (Proof04.rowMap_mem h.irr h.top y).mp hd
  refine ⟨m,liftRow u,v,?_⟩
  rw [hy,hu,map_mul]

theorem Regular.invariant (h:Regular F) :
    Invariant (totalDeriv F) (surface F):=by
  intro x hx
  obtain ⟨m,u,v,he⟩:=h.relation x ((surface_row F x).mp hx)
  let T:= (component F).comap rowMap
  have hp:T.IsPrime:=h.minimal.isPrime.comap rowMap
  have hz:liftRow (slope F) ∉ T:=h.opened
  have fx:x ∈ T:= (surface_row F x).mp hx
  have h₀:liftRow F ∈ T:=by
    change row₀ F ∈ component F
    exact h.minimal.le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have h₁:totalDeriv F ∈ T:=by
    change row₁ F ∈ component F
    exact h.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have d₀:flowNumerator (totalDeriv F) (liftRow F) ∈ T:=by
    rw [flowNumerator,flow_lift,no_last,mul_zero,sub_zero]
    exact T.mul_mem_left _ h₁
  have d₁:flowNumerator (totalDeriv F) (totalDeriv F) ∈ T:=by
    rw [flowNumerator,mul_comm,sub_self]
    exact T.zero_mem
  have e:flowNumerator (totalDeriv F) (liftRow (slope F)^m * x) ∈ T:=by
    rw [he,flow_add,flow_mul,flow_mul _ (totalDeriv F)]
    exact T.add_mem (T.add_mem (T.mul_mem_right _ d₀) (T.mul_mem_right _ h₀))
      (T.add_mem (T.mul_mem_right _ d₁) (T.mul_mem_right _ h₁))
  rw [flow_mul] at e
  apply (surface_row F _).mpr
  exact (hp.mem_or_mem ((T.add_mem_iff_right (T.mul_mem_left _ fx)).mp e)).resolve_left
    (fun hm => hz (hp.mem_of_pow_mem m hm))

theorem Regular.regular (h:Regular F):toGeneric (separant (totalDeriv F)) ∉ surface F:=by
  rw [surface_row,sep_flow]
  exact h.opened

end Flow

section Simple

def test (g:Row 4):=rowMap (membershipTest g)
def sectionOf (P:Ideal NativeJets) (g:Row 4):=Part24.cut P (test g)

/-- The four fields of the simple-curve case, so the local calculation
also works with the rank-only extraction of Fast053. -/
structure SimpleSection (g:Row 4) («Z» W:Ideal GeoJets):Prop where
  proper:toGeneric (membershipTest g) ∉ «Z»
  minimal: (divisorIdeal «Z» (membershipTest g)).IsMinimalPrime W
  one:cycleLength (divisorIdeal «Z» (membershipTest g)) W minimal.isPrime = 1
  next:toGeneric (nextTest g) ∈ W

/-- Data for the continued-curve branch. No separant condition on
the child, or simple-fibre condition on its contraction, is needed. -/
structure SimpleData (P:Ideal NativeJets) (g:Row 4) (W:Ideal GeoJets):Prop where
  prime:W.IsPrime
  proper:test g ∉ P
  minimal: (sectionOf P g).IsMinimalPrime (W.comap extendJets)
  length:Join14.lengthAt (sectionOf P g) (W.comap extendJets) minimal.isPrime = 1
  fibre:cycleLength ((W.comap extendJets).map extendJets) W prime = 1
  regular:toGeneric (separant g) ∉ W
  invariant:Invariant g W
  continued: ∀ k:ℕ,rowMap (jetNumerator g (taylorLength+k)) ∈ W.comap extendJets

theorem simple_data (eq:P.map extendJets = «Z») (hz: «Z».IsPrime)
    (hs:toGeneric (separant g) ∉ «Z») (st:Invariant g «Z») (cut:SimpleSection g «Z» W) :
    SimpleData P g W:=by
  letI hw:=cut.minimal.isPrime
  obtain ⟨pr,m,l,_⟩:=Join14.row_simple_cut (Q:=membershipTest g) (E:=nextTest g)
    eq cut.proper cut.minimal cut.one cut.next
  obtain ⟨reg,inv⟩:=Join14.simple_curve_invariant taylorLength (by decide)
    eq hz hs st cut.minimal cut.one cut.next
  refine ⟨hw,pr,m,l,?_,reg,inv,?_⟩
  · refine le_antisymm ?_ (cycleLength_pos Ideal.map_comap_le)
    let L:=Localization.AtPrime W
    have le:divisorIdeal «Z» (membershipTest g) ≤ (W.comap extendJets).map extendJets:=by
      have e: (sectionOf P g).map extendJets = divisorIdeal «Z» (membershipTest g):=by
        change (P ⊔ Ideal.span {Part25.nativeRow (membershipTest g)}).map extendJets = _
        rw [Ideal.map_sup,eq,Ideal.map_span,Set.image_singleton,Join14.extend_row] <;> rfl
      rw [← e]
      exact Ideal.map_mono m.le
    let j:=algebraMap GeoJets L
    have hl: (divisorIdeal «Z» (membershipTest g)).map j ≤
        ((W.comap extendJets).map extendJets).map j:=Ideal.map_mono le
    exact (Module.length_le_of_surjective (Submodule.factor hl)
      (Submodule.factor_surjective hl)).trans_eq cut.one
  · intro k
    change extendJets (Part25.nativeRow (jetNumerator g (taylorLength+k))) ∈ W
    rw [Join14.extend_row]
    let T:=W.comap (MvPolynomial.map K1_13_6.genericCoeffs)
    change jetNumerator g (taylorLength+k) ∈ T
    induction k with
    | zero => exact cut.minimal.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    | succ k ih =>
      have h:flowNumerator g (jetNumerator g (taylorLength+k)) ∈ T:=inv _ ih
      rw [Nat.add_succ,jetNumerator,K1_13_6.clearedStep]
      exact T.sub_mem (T.mul_mem_left _ h) (T.mul_mem_left _ ih)

theorem SimpleData.weight (s:SimpleData P g W) :
    cycleWeight (sectionOf P g) (W.comap extendJets) = 1:=
  weight_at (m:=1) s.minimal.isPrime (by rw [Nat.cast_one]; exact s.length)

theorem Regular.simple (h:Regular F) (hz: (surface F).IsPrime)
    (cut:SimpleSection (totalDeriv F) (surface F) W) :
    SimpleData (component F) (totalDeriv F) W:=
  simple_data rfl hz h.regular h.invariant cut

/-- The unrestricted triple for a simple cut of the regular graph.
This is the length of the actual equations over both fields. -/
theorem Regular.triple (h:Regular F)
    (s:SimpleData (component F) (totalDeriv F) W) (m:ℕ) (hm:0 < m) :
    let A:=Part24.cut (equations F) (test (totalDeriv F)^m)
    let B:=W.comap extendJets
    A.IsMinimalPrime B ∧ cycleWeight A B = m ∧
      Join14.lengthAt A B s.minimal.isPrime = (m:ℕ∞) ∧
      cycleLength (A.map extendJets) W s.prime = (m:ℕ∞):=by
  let B:=W.comap extendJets
  let A:=Part24.cut (equations F) (test (totalDeriv F)^m)
  have hd:pivot F ∉ B:=by
    intro h'
    apply s.regular
    rw [sep_flow,← Join14.extend_row]
    exact h'
  obtain ⟨len,wt⟩:=local_power h.minimal.isPrime s.minimal.isPrime hd
    (show Proof04.sat (pivot F) (equations F) = component F from rfl) s.proper s.length m
  have incl:A ≤ B:=
    (sup_le_sup h.minimal.le (le_refl _)).trans (Part24.minimal_cut_pow s.minimal hm).le
  have ma:A.IsMinimalPrime B:=Join14.minimal_of_finite s.minimal.isPrime incl
    (len.trans_ne (ne_of_lt (ENat.natCast_lt_top _)))
  exact ⟨ma,wt,len,(Join14.length_eq_of_fibre_one ma s.prime rfl s.fibre).symm.trans len⟩

end Simple


end
end Koala6979.Link24
end Pack

section Pack
/-! Weight of a cleared Taylor numerator, using just the row operations
and jets in the base library. -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Jets87 : ContactRegime87 := ⟨0⟩

namespace Koala6979.Link24
noncomputable section

open MvPolynomial
open K1_13 (Geom Row)
open K1_13_6 (separant partialFlow flowNumerator jetNumerator clearedStep)
open Koala6978.Jet4.AlgGeo (coeffDerivRow coeff_coeffDerivRow)

variable {g x y:Row 4} {d B:ℕ}

private theorem const_mul (w:Fin 4 → ℕ) (a:Polynomial Geom) (z:Row 4) :
    weightedTotalDegree w (C a*z) ≤ weightedTotalDegree w z:=
  (weightedTotalDegree_mul_le w _ _).trans (by rw [weightedTotalDegree_C,zero_add])

/-- Truncation in a derivative bound can be avoided by treating the
case where the derivative is zero before adding the multiplier. -/
private theorem deriv_product (w:Fin 4 → ℕ) (i:Fin 4)
    (hx:weightedTotalDegree w x ≤ d) (hy:weightedTotalDegree w y ≤ B) :
    weightedTotalDegree w (y * pderiv i x) ≤ B+d-w i:=by
  by_cases h:w i ≤ d
  · have hp:= (weightedTotalDegree_pderiv_le_sub w i x).trans (Nat.sub_le_sub_right hx _)
    exact (weightedTotalDegree_mul_le w _ _).trans ((Nat.add_le_add hy hp).trans (by omega))
  have zero:pderiv i x = 0:=by
    apply MvPolynomial.ext
    intro m
    have hm:x.coeff (m + Finsupp.single i 1) = 0:=by
      by_contra nonzero
      have l:= (le_weightedTotalDegree w (MvPolynomial.mem_support_iff.mpr nonzero)).trans hx
      rw [map_add,Finsupp.weight_single,one_smul] at l
      omega
    simp [coeff_pderiv,hm]
  rw [zero,mul_zero,weightedTotalDegree_zero]
  exact Nat.zero_le _

private theorem partial_bound (w:Fin 4 → ℕ) (s:ℕ)
    (shift: ∀ i:Fin 3,w i.succ ≤ w i.castSucc + s)
    (hx:weightedTotalDegree w x ≤ d) :
    weightedTotalDegree w (partialFlow x) ≤ d+s:=by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold partialFlow
  apply Submodule.add_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    change weightedTotalDegree w (coeffDerivRow x) ≤ _
    refine le_trans ?_ (hx.trans (Nat.le_add_right _ _))
    unfold weightedTotalDegree
    apply Finset.sup_mono
    intro m hm
    by_contra no
    apply MvPolynomial.mem_support_iff.mp hm
    rw [coeff_coeffDerivRow,MvPolynomial.notMem_support_iff.mp no,Polynomial.derivative_zero]
  apply Submodule.sum_mem
  intro i _
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  rw [mul_assoc]
  have hi:weightedTotalDegree w (MvPolynomial.X i.succ:Row 4) ≤ w i.castSucc+s:=
    mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree _ _ _ (shift i))
  exact (const_mul _ _ _).trans ((deriv_product w i.castSucc hx hi).trans (by omega))

private theorem flow_bound (w:Fin 4 → ℕ) (s:ℕ)
    (shift: ∀ i:Fin 3,w i.succ ≤ w i.castSucc + s)
    (cost:w 3 ≤ B) (hg:weightedTotalDegree w g ≤ B) (hx:weightedTotalDegree w x ≤ d) :
    weightedTotalDegree w (flowNumerator g x) ≤ d+(B-w 3)+s:=by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold flowNumerator
  apply Submodule.sub_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    rw [mul_comm]
    exact (deriv_product w 3 hg (partial_bound w s shift hx)).trans (by omega)
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  exact (deriv_product w 3 hx (partial_bound w s shift hg)).trans (by omega)

theorem jet_bound (w:Fin 4 → ℕ) (s:ℕ)
    (shift: ∀ i:Fin 3,w i.succ ≤ w i.castSucc + s)
    (cost:w 3 ≤ B) (hg:weightedTotalDegree w g ≤ B) (n:ℕ) :
    weightedTotalDegree w (jetNumerator g n) ≤ w 0+n*(2*(B-w 3)+s):=by
  induction n with
  | zero =>
    rw [zero_mul,add_zero]
    exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree _ _ _ le_rfl)
  | succ n ih =>
    have sep:weightedTotalDegree w (separant g) ≤ B-w 3:=
      (weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right hg _)
    have u:=flow_bound w s shift cost hg ih
    have v:=flow_bound w s shift cost hg sep
    rw [jetNumerator,clearedStep,Nat.succ_mul n]
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sub_mem
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      exact (weightedTotalDegree_mul_le _ _ _).trans
        ((Nat.add_le_add sep u).trans (by omega))
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    rw [← map_natCast (C:Polynomial Geom →+* Row 4)]
    exact (weightedTotalDegree_mul_le _ _ _).trans
      ((Nat.add_le_add ((const_mul _ _ _).trans v) ih).trans (by omega))


end
end Koala6979.Link24
end Pack

section Pack
/-! A lower bound from the actual simple curves. The Taylor test fits
the original (b,j) filtration even though the row has index j+1.
All sums are indexed by distinct contractions. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactLink24Mass87 : ContactRegime87 := ⟨0⟩

namespace Koala6979.Link24
noncomputable section

open Finset
open K1_13 (Row taylorLength)
open K1_13_6 (GeoJets membershipTest)
open Part23 (four Caps Upper delta)
open Part26 (NativeJets extendJets)
open Proof04 (K rowMap deg idx rowMap_wt)
open MvPolynomial (weightedTotalDegree)
open Koala6978.Jet4.AlgGeo (totalDeriv cycleWeight)
open scoped Classical BigOperators

variable {F:Row 3} {b j:ℕ} {T:Finset (Ideal NativeJets)}

/-- The first cap saves 267343 units and the second saves 401016. -/
theorem test_fits (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:deg (rowMap F) ≤ b) (dj:idx (rowMap F) ≤ j) :
    test (totalDeriv F) ∈ four.box K ((266598:ℕ) • (![b,j]:Caps 2)):=by
  have h₀:weightedTotalDegree 1 (totalDeriv F) ≤ b:=by
    rw [← rowMap_wt]
    exact Proof04.flow_bound 1 b 0 (by simp) (fun _ => hb) F
      ((rowMap_wt F 1).symm.le.trans db)
  have h₁:weightedTotalDegree Fin.val (totalDeriv F) ≤ j+1:=by
    rw [← rowMap_wt]
    exact Proof04.flow_bound Fin.val j 1 (fun _ => le_rfl)
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) F
      ((rowMap_wt F Fin.val).symm.le.trans dj)
  have d:=jet_bound 1 0 (by simp)
    (show (1:Fin 4 → ℕ) 3 ≤ b from hb) h₀ taylorLength
  have e:=jet_bound Fin.val 1 (fun _ => le_rfl)
    (show (3:Fin 4).val ≤ j+1 from Nat.succ_le_succ hj) h₁ taylorLength
  apply four.mem_box.mpr
  intro i
  fin_cases i
  · change weightedTotalDegree 1 (rowMap (membershipTest (totalDeriv F))) ≤ 266598*b
    rw [rowMap_wt]
    exact d.trans (by change 1+133672*(2*(b-1)+0) ≤ 266598*b; omega)
  · change weightedTotalDegree Fin.val (rowMap (membershipTest (totalDeriv F))) ≤ 266598*j
    rw [rowMap_wt]
    exact e.trans (by change 0+133672*(2*(j+1-3)+1) ≤ 266598*j; omega)

theorem Regular.section_upper (h:Regular F)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:deg (rowMap F) = b) (dj:idx (rowMap F) = j)
    (proper:test (totalDeriv F) ∉ component F) :
    let V:=plane hb (by omega:0 < j)
    Upper V (sectionOf (component F) (totalDeriv F)) 1 (266598 * term F V):=by
  subst b j
  let V:=plane hb (by omega:0 < idx (rowMap F))
  have hu:= (upper_four h hb hj).of_le h.minimal.le
  have hx:=test_fits hb ub hj uj (F:=F) le_rfl le_rfl
  have hu' :=Part23.cut_upper (F:=V) (d:=1)
    (Part23.RegularMod.of_prime h.minimal.isPrime proper)
    (by decide:0 < 266598) (by decide:0 < 1)
    (fun n x hx' => by
      rw [pow_one]
      exact four.shift_box hx 266598 le_rfl n x hx') hu.at_delta
  dsimp only
  rw [h.term_eq]
  simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at hu'
  exact hu'

/-- Retain the lengths of the original three equations in the sum,
including when the membership equation has been raised to a power. -/
theorem Regular.mass (h:Regular F) (hz: (surface F).IsPrime)
    (hb:0 < b) (ub:b ≤ 358) (hj:2 ≤ j) (uj:j ≤ 155)
    (db:deg (rowMap F) = b) (dj:idx (rowMap F) = j)
    (ht: ∀ B ∈ T,∃ W:Ideal GeoJets,W.comap extendJets = B ∧
      SimpleSection (totalDeriv F) (surface F) W) (m:ℕ) (hm:0 < m) :
    let V:=plane hb (by omega:0 < j)
    let A:=Part24.cut (equations F) (test (totalDeriv F)^m)
    (∑ B ∈ T,(cycleWeight A B:ℝ) * delta V B 1) / (266598*(m:ℝ)) ≤ term F V:=by
  let V:=plane hb (by omega:0 < j)
  let A:=Part24.cut (equations F) (test (totalDeriv F)^m)
  let J:=sectionOf (component F) (totalDeriv F)
  have hs (B:Ideal NativeJets) (hB:B ∈ T) :
      J.IsMinimalPrime B ∧ cycleWeight J B = 1 ∧ cycleWeight A B = m ∧
      test (totalDeriv F) ∉ component F:=by
    obtain ⟨W,rfl,cut⟩:=ht B hB
    have s:=h.simple hz cut
    exact ⟨s.minimal,s.weight,(h.triple s m hm).2.1,s.proper⟩
  change (∑ B ∈ T,(cycleWeight A B:ℝ) * delta V B 1) / (266598*(m:ℝ)) ≤ term F V
  rcases T.eq_empty_or_nonempty with he | ⟨C,hC⟩
  · rw [he,sum_empty,zero_div,h.term_eq]
    subst b j
    exact ((upper_four h hb hj).of_le h.minimal.le).delta_nonneg
  have bound:=h.section_upper hb ub hj uj db dj (hs C hC).2.2.2
  have pay:=Part23.prime_budget V J T (fun B hB => (hs B hB).1) bound
  apply (div_le_iff₀ (by positivity: (0:ℝ) < 266598*(m:ℝ))).mpr
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left pay (Nat.cast_nonneg m)).trans_eq
    (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro B hB
  rw [(hs B hB).2.2.1,(hs B hB).2.1,Nat.cast_one,one_mul]


end
end Koala6979.Link24
end Pack
