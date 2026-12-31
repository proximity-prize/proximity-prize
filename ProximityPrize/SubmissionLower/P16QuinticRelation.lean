import ProximityPrize.SubmissionLower.P16WindowCodes
import ProximityPrize.SubmissionLower.P16SurfaceSquare
import ProximityPrize.SubmissionLower.P16MidPrice
import ProximityPrize.SubmissionLower.P16QuinticPick
import ProximityPrize.SubmissionLower.P16BevelTangent

set_option linter.all false
set_option Elab.async false

section UnitQuinticRelation
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t c q : ℕ} {B : Box J}

open Koala73.Protocol
variable {T U : Finset K} {y₀ : K → J → E}
  {P : Ideal (Poly E)} {price : ℚ} {w₀ b₀ : ℕ}
  {V : ℕ → Poly E}


structure Extra (d : Derivation ℤ E E) (y₀ : K → J → E) (T : Finset K)
    (V : ℕ → Poly E) (W₀ : ℕ := 61) : Prop where
  live : ∃ i : ℕ, 0 < i ∧ i < 6 ∧ V i ≠ 0
  ordinary : ∀ i < 6, (V i).totalDegree ≤ 137
  index : ∀ i < 6, WeightCap Fin.val (W₀-3*i) (V i)
  value : ∀ z ∈ T, (∑ i ∈ range 6, (-d (y₀ z 3))^i * eval (y₀ z) (V i)) = 0

def Budget (B : Box J) (l s v c : ℕ) (d : Derivation ℤ E E) (y₀ : K → J → E)
    (T : Finset K) : Prop :=
  270 ≤ c ∨ (68500 ≤ c*s ∧ ∃ W₀, 61 ≤ W₀ ∧ 500*W₀ ≤ c*v ∧ ∃ V, Extra d y₀ T V W₀)

theorem Budget.sub (h : Budget B l s v c d y₀ T) (hu : U ⊆ T) :
    Budget B l s v c d y₀ U := by
  rcases h with ha|⟨hs,W₀,hw,hv,V,hV⟩
  · exact Or.inl ha
  exact Or.inr ⟨hs,W₀,hw,hv,V,hV.live,hV.ordinary,hV.index,fun z hz => hV.value z (hu hz)⟩

theorem regular_num {x : J → E} (h : (mover d R).Regular d x) :
    eval x (num d R) = (-d (x 3))*eval x (sep R) := by
  have hn := h.unit
  change eval x (sep R*sep R) ≠ 0 at hn
  rw [map_mul] at hn
  have hv := h.velocity 3
  change eval x (sep R*field d R 3) = eval x (sep R*sep R) * d (x 3) at hv
  simp only [field,after,lt_self_iff_false,dite_false,ite_true,mul_zero,zero_sub,map_mul,map_neg] at hv
  have hh := mul_left_cancel₀ (left_ne_zero_of_mul hn) (by
    rw [←mul_assoc]
    exact hv : eval x (sep R) * -eval x (num d R) =
      eval x (sep R) * (eval x (sep R) * d (x 3)))
  rw [neg_mul,mul_comm (d (x 3)),←hh,neg_neg]

theorem vanish {W₀ : ℕ} (h : Extra d y₀ T V W₀)
    (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 6000 ≤ m) (hs : s ≤ 548)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime] :
    (∑ i ∈ range 6,pole Q ^ i * up Q (V i)) = 0 := by
  let G := fun i : ℕ => num d R ^ i * sep R ^ (5-i) * V i
  have hd : (num d R).totalDegree ≤ 275 := (total_of_cap (hz.num_bounds d).1).trans (by omega)
  have hd' : (sep R).totalDegree ≤ 275 := (total_of_cap hz.sep_bounds.1).trans (by omega)
  have hx : (∑ i ∈ range 6,G i).totalDegree ≤ 1512 := by
    refine totalDegree_finsetSum_le fun i hi => ?_
    have hi' := mem_range.mp hi
    have hu := h.ordinary i hi'
    have h₁ := (totalDegree_pow (num d R) i).trans (Nat.mul_le_mul_left i hd)
    have h₂ := (totalDegree_pow (sep R) (5-i)).trans (Nat.mul_le_mul_left _ hd')
    unfold G
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add h₁ h₂)) hu).trans
      (by omega))
  have hg : (∑ i ∈ range 6,G i) ∈ base Q := by
    apply hh.contains (he.ordinary_charge _) (t:=1) (by decide) (by omega)
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sum]
    convert congrArg (fun t => t * eval (y₀ z) (sep R)^5) (h.value z hz) |>.trans (zero_mul _) using 1
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hu := mem_range.mp hi
    simp only [G,map_mul,map_pow,regular_num (hreg z hz),mul_pow]
    conv_rhs => rhs;rw [show 5=i+(5-i) by omega,pow_add]
    ring
  have hp : up Q (∑ i ∈ range 6,G i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
  apply mul_left_cancel₀ (pow_ne_zero 5 hr.nonzero)
  rw [mul_zero,mul_sum,←hp]
  simp only [up,map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hu := mem_range.mp hi
  change _ = up Q (num d R ^ i * sep R ^ (5-i) * V i)
  have ht : up Q (num d R ^ i * sep R ^ (5-i) * V i) =
      up Q (num d R)^i * up Q (sep R)^(5-i) * up Q (V i) := by simp only [up,map_mul,map_pow]
  rw [ht,←hr.graph,mul_pow]
  change up Q (sep R)^5 * (pole Q ^ i * up Q (V i)) = _
  conv_lhs => lhs;rw [show 5=i+(5-i) by omega,pow_add]
  ring

theorem reduce_sum {f : ℕ → Ext E ⧸ Q}
    (hh : ∀ i < 6,f i ∈ level B l Q c) (hl : ∃ i < 6,f i ≠ 0)
    (h : (∑ i ∈ range 6,pole Q ^ i * f i) = 0) : Relation B l Q c := by
  let L := (range 6).filter (fun i => f i ≠ 0)
  obtain ⟨i,hi,hl⟩ := hl
  have hn : L.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hl⟩⟩
  let q := L.max' hn
  obtain ⟨hq,hne⟩ := mem_filter.mp (max'_mem L hn)
  change f q ≠ 0 at hne
  have hq' : q < 6 := mem_range.mp hq
  have hs : (∑ i ∈ range (q+1),pole Q ^ i * f i) = 0 := by
    rw [←h]
    apply sum_subset (range_mono (by omega))
    intro j hj hqj
    have h₀ : f j = 0 := by
      by_contra hb
      exact hqj (mem_range.mpr (Nat.lt_succ_of_le (le_max' L j (mem_filter.mpr ⟨hj,hb⟩))))
    rw [h₀,mul_zero]
  rw [sum_range_succ] at hs
  have hq₀ : 0 < q := by
    by_contra! h
    rw [show q=0 by omega] at hs hne
    exact hne (by simpa using hs)
  refine ⟨q,hq₀,by omega,f q,hh q hq',hne,fun j => -f j,
    fun j hj => Submodule.neg_mem _ (hh j (by omega)),?_⟩
  refine (eq_neg_of_add_eq_zero_left ((add_comm ..).trans hs)).trans ?_
  rw [←sum_neg_distrib]
  exact sum_congr rfl fun j _ => (mul_neg (pole Q ^ j) (f j)).symm

end Pine71.Pole
end
end UnitQuinticRelation

section UnitQuinticBudget
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t c q : ℕ} {B : Box J}

open Koala73.Protocol
variable {T U : Finset K} {y₀ : K → J → E}
  {P : Ideal (Poly E)} {price : ℚ} {w₀ b₀ : ℕ}
  {V : ℕ → Poly E}


variable {W₀ : ℕ}

theorem low_index (hw₀ : 61 ≤ W₀) {i : J} (h : active F i) (hw : WeightCap Fin.val (W₀-3) F) :
    WeightCap Fin.val (W₀-4+i.val) F := by
  by_cases hu : i=0
  · subst i
    intro a ha
    rw [Finsupp.weight_eq_sum]
    have he (j : J) : a j • j.val = 0 := by
      by_cases hj : a j = 0
      · simp [hj]
      have h' := h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
      simp [show j=0 by omega]
    exact (sum_eq_zero fun j _ => he j).le.trans (Nat.zero_le _)
  exact hw.mono (by omega)

theorem low_driver [CharP E 2130706433] (hw₀ : 61 ≤ W₀) (h : Extra d y₀ T V W₀)
    (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 6000 ≤ m) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : ∀ i < 6, up Q (V i) = 0) :
    ∃ F, Law F 3 137 (W₀-1) ∧ F ∈ base Q ∧ pderiv 3 F ∉ base Q := by
  obtain ⟨i,hi,hi',hv⟩ := h.live
  have h₀ : V i ∈ base Q := show inc E (V i) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp (hz i hi')
  have hn := has_variable hh.prime.ne_top h₀ hv
  let a := (V i).vars.max' hn
  have ha : a ∈ (V i).vars := max'_mem _ _
  have hx : active (V i) a := fun _ h => le_max' _ _ h
  have hlaw : Law (V i) a 137 (W₀-4+a.val) :=
    ⟨h.ordinary i hi',low_index hw₀ hx ((h.index i hi').mono (by omega)),hx⟩
  obtain ⟨G,k',t,hG,_,h₁,h₂,h₃,h₄⟩ :=
    hlaw.trace ha (Derived.base (d:=d) (H:=V i)) (by decide : 137 < 2130706433) hh.prime.ne_top h₀
  obtain ⟨F,z,hF,hF',_,hmem,hunk⟩ := hh.prolonged he hj (by omega) hG h₂ h₃ h₄
  exact ⟨F,⟨hF.ordinary,hF.index.mono (by omega),hF.upper⟩,hmem,hunk⟩

theorem second_relation (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 6000 ≤ m) (hs : s ≤ 548) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime]
    (hs' : 68500 ≤ c*s) (hw₀ : 61 ≤ W₀) (hv' : 500*W₀ ≤ c*v)
    (hf : Law F 3 137 (W₀-1)) (hf' : F ∈ base Q) (hp : pderiv 3 F ∉ base Q) :
    Relation B l Q c := by
  have ho : WeightCap (fun _ => 1) 137 F := WeightCap.of_total hf.ordinary
  have hx : WeightCap (fun _ => 1) 137 (shift3 d F) :=
    dr_cap (n:=137) (c:=0) d _ _ WeightCap.one (after_one 3) ho
  have hy : WeightCap Fin.val W₀ (shift3 d F) := by
    rw [show W₀ = W₀-1+1 by omega]
    exact dr_cap (n:=W₀-1) (c:=1) d _ _
      (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) hf.index
  have h₀ : up Q (pderiv 3 F) ∈ level B l Q c :=
    level_of_cap he (ho.pd 3) (hf.index.pd 3) (by omega) (by omega)
  have h₁ : up Q (shift3 d F) ∈ level B l Q c :=
    level_of_cap he hx hy hs' hv'
  refine simple_relation h₀ h₁ (fun e => hp (show inc E (pderiv 3 F) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp e)) ?_
  have hd : (num d R).totalDegree ≤ 275 := (total_of_cap (hz.num_bounds d).1).trans (by omega)
  have hd' : (sep R).totalDegree ≤ 275 := (total_of_cap hz.sep_bounds.1).trans (by omega)
  let H := num d R * pderiv 3 F - sep R * shift3 d F
  have hb : H.totalDegree ≤ 412 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add hd (total_of_cap (ho.pd 3))).trans (by omega))
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hd' (total_of_cap hx))
  have hg : H ∈ base Q := by
    apply hh.contains (he.ordinary_charge _) (t:=1) (by decide) (by omega)
    intro z ht
    have hu := (hj z ht).trimmed
    rw [freeze_full] at hu
    have hl := Implicit.correction d (after 3) F 3 (y₀ z) hu
      (by rw [←aeval_eq_eval];exact hh.sites z ht F hf')
    rw [show (after 3 3 : Poly E)=0 by simp [after],map_zero,zero_sub] at hl
    rw [thick_one,aeval_eq_eval]
    unfold H
    rw [map_sub,map_mul,map_mul,regular_num (hreg z ht),hl]
    ring
  have ht : up Q (num d R) * up Q (pderiv 3 F) =
      up Q (sep R) * up Q (shift3 d F) := by
    have h' : up Q H = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
    simpa only [H,up,map_sub,map_mul,sub_eq_zero] using h'
  rw [←hr.graph,mul_comm (pole Q),mul_assoc] at ht
  exact mul_left_cancel₀ hr.nonzero ht

theorem Budget.relation [CharP E 2130706433] (h : Budget B l s v c d y₀ T)
    (hh : Heavy B (base Q) T y₀ s v l price m) (he : Speeds B l s v)
    (hm : 6000 ≤ m) (hs : s ≤ 548) (hj : ∀ z ∈ T, Aligned d (y₀ z) 3)
    (hz : Data R (s/2) ((v+1)/2))
    (hreg : ∀ z ∈ T, (mover d R).Regular d (y₀ z))
    (hr : Room B l Q (sep R) (num d R) (last R)) [Q.IsPrime] :
    Relation B l Q c := by
  rcases h with ha|⟨hs',W₀,hw₀,hv',V,h⟩
  · exact simple_relation (level_mono ha hr.den) (level_mono ha hr.num) hr.nonzero hr.graph
  by_cases hl : ∃ i < 6,up Q (V i) ≠ 0
  · refine reduce_sum ?_ hl (vanish h hh he hm hs hz hreg hr)
    intro i hi
    exact level_of_cap he (WeightCap.of_total (h.ordinary i hi)) (h.index i hi) hs' (by omega)
  push Not at hl
  obtain ⟨F,hF,hm',hp⟩ := low_driver hw₀ h hh he hm hj hl
  exact second_relation hh he hm hs hj hz hreg hr hs' hw₀ hv' hF hm' hp

end Pine71.Pole
end
end UnitQuinticBudget

section UnitQuinticCut
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Pine71.Trace

theorem graph_costs {δ₁ : ℕ} (hδ : 132 ≤ δ₁) {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117790) :
    ((r.c+1:ℚ)/l)*(22000/l) ≤ (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 ∧
    (1464300000+8692100*(δ₁:ℚ))/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(159/l) ≤ (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 ∧
    (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(2/l) ≤ (1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117790 := by exact_mod_cast hc
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  all_goals have hδ' : (132:ℚ) ≤ δ₁ := by exact_mod_cast hδ
  all_goals linarith only [hh,hδ']

end Pine71.Trace
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

/-- Persistence on a curve forced by a cut on the derivative graph. -/
def GraphCut (δ₁ : ℕ) (B₀ : Box Coord) (j₀ : K → Coord → E) (l s v₀ : ℕ)
    (d : Derivation ℤ E E) (b : f.Basis) (ι : K →+* E) (u : E) (n : ℕ) (r : Rate) : Prop :=
  ∀ (R : Pole.Driver E) (G : Ideal (MvPolynomial Coord E)) (T : Finset K),
    Pole.Data R (s/2) ((v₀+1)/2) →
    G.IsPrime → dim G = 2 → Pole.sep R ∉ G →
    (∀ Q, Q.IsPrime → Pole.base Q = G →
      Pole.Room B₀ l Q (Pole.sep R) (Pole.num d R) (Pole.last R) → Pole.Relation B₀ l Q δ₁) →
    (∀ z ∈ T, j₀ z ∈ zeroLocus E G) →
    (∀ z ∈ T, eval (j₀ z) (Pole.sep R) ≠ 0) →
    (∀ z ∈ T, (Pole.mover d R).Regular d (j₀ z)) →
    JetData f ι u d j₀ T 3 n →
    (Pole.mover d R).check d b ι u n r.x ∉ G →
    ¬ Cap (load G T j₀ (fun _ => 1)) 2 (((1464300000+8692100*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
    ∃ D, G ≤ D ∧ Trace B₀ D (incident D T j₀) j₀ l s v₀ 37500 ∧
      Still ((Pole.mover d R).differential d) D (646*(r.x-18818))
        ((Pole.mover d R).check d b ι u n r.x)

end Pine71
end


/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.graph_reduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {D A F : Poly E} {R : Driver E} {P Q : Ideal (Ext E)} {g : Ext E}
  {x : J → E} {s v e l i t n N : ℕ} {B : Box J}
  {T : Finset K} {j : K → J → E} {r : Rate}
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E}

theorem graph_load (he : eqn D A ∈ Q) (hd : ∀ z ∈ T, eval (j z) D ≠ 0) :
    load Q T (liftPoint D A ∘ j) (fun _ => 1) = load (base Q) T j (fun _ => 1) := by
  funext n
  unfold load
  refine sum_congr rfl fun z hz => ?_
  rw [Function.comp_apply,local_size he (hd z hz)]

theorem graph_inj (D A : Poly E) (hj : Set.InjOn j (T : Set K)) :
    Set.InjOn (liftPoint D A ∘ j) (T : Set K) := by
  intro z hz y hy h
  exact hj hz hy (funext fun i => congrFun h (some i))

theorem lift_order
    (he : up Q (F^N) = up Q D ^ e * Ideal.Quotient.mk Q g)
    (hv : eval x D ≠ 0) (ht : 0 < t) (hn : 0 < N)
    (hf : F ∈ thick x t) (A : Poly E) :
    g ∈ Q ⊔ thick (liftPoint D A x) (t*N) := by
  let y := liftPoint D A x
  let I := Q ⊔ thick y (t*N)
  have h₁ : inc E (F^N) ∈ I := by
    apply Ideal.mem_sup_right
    apply inc_thick
    change F^N ∈ thick x (t*N)
    rw [thick_eq_pow,pow_mul]
    rw [thick_eq_pow] at hf
    exact Ideal.pow_mem_pow hf _
  have h₂ : inc E D ^ e * g - inc E (F^N) ∈ Q := by
    apply Ideal.Quotient.eq.mp
    rw [map_mul,map_pow]
    exact he.symm
  have h₃ : inc E D ^ e * g ∈ I := by
    have hh := I.add_mem (show inc E D ^ e * g - inc E (F^N) ∈ I from Ideal.mem_sup_left h₂) h₁
    rwa [sub_add_cancel] at hh
  have hv' : eval y (inc E D ^ e) ≠ 0 := by
    rw [map_pow,inc_eval]
    exact pow_ne_zero _ hv
  refine cancel_jet (n:=t*N-1) hv' ?_ h₃
  rw [Nat.sub_add_cancel (by exact Nat.mul_pos ht hn : 1 ≤ t*N)]
  exact le_sup_right

theorem lift_proper (hp : Q.IsPrime) (hf : F ∉ base Q)
    (he : up Q (F^N) = up Q D ^ e * Ideal.Quotient.mk Q g) : g ∉ Q := by
  intro hg
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
  have hz : inc E F ^ N ∈ Q := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  exact hf (hp.mem_of_pow_mem _ hz)

theorem lift_section (he : eqn (sep R) (num d R) ∈ Q)
    (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=76 ∨ 95 ≤ v)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F)
    (ht : 0 < t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
    ∃ g, (chart B hs.pos R).lifts g (n+1) ∧
      (∀ z ∈ T,g ∈ Q ⊔ thick (liftPoint (sep R) (num d R) (j z)) (t*(500*l))) ∧
      ∀ P : Ideal (Ext E), Q ≤ P → P.IsPrime → F ∉ base P → g ∉ P := by
  have he' : up Q (sep R) * pole Q = up Q (num d R) := by
    unfold up pole
    rw [←map_mul]
    exact Ideal.Quotient.eq.mpr he
  obtain ⟨g,hg,hu⟩ := scaled_lift B hs hs' hv (Ideal.Quotient.mk Q) he' hh
  refine ⟨g,hg,fun z hz => lift_order hu (hD z hz) ht (by have := hs.pos;omega)
    (hf z hz) _,?_⟩
  intro P hP hp hF
  apply lift_proper (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
  have h := congrArg (Ideal.Quotient.factor hP) hu
  rw [map_mul,map_pow (Ideal.Quotient.factor hP)] at h
  exact h

theorem cost_surface {δ₁ : ℕ} (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : y ≤ (64013+380*(δ₁:ℚ))*x) :
    (75944/(500*l:ℚ)) * (75298/(500*l:ℚ)) * y ≤ (1464300000+8692100*(δ₁:ℚ))/(l:ℚ)^2*x := by
  field_simp
  linarith only [hx,hy,mul_nonneg (Nat.cast_nonneg (α:=ℚ) δ₁) hx]

theorem cost_curve (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : 251*x ≤ y) :
    37500/(l:ℚ)*x ≤ 75944/(500*l:ℚ)*y := by
  field_simp
  linarith only [hx,hy]

theorem pay_surface (hl : 0 < l) (ht : n+1 ≤ 75298*t) :
    (75944/(500*l:ℚ))*(↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*
      ((75944/(500*l:ℚ))*(75298/(500*l:ℚ))) := by
  have hh : (↑(n+1):ℚ) ≤ 75298*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

theorem pay_curve (hl : 0 < l) (ht : n+1 ≤ 75944*t) :
    (↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*(75944/(500*l:ℚ)) := by
  have hh : (↑(n+1):ℚ) ≤ 75944*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive {δ₁ : ℕ} (hr : Relation B l Q δ₁) (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=76 ∨ 95 ≤ v)
    (h : Room B l Q (sep R) (num d R) (last R)) (hq : Q.IsPrime)
    (he : eqn (sep R) (num d R) ∈ Q)
    (hd : dim (base Q) = 2) (hq' : dim Q = 2)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F) (hne : F ∉ base Q)
    (ht : 0 < t) (ht' : n+1 ≤ 75298*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t)
    (hex : ¬ Cap (load (base Q) T j (fun _ => 1)) 2
      (((1464300000+8692100*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)) :
    ∃ P : Ideal (Ext E), Q ≤ P ∧ P.IsPrime ∧ dim P = 1 ∧
      ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((75944/(500*l:ℚ))*coeff (chart B hs.pos R) P 1) := by
  have hl := hs.pos
  by_contra! H
  have hu : RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
      (fun _ => 1) 1 (75944/(500*l:ℚ)) := H
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
    (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
  rw [graph_load he hD] at hc
  exact hex (cap_mono hc (fun _ => le_rfl) (cost_surface hl (coeff_nonneg hd.le) (h.upper hr hd hq')))

/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=76 ∨ 95 ≤ v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((75944/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
    (hh : Section d R (s/2) ((v+1)/2) e n F) (ht : 0 < t)
    (ht' : n+1 ≤ 75944*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
    F ∈ base Q := by
  by_contra hne
  have hl := hs.pos
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := curve_cut (v:=fun _ => t*(500*l)*1) (graph_inj _ _ hj) hp hd
    (hg₀ Q le_rfl hp hne) (lift_allowed hg) (fun z hz => by simpa using hg' z hz)
  rw [load_scale (w:=fun _ => 1)] at hc
  apply hex
  refine cap_cancel hc (by positivity) ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_curve hl ht') (coeff_nonneg hd.le)

theorem project_trace (hs : Speeds B l s v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((75944/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)) :
    Trace B (base Q) (incident (base Q) T j) j l s v 37500 := by
  have hl := hs.pos
  have hsep : sep R ∉ base Q := by
    intro hz
    have hm : incident Q T (liftPoint (sep R) (num d R) ∘ j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z h
      obtain ⟨hT,hj'⟩ := mem_incident.mp h
      apply hD z hT
      have hv := hj' (inc E (sep R)) hz
      rw [aeval_eq_eval,inc_eval] at hv
      exact hv
    apply hex
    rw [←load_incident Q,hm]
    exact load_unit hd (by rw [card_empty,Nat.cast_zero];positivity)
  have hh := (graph_dimension hp he hsep).trans hd
  have hb : (base Q).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨hb,hh,hs,hj.mono incident_sub,fun z hz => (mem_incident.mp hz).2,?_⟩
  rw [load_incident]
  intro hx
  apply hex
  rw [graph_load he hD]
  exact cap_mono hx (fun _ => le_rfl)
    (cost_curve hl (coeff_nonneg hh.le) (lower hl B R hh hd))

/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem graph_cut {δ₁ : ℕ} (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=76 ∨ 95 ≤ v)
    (hr : r.Valid b.d) (hmax : r.surface ≤ 75298) (hn : 2*r.x ≤ n) :
    GraphCut δ₁ B j l s v d b ι u n r := by
  intro R G T hdata hp hd hsep hrel _hsite hD hreg hj hcheck hex
  obtain ⟨Q,hq,hbase,he⟩ := graph_exists hp hsep (num d R)
  rw [←hbase] at hsep hd hcheck hex
  have hd' := (graph_dimension hq he hsep).symm.trans hd
  have hh := room hs hs' hv hdata hsep he
  have ht : 0 < r.x-18818 := by
    obtain ⟨_,hx,_⟩ := hr.bounds
    omega
  have hcost : r.wt b.d + 1 ≤ 75298*(r.x-18818) :=
    ((show r.wt b.d < r.surface * (r.x - 18818) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
  generalize hδ : (18818:ℕ) = δ at ht hcost ⊢
  have hvan := hj.check hreg rfl b (y:=r.x) hδ (by omega) hn
  obtain ⟨P,hle,hprime,h₁,hheavy⟩ :=
    expensive (hrel Q hq hbase hh) hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
      hcheck ht hcost hvan hex
  have h₀ : eqn (sep R) (num d R) ∈ P := hle he
  refine ⟨base P,?_,project_trace hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
  · rw [←hbase]
    exact Ideal.comap_mono hle
  intro i hi
  apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.persist d b ι u hr hn i) ht (by omega)
  intro z hz
  exact (Tangent.thickened (hreg z hz).velocity _).still (hvan z hz) _ i hi

end Pine71.Pole
end
end UnitQuinticCut

section UnitQuinticSurface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}

def dir (F G : MvPolynomial Coord E) (i : Coord) :=
  if i = 3 then 24 * F else G * after 3 i

def engine (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) : Motion E Coord where
  D := G * G
  R := dr d G (dir F G) G + dr d G (dir F G) G
  v := fun i => G * dir F G i
  value := 0

theorem small (d : Derivation ℤ E E) (hG : WeightCap w a G)
    (hF : WeightCap w (w 3 + b) F) (hab : a ≤ b) (h : a+b ≤ c) (hc : w 0 ≤ c)
    (hw : ∀ i, WeightCap w (w i + (b-a)) (after 3 i : MvPolynomial Coord E)) :
    (engine d F G).Small w c := by
  have hd (i) : WeightCap w (w i + b) (dir F G i) := by
    unfold dir
    split
    · subst i
      simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hF)
    exact (hG.mul (hw i)).mono (by omega)
  have he := dr_cap d G (dir F G) (hG.mono hab) hd hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono h,
    fun i => (hG.mul (hd i)).mono (by omega),hc⟩

theorem regular (h : Aligned d x 3) (hn : eval x G ≠ 0)
    (he : 24 * eval x F = eval x G * d (x 3)) : (engine d F G).Regular d x := by
  have hv (i : Coord) : eval x (dir F G i) = eval x G * d (x i) := by
    unfold dir
    split
    · subst i
      rw [eval_mul,map_ofNat,he]
    rename_i hi
    have hh := h.trimmed i hi
    rw [freeze_full] at hh
    rw [eval_mul,hh]
  refine ⟨?_,?_,?_⟩
  · exact show eval x (G*G) ≠ 0 by rw [map_mul];exact mul_ne_zero hn hn
  · simp only [engine,eval_add,dr_eval d _ _ x hv,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro i
  simp only [engine,eval_mul,hv,mul_assoc]

structure Bounds (F G : MvPolynomial Coord E) : Prop where
  first : WeightCap (fun _ => 1) 222 F
  next : WeightCap Fin.val 96 F
  lead : WeightCap (fun _ => 1) 221 G
  endCap : WeightCap Fin.val 92 G

theorem Bounds.one (h : Bounds F G) (d : Derivation ℤ E E) (hb : 442 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=221) (b:=221) h.lead h.first le_rfl hb (by omega) (after_one 3)

theorem Bounds.idx (h : Bounds F G) (d : Derivation ℤ E E) (hb : 185 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=92) (b:=93) h.endCap (h.next.mono (by decide)) (by decide) hb
    ((show (0:Coord).val ≤ 185 by decide).trans hb) (after_index 3)

theorem Bounds.stream (h : Bounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 442 ≤ s) (hv : 185 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed (h : Bounds F G) (hc : Speeds B l s v) (hs : 442 ≤ s)
    (hv : 185 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem Bounds.curves [CharP E 2130706433] (h : Bounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 442 ≤ s) (hv : 185 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 221 92 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 221 < 2130706433)
      hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
  rw [←load_incident,add_div]
  let S := incident P T j
  have hi : S ⊆ T := incident_sub
  have hz : ∀ z ∈ S, j z ∈ zeroLocus E P := fun _ h => (mem_incident.mp h).2
  apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
  let W := S.filter fun z => eval (j z) G ≠ 0
  have hw : W ⊆ S := filter_subset _ _
  have sub := hj.sub (hw.trans hi) (le_refl 3)
  have hc' := h.stream sub hc hs hv (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => he z (hi (hw hz)))
  refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz' => hz z (hw hz'))
  simpa only [Motion.flow,eval_X,engine] using sub.values


def driver (F G : MvPolynomial Coord E) : Pole.Driver E :=
  ⟨G,fun _ => -(24*F)⟩

theorem driver_mover (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) :
    Pole.mover d (driver F G) = engine d F G := by
  have he : Pole.field d (driver F G) = dir F G := by
    funext i
    by_cases hi : i = 3
    · subst i
      simp [Pole.field,driver,Pole.sep,Pole.num,dir,after]
    simp [Pole.field,driver,Pole.sep,dir,hi]
  simp only [Pole.mover,Pole.vel,he,engine]
  rfl

theorem Bounds.data (h : Bounds F G) (hs : 442 ≤ s) (hv : 185 ≤ v) :
    Pole.Data (driver F G) (s/2) ((v+1)/2) := by
  refine ⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d => ?_⟩
  change WeightCap _ _ (-(24*F)) ∧ WeightCap _ _ (-(24*F))
  rw [← neg_mul]
  have he : -(24:MvPolynomial Coord E) = C (-(24:E)) := by simp [map_ofNat]
  rw [he]
  exact ⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Pine71.Contact.JointSeed.Fourth

namespace Pine71.Pole
open MvPolynomial Koala73.Geometry

theorem mover_normal {E : Type} [Field E] (d : Derivation ℤ E E) (R : Driver E) :
    Normal d (mover d R) := by
  change deriv d R (sep R * sep R) = (sep R * sep R) * (vel d R (sep R) + vel d R (sep R))
  rw [scaled,Derivation.leibniz]
  simp only [smul_eq_mul]
  ring
end Pine71.Pole
end

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
  {φ : MvPolynomial Coord E →+* F} {M N : Motion E Coord}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {s v l n y : ℕ} {a : ℚ} {P Q : Ideal (MvPolynomial Coord E)}

theorem Heavy.graph_parallel (h : Heavy B P T j s v l a 22000) (hs : Speeds B l s v)
    (hu : s ≤ 548) (hM : M.Small B.S s) (hN : N.Small B.S 548)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (hn : ∀ z ∈ T, N.Regular d (j z)) :
    Parallel d P M N := by
  rw [hs.first] at hM hN
  have hh (i : Coord) : N.D * M.v i - M.D * N.v i ∈ P := by
    refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
    · have h₀ := total_of_cap (hN.denom.mul (hM.velocity i))
      have h₁ := total_of_cap (hM.denom.mul (hN.velocity i))
      have h₂ := (totalDegree_sub ..).trans (max_le_max h₀ h₁)
      omega
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
      mul_left_comm,sub_self]
  intro A
  unfold Motion.differential
  rw [dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  rw [← mul_assoc,← mul_assoc,← sub_mul]
  exact Ideal.mul_mem_right _ _ (hh i)

end Pine71
end

set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem Trace.graph_trim [CharP E 2130706433]
    {δ₁ : ℕ} (hδ : 132 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 548)
    (graph : GraphCut δ₁ B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 22000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb' : b₀ ≤ 275) (hw : w₀ ≤ 120)
    {A₀ : Pole.Driver E} (hdata : Pole.Data A₀ (s/2) ((v₀+1)/2))
    (h₁ : (Pole.mover d A₀).Small B₀.S s) (h₂ : (Pole.mover d A₀).Small B₀.T v₀)
    (hm : ∀ z ∈ T, (Pole.mover d A₀).Regular d (j₀ z))
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 348) (hVw : WeightCap Fin.val 151 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    {b₁ : ℕ} (hLaw : Law R 3 b₁ w₁) (hb₁ : b₁ ≤ 275) (ha₁ : w₁ ≤ 120)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 (((1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117790 := by have := hr.tight; omega
  let M := Pole.mover d A₀
  have hM : Normal d M := Pole.mover_normal d A₀
  have h₀ : M.value = 0 := rfl
  have hD (z : K) (hz : z ∈ T) : eval (j₀ z) (Pole.sep A₀) ≠ 0 := by
    intro he'
    apply (hm z hz).unit
    change eval _ (Pole.sep A₀ * Pole.sep A₀) = 0
    rw [map_mul,he',zero_mul]
  have hs₁ : (scalarMotion d R).Small B₀.S 548 := by
    rw [he.first];exact hLaw.first (by decide) (by omega)
  have hs₂ : (scalarMotion d R).Small B₀.T 235 := by
    rw [he.second];exact hLaw.second (by omega)
  have hreg' (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (hjet.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
  have hmem : V ∈ G := hh.contains (he.ordinary_charge V)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hVz z hz))
  have hdeg := hu.ordinary.trans hb'
  have ht := hh.graph_implies_tangent he (p:=2130706433) (by decide) (by decide)
    hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
  have hpar := hh.graph_parallel he (by omega) h₁ hs₁ hm hreg'
  have ht₀ : T.Nonempty := by
    by_contra! h
    apply hh.excess
    apply load_unit hh.dim_eq
    rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨y,hy⟩ := ht₀
  have hmG : M.D ∉ G := fun h' => (hm y hy).unit (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hsG : (scalarMotion d R).D ∉ G := fun h' => (hreg' y hy).unit
    (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hst := hpar.tangent hh.prime (le_refl _) hmG ht
  have hsepD : Pole.sep A₀ ∉ G := fun he' => hD y hy (by rw [←aeval_eq_eval];exact hh.sites y hy _ he')
  have hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G := by
    intro h'
    have hstable : GraphStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R :=
      ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
    exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
      (by intro i;rwa [he.first,mul_one]) he.vertical hRk
      (chart_two hU' hUk hU hV hmem (Or.inl hVk))
  obtain ⟨hb₂,hx,_⟩ := hr.bounds
  have hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G := fun h' =>
    hcheck ((hpar.check hh.prime (le_refl _) hmG hsG ht hM (Pine71.scalar_rate d R)
      (show M.value = (scalarMotion d R).value from h₀)
      hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
  obtain ⟨L,hL,hcost,haux,hsep⟩ := Shadow.graph_separate hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
    hU hi hu hs hb' hw (by omega) hV hVd hVw hU' hmem
  have hgd : affineDegree G ≤ 95700 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 275*348 ≤ 95700)
  have hpd := active_partial (hdeg.trans_lt (by decide : 275 < 2130706433)) hi
  let Y₀ := T.filter (fun z => eval (j₀ z) L ≠ 0)
  have hy : Y₀ ⊆ T := filter_subset _ _
  have hj := hjet.sub hy (le_refl 3)
  have hreg₁ := fun z hz => hreg' z (hy hz)
  refine cap_mono ?_ (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (graph_costs (l:=l) hδ hc).2.1 (coeff_nonneg hh.dim_eq.le))
  refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
    (hcost.allowed he.pos he.horizontal he.vertical) ?_
  by_contra hex
  have hrel (Q : Ideal (MvPolynomial (Option Coord) E)) (hq : Q.IsPrime) (hb : Pole.base Q = G)
      (hr : Pole.Room B₀ l Q (Pole.sep A₀) (Pole.num d A₀) (Pole.last A₀)) :
      Pole.Relation B₀ l Q δ₁ := by
    exact hbudget.relation (by rw [hb];exact hh : Heavy B₀ (Pole.base Q) T j₀ s v₀ l ((r.c+1:ℚ)/l) 22000)
      he (by decide) hs' hjet.aligned hdata hm hr
  obtain ⟨P,hle,htrace,hstill⟩ := graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD hrel
    (fun z hz => hh.sites z (hy hz)) (fun z hz => hD z (hy hz)) (fun z hz => hm z (hy hz)) hj hnc hex
  exact Trace.graph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd
    h₀ ht h₁ h₂ (fun z hz => hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill

end Pine71
end

-- SweepReduced

set_option maxHeartbeats 95700
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

open Contact.JointSeed.Fourth

variable {X₀ Y₀ : MvPolynomial Coord E} {c : ℚ} {w₂ : ℕ}

theorem Heavy.pick_fast [CharP E 2130706433]
    (hh : Heavy B₀ G T j₀ s v₀ l c 22000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 275) (hw' : w₀ ≤ 120)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 442 ≤ s ∧ 185 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 275 ∧ a ≤ 120 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
  have small (R : MvPolynomial Coord E) (b₁ a : ℕ) (hf : Law R 3 b₁ a)
      (hb₁ : b₁ ≤ 275) (ha₁ : a ≤ 120) (hu₁ : 2*(b₁-1) ≤ s) (hv₁ : 2*(a-3)+1 ≤ v₀) (hmem : R ∈ G) (hunk : pderiv 3 R ∉ G)
      (hRk : ShortEq k R) :
      ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 275 ∧ a ≤ 120 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
    refine ⟨Pole.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
      Pole.from_law hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first,Pole.implicit_mover];exact hf.first he.ordinary (by omega)
    · rw [he.second,Pole.implicit_mover];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    rw [Pole.implicit_mover]
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
  · obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
      hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
    exact small R b₀ a hf hb' (by omega) hb (by omega) hmem hunk (hder.graph_short hd hU hu' (hu.ordinary.trans hb'))
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 221 92 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 221 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    exact small R 221 a hf (by decide) (by omega) (by omega) (by omega) hmem hunk
      (hder.graph_short hd hy' hy'' (hlaw.ordinary.trans (by decide)))
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨driver X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.graph_short hd hU hu' (hu.ordinary.trans hb'),hh₁.data hsf hvf,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first,driver_mover];exact hh₁.one d hsf
  · rw [he.second,driver_mover];exact hh₁.idx d hvf
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  rw [driver_mover]
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

theorem JetData.graph_reduced [CharP E 2130706433]
    {δ₁ : ℕ} (hδ : 132 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 548)
    (hu : Law U 3 b₀ w₀) (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 442 ≤ s ∧ 185 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 275) (hw' : w₀ ≤ 120) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 348 ∧ WeightCap Fin.val 151 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117790 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.graph_costs (l:=l) hδ hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(22000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur : RateCap (B₀.chart E) P W₀ j₀ (fun _ => 1) 1 C₀ := by
    rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
    · exact ((hj.curve hu hi (by omega : b₀<2130706433) he (by omega) (by omega) hr
        (by omega) (by omega)).restrict hP)
    exact hh₁.curves (I₀:=P) hj he hsf hvf hy
      (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 ≤ (1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 22000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_fast he hj hs hv hd' hu hi hb' hw' hU hu' hbase
      (mode.imp_right (by
        rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
        exact ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,fun z hz => h₇ z (hW hz)⟩))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 22000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.graph_trim hδ (hbudget.sub (hS.trans hW)) (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    (Pole.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
    hdata h₁ h₂ (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
    hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk

end Pine71
end
end UnitQuinticSurface

section UnitQuinticFirst
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}


section
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {ρ : K →+* k} {A Q : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

theorem Result.bounds (h : Result ρ f A Q) : Bounds (toE A) (toE Q) := by
  refine ⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
  · rw [base_degree];exact h.left.1
  · have hh := h.left.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
  · rw [base_degree];exact h.right.1
  · have hh := h.right.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh

theorem Result.law (h : Result ρ f A Q) (hd : NaturalDeriv k d) :
    ∀ z ∈ f.labels, 24 * eval (jets z) (toE A) = eval (jets z) (toE Q) * d (jets z 3) := by
  intro z hz
  let L := (f.g z).map ρ
  change 24 * eval (point E L) (toE A) = eval (point E L) (toE Q) *
      d (algebraMap (Polynomial k) E (state L 3))
  rw [read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
    ←map_mul,←map_mul]
  exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end Pine71.Contact.JointSeed.Fourth
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem price_fast (mini : Supply f.labels y 348 151 348 (compactRow k f.labels y 348) compactSum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : fastFee b u) (hu : u ≤ 120)
    (hex : ∃ V, Pole.Extra g.d y f.labels V)
    (mode : (b ≤ 222 ∧ u ≤ 96) ∨ ∃ F G q, Bounds F G ∧ G ≠ 0 ∧ PolyBox k q G ∧
      q ≤ 1100000000 ∧ ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3)) :
    T.card ≤ screenPrice b u := by
  obtain ⟨n,c,h₀,hnn,hs₀,hc₀,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.compactAux (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine FastLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (FastsRate b u) (FastvRate u) := ht.speed
  have high : 185 ≤ FastvRate u := by unfold FastvRate;split <;> omega
  have ceiling : u ≤ 96 → 2*(u-3)+1 ≤ FastvRate u := by
    unfold FastvRate;split <;> omega
  replace mode := mode.imp_left (fun h => And.intro (show 2*(b-1) ≤ FastsRate b u by
    unfold FastsRate;omega) (ceiling h.2))
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117790 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (FastsRate b u) (FastvRate u) c g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    exact hc₀.2.2.imp_right fun h => ⟨h.1,61,le_rfl,h.2,hex⟩
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced hc₀.2.1 budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hc₀.1 (Or.inr (by omega)) (by unfold FastsRate;decide)
      (h.toTypeCap.model ht.toRoom).law
      (mode.imp_right (by
        rintro ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,by unfold FastsRate;decide,high,fun z hz => h₅ z (h.inside (hS hz))⟩))
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  rcases mode with ⟨hb,hu'⟩ | ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩
  · exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  exact (hb.curves hj he (by unfold FastsRate;decide) high hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))


theorem price_mid (mini : Supply f.labels y 348 151 348 (compactRow k f.labels y 348) compactSum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : midFee b u) (hu : u ≤ 80)
    (hex : (∃ V, Pole.Extra g.d y f.labels V) ∨ (b ≤ 137 ∧ u ≤ 61))
 :
    T.card ≤ screenPrice b u := by
  obtain ⟨n,c,h₀,hnn,hs₀,hc₀,hsmall,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.compactAux (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine MidLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (MidsRate b u) (MidvRate u) := ht.speed
  have high : MidvRate u = 76 ∨ 95 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hu' : 2*(u-3)+1 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hb : 2*(b-1) ≤ MidsRate b u := by unfold MidsRate;omega
  have hb' : MidsRate b u ≤ 548 := by
    have := h.small
    unfold MidsRate MidvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117790 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (MidsRate b u) (MidvRate u) c g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    rcases hex with hex|⟨ha,hb⟩
    · exact hc₀.2.2.imp_right fun h => ⟨h.1,61,le_rfl,h.2,hex⟩
    exact Or.inl (hsmall ha hb)
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced hc₀.2.1 budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hc₀.1 high hb'
      (h.toTypeCap.model ht.toRoom).law
      (Or.inl ⟨hb,hu'⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Pine71.Layers
end

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests

/-- The extra allowance on large orders can only be used after paying
the fixed charge. The cap bounds every other factor in this case. -/
theorem charge_add {a b x y z : ℕ} (h : x+y ≤ z) :
    charge15 a x + charge15 b y ≤ charge15 (a+b) z := by
  have cap (a x : ℕ) : charge15 a x ≤ 2285*x := by unfold charge15;omega
  have hx := cap a x
  have hy := cap b y
  unfold charge15 at *
  omega

theorem credit_add (hF : F ≠ 0) (hG : G ≠ 0) :
    screenPrice F.totalDegree (index F) + screenPrice G.totalDegree (index G) ≤
    screenPrice (F*G).totalDegree (index (F*G)) := by
  rw [totalDegree_mul_of_isDomain hF hG, index_mul hF hG]
  have h₀ := index_le_degree F
  have h₁ := index_le_degree G
  unfold screenPrice
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have he : enlarged F.totalDegree (index F) + enlarged G.totalDegree (index G) ≤
      enlarged (F.totalDegree+G.totalDegree) (index F+index G) := by
    unfold enlarged
    omega
  exact charge_add he

theorem spread_fast (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ screenPrice H.totalDegree (index H)) :
    (locus y T R).card ≤ R.totalDegree + screenPrice R.totalDegree (index R) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + screenPrice H.totalDegree (index H) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul]
    have h₃ := credit_add hp.ne_zero hF
    have h₄ := totalDegree_mul_of_isDomain hp.ne_zero hF
    exact (card_union_le ..).trans (by omega)

end Pine71.Raw
end
end UnitQuinticFirst

section UnitQuinticStarter
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


namespace JointSeed.Quintic

def convertField (E : Type) [Field E] [Algebra (Polynomial k) E]
    (V : Fin 6 → Form k) (i : ℕ) : MvPolynomial Coord E :=
  if hi : i < 6 then MvPolynomial.C ((24:E)^(5-i))*MvPolynomial.map (algebraMap (Polynomial k) E) (V ⟨i,hi⟩) else 0

theorem scalar_nonzero : (24:E) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)

variable {V : Fin 6 → Form k}
theorem Result.extra (h : Result ρ fam V) (d : Derivation ℤ E E) (hd : NaturalDeriv k d)
    (hl : ∃ i : Fin 6, 0 < i.val ∧ V i ≠ 0) : Pole.Extra d jets fam.labels (convertField E V) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨i,h₁,h₂⟩ := hl
    have hg : toE (V i) ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
      (IsFractionRing.injective (Polynomial k) E))).mpr h₂
    refine ⟨i,h₁,i.isLt,?_⟩
    rw [convertField,dif_pos i.isLt]
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ scalar_nonzero)) hg
  · intro i hi
    rw [convertField,dif_pos hi]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add,base_degree]
    exact (h.bounds ⟨i,hi⟩).1.trans (Nat.sub_le ..)
  · intro i hi
    rw [convertField,dif_pos hi]
    have hw := (h.bounds ⟨i,hi⟩).2
    rw [←base_index (E:=E)] at hw
    exact (WeightCap.const (w:=(Fin.val : Coord → ℕ)) ((24:E)^(5-i))).mul
      (show WeightCap Fin.val (61-3*i) (toE (V ⟨i,hi⟩)) from
         fun _ ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hw) |>.mono (by rw [zero_add])
  intro z hz
  let L := (fam.g z).map ρ
  have he := congrArg ν (h.hits z hz)
  rw [map_zero,evaluate,map_sum] at he
  rw [←he,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [convertField,dif_pos i.isLt,map_mul,eval_C]
  change (-d (ν (state L 3)))^i.val*((24:E)^(5-i.val)*eval (point E L) (toE (V i))) =
      ν ((-Fourth.last L)^i.val*24^(5-i.val)*eval (state L) (V i))
  rw [read_field,hd,map_mul,map_mul,map_pow,map_pow,map_neg,map_ofNat,Fourth.last,mul_assoc]

theorem Result.small (h : Result ρ fam V)
    (hl : ¬∃ i : Fin 6, 0 < i.val ∧ V i ≠ 0) : Launch ρ fam (V 0) E := by
  push Not at hl
  have hn : V 0 ≠ 0 := by
    obtain ⟨i,h₀⟩ := h.live
    have hi : i=0 := by
      by_contra hb
      exact h₀ (hl i (by omega))
    exact hi ▸ h₀
  refine ⟨hn,(h.bounds 0).1.trans (by decide),(h.bounds 0).2.trans (by decide),
    (h.heights 0).trans (by decide),?_⟩
  intro z hz
  let L := (fam.g z).map ρ
  have he := h.hits z hz
  unfold evaluate at he
  rw [Fin.sum_univ_succ] at he
  have h₀ (i : Fin 5) : V i.succ = 0 := hl i.succ (by simp)
  have he' : (24:Polynomial k)^5 * eval (state L) (V 0) = 0 := by simpa [h₀] using he
  have ht := congrArg (algebraMap (Polynomial k) E) he'
  rw [map_mul,map_pow,map_ofNat,map_zero] at ht
  change eval (point E L) (toE (V 0)) = 0
  rw [read_field]
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ scalar_nonzero)

end JointSeed.Quintic

open JointSeed.Fourth

def MotionData (g : Concrete k fam jets) : Prop :=
  ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
    w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (jets z) X₀ = eval (jets z) Y₀ * g.d (jets z 3)

set_option maxHeartbeats 3200000 in
theorem fast_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102) (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧ ((F.totalDegree ≤ 222 ∧ Raw.index F ≤ 96) ∨ MotionData (ρ:=ρ) g) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    refine ⟨A,⟨hn,h.left.1.trans (by decide),h.left.2.trans (by decide),h.fh.trans (by decide),?_⟩,
      Or.inl h.left⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)
    exact (mul_eq_zero.mp hh).resolve_left h₂
  obtain ⟨F,hF⟩ := launch (E:=E) ρ fam fit
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨F,hF,Or.inr ⟨toE A,toE Q,165*178305-132102,h.bounds,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩


def MoreData (g : Concrete k fam jets) : Prop :=
  ∃ V, Pole.Extra g.d jets fam.labels V

theorem complete_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧
      ((F.totalDegree ≤ 137 ∧ Raw.index F ≤ 61) ∨ (MoreData (ρ:=ρ) g ∧
        ((F.totalDegree ≤ 222 ∧ Raw.index F ≤ 96) ∨ MotionData (ρ:=ρ) g))) := by
  obtain ⟨V,hV⟩ := JointSeed.Quintic.exists_equation ρ fam fit
  by_cases hl : ∃ i : Fin 6, 0 < i.val ∧ V i ≠ 0
  · obtain ⟨F,hF,hm⟩ := fast_launch ρ fam fit g
    exact ⟨F,hF,Or.inr ⟨⟨_,hV.extra g.d g.properties.deriv hl⟩,hm⟩⟩
  exact ⟨V 0,hV.small (E:=E) hl,Or.inl (hV.bounds 0)⟩
end Pine71.Contact
end
end UnitQuinticStarter

section UnitBasinSurface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}

structure WideBounds (F G : MvPolynomial Coord E) : Prop where
  first : WeightCap (fun _ => 1) 222 F
  next : WeightCap Fin.val 96 F
  lead : WeightCap (fun _ => 1) 222 G
  endCap : WeightCap Fin.val 96 G

theorem WideBounds.one (h : WideBounds F G) (d : Derivation ℤ E E) (hb : 444 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=222) (b:=222) h.lead (h.first.mono (by decide)) le_rfl hb (by omega) (after_one 3)

theorem WideBounds.idx (h : WideBounds F G) (d : Derivation ℤ E E) (hb : 193 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=96) (b:=97) h.endCap (h.next.mono (by decide)) (by decide) hb
    ((show (0:Coord).val ≤ 193 by decide).trans hb) (after_index 3)

theorem WideBounds.stream (h : WideBounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 444 ≤ s) (hv : 193 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem WideBounds.allowed (h : WideBounds F G) (hc : Speeds B l s v) (hs : 444 ≤ s)
    (hv : 193 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem WideBounds.curves [CharP E 2130706433] (h : WideBounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 444 ≤ s) (hv : 193 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 222 96 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 222 < 2130706433)
      hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
  rw [←load_incident,add_div]
  let S := incident P T j
  have hi : S ⊆ T := incident_sub
  have hz : ∀ z ∈ S, j z ∈ zeroLocus E P := fun _ h => (mem_incident.mp h).2
  apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
  let W := S.filter fun z => eval (j z) G ≠ 0
  have hw : W ⊆ S := filter_subset _ _
  have sub := hj.sub (hw.trans hi) (le_refl 3)
  have hc' := h.stream sub hc hs hv (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => he z (hi (hw hz)))
  refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz' => hz z (hw hz'))
  simpa only [Motion.flow,eval_X,engine] using sub.values


theorem WideBounds.data (h : WideBounds F G) (hs : 444 ≤ s) (hv : 193 ≤ v) :
    Pole.Data (driver F G) (s/2) ((v+1)/2) := by
  refine ⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d => ?_⟩
  change WeightCap _ _ (-(24*F)) ∧ WeightCap _ _ (-(24*F))
  rw [← neg_mul]
  have he : -(24:MvPolynomial Coord E) = C (-(24:E)) := by simp [map_ofNat]
  rw [he]
  exact ⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Pine71.Contact.JointSeed.Fourth

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

open Contact.JointSeed.Fourth

variable {X₀ Y₀ : MvPolynomial Coord E} {c : ℚ} {w₂ : ℕ}

theorem Heavy.pick_wider [CharP E 2130706433]
    (hh : Heavy B₀ G T j₀ s v₀ l c 22000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 275) (hw' : w₀ ≤ 120)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 444 ≤ s ∧ 193 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 275 ∧ a ≤ 120 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
  have small (R : MvPolynomial Coord E) (b₁ a : ℕ) (hf : Law R 3 b₁ a)
      (hb₁ : b₁ ≤ 275) (ha₁ : a ≤ 120) (hu₁ : 2*(b₁-1) ≤ s) (hv₁ : 2*(a-3)+1 ≤ v₀) (hmem : R ∈ G) (hunk : pderiv 3 R ∉ G)
      (hRk : ShortEq k R) :
      ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 275 ∧ a ≤ 120 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
    refine ⟨Pole.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
      Pole.from_law hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first,Pole.implicit_mover];exact hf.first he.ordinary (by omega)
    · rw [he.second,Pole.implicit_mover];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    rw [Pole.implicit_mover]
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
  · obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
      hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
    exact small R b₀ a hf hb' (by omega) hb (by omega) hmem hunk (hder.graph_short hd hU hu' (hu.ordinary.trans hb'))
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 222 96 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 222 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    exact small R 222 a hf (by decide) (by omega) (by omega) (by omega) hmem hunk
      (hder.graph_short hd hy' hy'' (hlaw.ordinary.trans (by decide)))
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨driver X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.graph_short hd hU hu' (hu.ordinary.trans hb'),hh₁.data hsf hvf,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first,driver_mover];exact hh₁.one d hsf
  · rw [he.second,driver_mover];exact hh₁.idx d hvf
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  rw [driver_mover]
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

theorem JetData.graph_wider [CharP E 2130706433]
    {δ₁ : ℕ} (hδ : 132 ≤ δ₁) (hbudget : Pole.Budget B₀ l s v₀ δ₁ d j₀ T)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75298) (hl : l ≤ 22000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 188 ≤ s) (hv : v₀=76 ∨ 95 ≤ v₀) (hs' : s ≤ 548)
    (hu : Law U 3 b₀ w₀) (mode : (2*(b₀-1) ≤ s ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧ 444 ≤ s ∧ 193 ≤ v₀ ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 275) (hw' : w₀ ≤ 120) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 348 ∧ WeightCap Fin.val 151 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117790 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.graph_costs (l:=l) hδ hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(22000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur : RateCap (B₀.chart E) P W₀ j₀ (fun _ => 1) 1 C₀ := by
    rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hsf,hvf,hrel⟩
    · exact ((hj.curve hu hi (by omega : b₀<2130706433) he (by omega) (by omega) hr
        (by omega) (by omega)).restrict hP)
    exact hh₁.curves (I₀:=P) hj he hsf hvf hy
      (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (1483100000+8692100*(δ₁:ℚ))/(l:ℚ)^2 ≤ (1483400000+8692100*(δ₁:ℚ))/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 22000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_wider he hj hs hv hd' hu hi hb' hw' hU hu' hbase
      (mode.imp_right (by
        rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
        exact ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅,h₆,fun z hz => h₇ z (hW hz)⟩))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 22000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.graph_trim hδ (hbudget.sub (hS.trans hW)) (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    (Pole.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
    hdata h₁ h₂ (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
    hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk

end Pine71
end
end
end UnitBasinSurface

section UnitBasinMotion
set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}



open JointSeed.Fourth

theorem basin_motion (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), WideBounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
      w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (fieldJet E ρ fam z) X₀ = eval (fieldJet E ρ fam z) Y₀ * g.d (fieldJet E ρ fam z 3) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  have hb := h.bounds (E:=E)
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    have hA' : toE A ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
      (IsFractionRing.injective (Polynomial k) E))).mpr hn
    refine ⟨toE A,toE A,165*178305,⟨hb.first,hb.next,hb.first,hb.next⟩,hA',
      polyBox_map (altitude_iff.mp h.fh.le),by decide,?_⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := JointSeed.Quintic.scalar_nonzero
    rw [(mul_eq_zero.mp hh).resolve_left h₂,mul_zero,zero_mul]
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨toE A,toE Q,165*178305-132102,
    ⟨hb.first,hb.next,hb.lead.mono (by decide),hb.endCap.mono (by decide)⟩,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩

theorem basin_extra (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ V, Pole.Extra g.d (fieldJet E ρ fam) fam.labels V 64 := by
  obtain ⟨V,hV⟩ := JointSeed.Quintic.exists_equation ρ fam fit
  by_cases hl : ∃ i : Fin 6, 0 < i.val ∧ V i ≠ 0
  · have h := hV.extra g.d g.properties.deriv hl
    exact ⟨_,h.live,h.ordinary,fun i hi => (h.index i hi).mono (by omega),h.value⟩
  have h := hV.small (E:=E) hl
  have hn : toE (V 0) ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr h.ne
  let L : ℕ → MvPolynomial Coord E := fun i => if i=1 then toE (V 0) else 0
  refine ⟨L,⟨1,by decide,by decide,by simpa [L] using hn⟩,?_,?_,?_⟩
  · intro i hi
    unfold L
    split
    · rw [base_degree]
      exact (hV.bounds 0).1.trans (by decide)
    simp
  · intro i hi
    unfold L
    split
    · subst i
      have hw : Raw.index (V 0) ≤ 61 := (hV.bounds 0).2.trans (by decide)
      rw [←base_index (E:=E)] at hw
      exact fun _ ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hw
    exact fun _ ha => False.elim (by simp at ha)
  intro z hz
  apply sum_eq_zero
  intro i hi
  unfold L
  split <;> simp [h.vanishes z hz]

end Pine71.Contact
end
end UnitBasinMotion

section UnitReserveTrial
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem reserve_mid (mini : Supply f.labels y 348 151 348 (compactRow k f.labels y 348) compactSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (hu : u ≤ 120)
    (hs₀ : (occupancy 348 151 b u 0 0 0 348:ℚ) < compactSum) (hwide : 188 ≤ MidsRate b u)
    (he : MidLicensed 144500 63000 b u r t z n (graphFee 270) longSum) :
    T.card < n := by
  have hx := mini.compactAux (Prior.none _ _ _ _ _) h.toTypeCap h.derivative
    (h.coprime (fun _ _ => by simp)) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine MidLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  have he : Speeds B l (MidsRate b u) (MidvRate u) := ht.speed
  have high : MidvRate u = 76 ∨ 95 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hu' : 2*(u-3)+1 ≤ MidvRate u := by unfold MidvRate;split <;> omega
  have hb : 2*(b-1) ≤ MidsRate b u := by unfold MidsRate;omega
  have hb' : MidsRate b u ≤ 548 := by
    have := h.small
    unfold MidsRate MidvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117790 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (MidsRate b u) (MidvRate u) 270 g.d y S := Or.inl le_rfl
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced (by decide : 132 ≤ 270) budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) hwide high hb'
      (h.toTypeCap.model ht.toRoom).law
      (Or.inl ⟨hb,hu'⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Pine71.Layers
end
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {b u v i s j m n l r t z a A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window}

def reserveGate (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Midmv b u s b u
  let c := Midmv b u s r t
  let y := Midmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*MidvRate u ≤ s ∧ 40*b ≤ s+40 ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*MidvRate u ∧
    117790*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    validI (occI 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (reserveGate b u r t z n m L₀ s f κ ε p q j) := by
  unfold reserveGate;dsimp only;infer_instance

theorem reserveGate.sound (hg : reserveGate b u r t z n m L₀ s f κ ε p q j) :
    MidGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Midhv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Midmv_eq hs]
    exact_mod_cast hk
  · rw [←Midmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Midhv_eq hs,←Midmv_eq hs,←Midmv_eq hs,←Midmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Midhv b u s) (Midmv b u s b u) (Midmv b u s r t)
      (↑(Midmv b u s 144503 63003+ε+z*Midmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def reserveWindow (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := MidvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 275 ∧ 0 < D.eps ∧
    reserveGate D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    reserveGate D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (reserveWindow D u r t z n f) := by
  unfold reserveWindow;dsimp only;infer_instance

theorem reserveWindow.sound (h : reserveWindow D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Midhv : b ≤ D.hi) :
    MidLicensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact MidLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Midhv



def extraWindow (W : Trial) (u : ℕ) (D : Window) :=
  if 500 ≤ D.first then
    u ≤ 120 ∧ compactI D.lo u ∧ 188 ≤ MidsRate D.lo u ∧
      reserveWindow { D with first := D.first-500 } u W.r W.t W.z (W.price u) (graphFee 270)
  else testI W false u D

instance : Decidable (extraWindow W u D) := by unfold extraWindow;infer_instance

theorem extraWindow.sound (h : extraWindow W u D) (hu : 3≤u) (hl : D.lo≤b) (hh : b≤D.hi) :
    Afford b u W.r W.t W.z (W.price u) := by
  unfold extraWindow at h
  split at h
  · obtain ⟨hb,hc,hs,he⟩ := h
    apply Or.inl
    intro E _ _ _ k₀ _ _ _ fam T y H D₀ m hf g hp hd ha hR hm h₀
    obtain ⟨hchar,ρ,fit,heq⟩ := g.fromFamily
    letI : CharP k₀ 2130706433 := hchar
    change y = fieldJet E ρ fam at heq
    subst y
    exact hf.reserve_mid (compact_supply ρ fam (fun {_} hz => fit _ hz))
      g hp hd ha hR hm h₀ hb (hc.sound hl) (by unfold MidsRate at hs ⊢;omega)
      (he.sound hu hl hh)
  exact testI.sound h hu hl hh

def extraCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ extraWindow W u D) && extraCover W u v (D.hi+1) L

theorem extraCover.sound {L : List Window} (hc : extraCover W u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    rw [extraCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [extraCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hn : b≤D.hi
    · exact hc.1.2.sound hu (hc.1.1.trans hl) hn
    exact ih hc.2 (by omega)

def extraScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => extraCover W i (limitA W a) (lowerI W false i) L &&
    extraScan W a v (i+1) M

theorem extraScan.sound {M : List (List Window)} (h : extraScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [extraScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [extraScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact extraCover.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def extraTrim (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && extraScan W a v 3 M && scanI W true 3 N

theorem extraTrim.sound {M N : List (List Window)} (h : extraTrim W a v M N = true) :
    Trimmed W a v := by
  simp only [extraTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤275 at hb
    change u+W.t≤120 at ht
    have hh : u-3 < 118 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤275 at hb;omega)
  exact fun _ _ hu => extraScan.sound hs hu hu

def extraTax (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && extraScan W a v 3 M && scanI W true 3 N

theorem extraTax.sound {M N : List (List Window)} (h : extraTax W a v M N = true) :
    Taxed W a v := by
  simp only [extraTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he hb ht _ _
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤275 at hb;omega)
  exact fun _ _ hu => extraScan.sound hs hu hu

end Pine71.Tests
end
end UnitReserveTrial

section UnitBasinTrial
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem reserve_high (mini : Supply f.labels y 348 151 348 (compactRow k f.labels y 348) compactSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 r t z)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (hu : u ≤ 120)
    (hs₀ : (occupancy 348 151 b u 0 0 0 348:ℚ) < compactSum) (hex : ∃ V, Pole.Extra g.d y f.labels V 64)
    (mode : ∃ F G q, WideBounds F G ∧ G ≠ 0 ∧ PolyBox k q G ∧
        q ≤ 1100000000 ∧ ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3))
    (he : DeepLicensed 144500 63000 b u r t z n (graphFee 166) longSum) :
    T.card < n := by
  have hx := mini.compactAux (Prior.none _ _ _ _ _) h.toTypeCap h.derivative
    (h.coprime (fun _ _ => by simp)) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine DeepLicensed.deny he g.supply hp h.toTypeCap h.active h.derivative ha
    (by unfold graphFee;positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx
  obtain ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩ := mode
  have he : Speeds B l (DeepsRate b u) (DeepvRate u) := ht.speed
  have high : 193 ≤ DeepvRate u := by unfold DeepvRate;split <;> omega
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117790 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have budget : Pole.Budget B l (DeepsRate b u) (DeepvRate u) 166 g.d y S := by
    apply Pole.Budget.sub (T:=f.labels) _ (hS.trans h.inside)
    refine Or.inr ⟨by unfold DeepsRate;decide,64,by decide,?_,hex⟩
    unfold DeepvRate
    split <;> decide
  rw [graphFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_wider (by decide : 132 ≤ 166) budget he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) (by unfold DeepsRate;decide) (Or.inr (by omega)) (by unfold DeepsRate;decide)
      (h.toTypeCap.model ht.toRoom).law
      (Or.inr ⟨X₀,Y₀,q,hb,hg,hG,hq,by unfold DeepsRate;decide,high,fun z hz => hlaw z (h.inside (hS hz))⟩)
      h.active h.small (by omega) h.prime hR hm
      ⟨V,hV,hdeg,hfw,hsf,fun z hz => hv z (h.inside (hS hz))⟩
  exact (hb.curves hj he (by unfold DeepsRate;decide) high hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))


end Full
end Pine71.Layers
end
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Contact
variable {b u v i s j m n l r t z a A f κ h k p q ε L₀ : ℕ} {W V : Trial} {D : Window}

def Deephv (b u s : ℕ) :=
  let v := DeepvRate u
  (120*b*v+18*u*s-220*u*v)*v^2

def Deepmv (b u s a w : ℕ) :=
  let v := DeepvRate u
  v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Deephv_eq (hs : 33*DeepvRate u ≤ s) (b : ℕ) : (Deephv b u s:ℚ) = DeepcostH b u s := by
  have he : 220*u*DeepvRate u ≤ 120*b*DeepvRate u+18*u*s := by
    have hx := Nat.mul_le_mul_left u hs
    nlinarith only [hx,Nat.zero_le (u*DeepvRate u),Nat.zero_le (b*DeepvRate u)]
  unfold Deephv DeepcostH
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring

theorem Deepmv_eq (hs : 33*DeepvRate u ≤ s) (b a w : ℕ) :
    (Deepmv b u s a w:ℚ) = DeepcostM b u s a w := by
  have he : 220*u*w*DeepvRate u ≤ 20*DeepvRate u*(6*u*a+6*w*b)+12*u*w*s := by
    have hx := Nat.mul_le_mul_left (u*w) hs
    have hz := Nat.zero_le (20*DeepvRate u*(6*u*a+6*w*b))
    nlinarith only [hx,hz,Nat.zero_le (u*w*DeepvRate u)]
  unfold Deepmv DeepcostM
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  push_cast
  ring
def deepGate (b u r t z n m L₀ s f κ ε p q j : ℕ) :=
  let k := Deepmv b u s b u
  let c := Deepmv b u s r t
  let y := Deepmv b u s 144503 63003
  0 < b ∧ 0 < u ∧ z*b ≤ 144500 ∧ z*u ≤ 63000 ∧
    33*DeepvRate u ≤ s ∧ 8880 ≤ s ∧ k ≤ κ ∧
    0 < q ∧ 144503*20*q ≤ p*s ∧ 63003*q ≤ p*DeepvRate u ∧
    117790*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) ≤ ε^2*f*(q*6*f) ∧
    validI (occI 144500 63000 b u r t z) (Deephv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance : Decidable (deepGate b u r t z n m L₀ s f κ ε p q j) := by
  unfold deepGate;dsimp only;infer_instance

theorem deepGate.sound (hg : deepGate b u r t z n m L₀ s f κ ε p q j) :
    DeepGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum := by
  obtain ⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩ := hg
  refine ⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
    horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
  · rw [←Deephv_eq hs]
    exact_mod_cast hg'.1
  · rw [←Deepmv_eq hs]
    exact_mod_cast hk
  · rw [←Deepmv_eq hs]
    exact improvedMargin hg'.2.2.2.1 hq he
  rw [←Deephv_eq hs,←Deepmv_eq hs,←Deepmv_eq hs,←Deepmv_eq hs,density_eq,
    ←occI_eq hb hu ha hw]
  have hh' : Valid (Deephv b u s) (Deepmv b u s b u) (Deepmv b u s r t)
      (↑(Deepmv b u s 144503 63003+ε+z*Deepmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
      (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum := validI.sound hg'
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
  intro J
  exact hh'
def deepWindow (D : Window) (u r t z n f : ℕ) :=
  let κ := max (Deepmv D.lo u D.left D.lo u) (Deepmv D.hi u D.right D.hi u)
  let s := min D.left D.right
  let v := DeepvRate u
  let p := max (144503*20*v) (63003*s)
  let q := s*v
  D.hi ≤ 275 ∧ 0 < D.eps ∧
    deepGate D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
    deepGate D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance : Decidable (deepWindow D u r t z n f) := by
  unfold deepWindow;dsimp only;infer_instance

theorem deepWindow.sound (h : deepWindow D u r t z n f) (hu : 3 ≤ u) (hl : D.lo ≤ b) (Deephv : b ≤ D.hi) :
    DeepLicensed 144500 63000 b u r t z n f longSum := by
  obtain ⟨ha,hb,h₁,h₂⟩ := h
  exact DeepLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Deephv



def highWindow (W : Trial) (u : ℕ) (D : Window) :=
  if 1000 ≤ D.first then
    u ≤ 120 ∧ compactI D.lo u ∧
      deepWindow { D with first := D.first-1000 } u W.r W.t W.z (W.price u) (graphFee 166)
  else extraWindow W u D

instance : Decidable (highWindow W u D) := by unfold highWindow;infer_instance

theorem highWindow.sound (h : highWindow W u D) (hu : 3≤u) (hl : D.lo≤b) (hh : b≤D.hi) :
    Afford b u W.r W.t W.z (W.price u) := by
  unfold highWindow at h
  split at h
  · obtain ⟨hb,hc,he⟩ := h
    apply Or.inl
    intro E _ _ _ k₀ _ _ _ fam T y H D₀ m hf g hp hd ha hR hm h₀
    obtain ⟨hchar,ρ,fit,heq⟩ := g.fromFamily
    letI : CharP k₀ 2130706433 := hchar
    change y = fieldJet E ρ fam at heq
    subst y
    exact hf.reserve_high (compact_supply ρ fam (fun {_} hz => fit _ hz))
      g hp hd ha hR hm h₀ hb (hc.sound hl) (basin_extra ρ fam fit g) (basin_motion ρ fam fit g)
      (he.sound hu hl hh)
  exact extraWindow.sound h hu hl hh

def highCover (W : Trial) (u v : ℕ) : ℕ → List Window → Bool
  | l,[] => decide (v < l)
  | l,D::L => decide (D.lo ≤ l ∧ highWindow W u D) && highCover W u v (D.hi+1) L

theorem highCover.sound {L : List Window} (hc : highCover W u v l L=true)
    (hu : 3≤u) (hl : l≤b) (hb : b≤v) : Afford b u W.r W.t W.z (W.price u) := by
  induction L generalizing l with
  | nil =>
    rw [highCover,decide_eq_true_eq] at hc
    omega
  | cons D L ih =>
    rw [highCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hn : b≤D.hi
    · exact hc.1.2.sound hu (hc.1.1.trans hl) hn
    exact ih hc.2 (by omega)

def highScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (limitU W v < i)
  | i,L::M => highCover W i (limitA W a) (lowerI W false i) L &&
    highScan W a v (i+1) M

theorem highScan.sound {M : List (List Window)} (h : highScan W a v i M=true)
    (hi : i≤u) (hu : 3≤u) (hb : u≤3*b) (ha : b≤limitA W a) (hv : u≤limitU W v)
    (hl : W.limit u<b) : Afford b u W.r W.t W.z (W.price u) := by
  induction M generalizing i with
  | nil =>
    rw [highScan,decide_eq_true_eq] at h
    omega
  | cons M N ih =>
    rw [highScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|he
    · exact highCover.sound h.1 hu (by simp [lowerI];omega) ha
    exact ih h.2 he

def highTrim (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkProjection W && highScan W a v 3 M && scanI W true 3 N

theorem highTrim.sound {M N : List (List Window)} (h : highTrim W a v M N = true) :
    Trimmed W a v := by
  simp only [highTrim,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨⟨hc,fun _ hu hv => projection_sound hp hu hv,?_,?_⟩,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    change b+W.r≤275 at hb
    change u+W.t≤120 at ht
    have hh : u-3 < 118 := by omega
    simp only [Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
    omega
  · intro b u hu he hb ht
    exact scan_ok hf hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];change 2*b+W.r≤275 at hb;omega)
  exact fun _ _ hu => highScan.sound hs hu hu

def smallScan (W : Trial) (a v : ℕ) : ℕ → List (List Window) → Bool
  | i,[] => decide (v < 2*i)
  | i,L::M => coverI W true i (a/2) ((i+2)/3) L && smallScan W a v (i+1) M

theorem smallScan.sound {M : List (List Window)} (h : smallScan W a v i M = true)
    (hi : i ≤ u) (hu : 3≤u) (he : u≤3*b) (ha : 2*b≤a) (hv : 2*u≤v) :
    allowed W true u b := by
  induction M generalizing i with
  | nil =>
    rw [smallScan,decide_eq_true_eq] at h
    omega
  | cons L M ih =>
    rw [smallScan,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with rfl|hi'
    · exact covered h.1 hu (by omega) (by omega)
    exact ih h.2 hi'

def highTax (W : Trial) (a v : ℕ) (M N : List (List Window)) :=
  decide (0 < W.c) && checkShade (shadowTrial W a v) && highScan W a v 3 M && smallScan W a v 3 N

theorem highTax.sound {M N : List (List Window)} (h : highTax W a v M N = true) :
    Taxed W a v := by
  simp only [highTax,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hp⟩,hs⟩,hf⟩ := h
  refine ⟨hc,hp,?_,?_⟩
  · intro b u hu he _ _ hb ht
    exact smallScan.sound hf hu hu he hb ht
  exact fun _ _ hu => highScan.sound hs hu hu

end Pine71.Tests
end
end UnitBasinTrial

section UnitEarlyStep2
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def late6 : Trial := ⟨2179,19,6,3,[24, 21, 18, 14, 10, 4]⟩
namespace Passlate6
def home := wideRows 256 112 0x30d842ea348140072fccd81b32d97d409ff38fa66be5627456a04ff9c3b335deb5f6485827f8dfc996e56d7bcfd013fc6edccb6dc812988609fe36ea65b470bf409c04ff1b33325900c113d7027f4d78992be594cfee013fa6abcc95a5e675c0e09fd34da63aacc247e7804fe9a2b31d436935175827f0cf498e9848ebcb0413f8669cc54776c4549009fc32ca62a1689cea2c04fe1923314f8cf5db72027f0c70986733d3be05c13f8627cc335118df00209fb30ba61984653e2d104fd981b304b03fae304027ecbec9824f36b23f3813f65e5cc1232ef01c8e09fb2eaa5f8f6557eee104fd97132fc69ba5ded2027ecb6897e2c354b91d413f65a3cbd11ced954ba09fb2c9a5e86c59832c504fd160b2f4253ea3e59827e8ae49760a3881880c13f4561cbb00f0f52d2c09fa2a8a5d7e66e1a78104fd15032e3e2ca9fd1e827e8a60971e93f3f2f1413f451fcb8f094a65f7a09fa287a5b7648dc0f9104fd13fb2dba25b414c6827e89dc96dc947d43fc813f44ddcb4e0b900501609fa266a5a6e6b06a93904fd12f32d363ec2ce00827e8958965aa4fe7643413f249bcb2d15cc0106e09f9245a5966ccb49f8304fc91eb2c327779f10f027e48d49618c54677d6813f2459cb0c27e44e34409f9224a575f6d093d6f04fc90e32baecf64d81d827e485095d6f517bfdbc13f2417cacb41b884ea809f9203a56584af3e9fb04fc8fdb2b2b45f46715027e47cc955534274791813f23d5caaa63215ce7409f91e2a5551652bf76404fc8ed32a32d845eb4e02fb7158151913081d46417db8ac0a8818e18240a09f54420da3108adb3c204028e0d499fb0d7c1a5027d5144374c0a273ef94100a372d267bfeb1d0be09f54600e02f440be25304028d89499e33c580e9027d5158378b5e625ff44100a351d24753d0c903809f54650e12c952a8c8704028d05491c6e723991027d51e4394af5b96da84100a330d246e45465a5609f54740e42a4898003a04028c81489ab7dfd24e827d51803809c438191b0100a30fd2268cc0cbc5a09f54790e5267cd5f56a04028bfd4899aea2a3ce827d51d0390943c0975cc100a2eed2064aaf78a1809f548d0e92472ae6f3604028b794818a7548f7e827d52ac3bc8fb9b02068100a2cdd20609198ff0409f54ab0ef22a81cf37604028af54797a1f27791027d53243d4886038f00c700a2acd1e5c7fe2a2a009f54d80f8212abf714d1c028a7147969e78303e827d53603e07fb0e958f4700a28bd1c5875c1534a09f54d80f81eb45d1c0e1c0289ed471321ed3522827d53603e0760c8fbf8c700a26ad1c4ab7764ad209f54d80f81c588a4f441c02896946923a3e8f15027d53603e06cd22be574700a249d1a281042bf8c68094d80f81a171fdf071c0208e54689957c3640180213603e064010845a87008228d1824a662237450084d80f817efe9af3b180208614608c062e8eb1201d3603e05b983741a06008207d18216760baf448014d80f815e2a47036180207dd4587f5f4bfe7100053603e0539689569860081e6d161e52d211ca38014d80f813eefafa1e1802075945873612db24020053603e04bfa81b92860081c5d141b682a32e408014d80f810d8f8a3491c0206d545068095be1c020053603e04005559a7870081a4d1418a6b7860208014d80f80f2fa1d0f71c0206514485d54ba664820053603e0398f2c7a587008183d12160d9ba1d008014d80f80d9dbc936c180205cd448533f69d5a8200534c3dc3351e66da46008162d10139bc3062608014ce0f60c121266931802054944049c4a4410020053383d82d78009d846008141d10114fdbc69608014ce0f60aaf3dbbc7140204c543840de95f168200534c3dc2830cd17fc5008120d0e0f284b4d4c08014d80f8096d27561214020441438388633170820053603e0233218ff3450080ffd0c0d23238bd008014d80f80830ad1670140203bd43030b30c2dd020053603e01e65b80b4050080ded0c0b3e18277008014d80f8070697950014020339428295b23c358200534c3dc17e2a7d3e050080bdd0a09767466be08014e20fa05811f12b2140202b54282272c8fd1020073ec3fc144373aabc500809cd08092dd821b62804046244037d8f38e40400a6987b8204c357e8880140f7a100c64ac6d1c10024ce0f602ce9eed220804035a8302b7195b07100084380d8048f1cb56820100b5a14095c47afec10022b208a015cc4c7f8080403208b01f8c792a90400850010003126d62d8201411823c066f97459810022d009000f1ee54ec080405a09301400ae758040089d81f802bf36df1820101a42580392cb1a7010021cc05c006b0680640804078099
def far := wideRows 128 55 0xa333f8e848201070694c4f64229efc1008372ca6269aeff33608041b125312c3cf101d04020d4729091e07e0b40201068294846d8eee9a01008330ca42264a8f9bc080419025110b05b5d4404020c3f28881828c047020105fe9443ec8df673010082eeca01e6c1e4f30080416f2500ebbd7f16b04020b37280721c9425a0201057a93c3734fbc75410082acc9e1ab1ba11bc080414e24f0ce66c562804020a2f27063af60f58020104f6938301d6d711c100826ac9c173571731a080412d24d0b30028daa040209272685639b6bf10201047293429814ceb9c1008228c9813f6a9efea080410c24c0602c160b0502814090482410080401c0e07030180c050281408040200c0603010080401
theorem valid : Trimmed late6 0 0 :=
  highTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate6
def late7 : Trial := ⟨1793,14,7,16,[27, 24, 20, 16, 10, 3]⟩
namespace Passlate7
def home := wideRows 261 111 0x5442ff5c3482fa715819a9c9a7fd37017d38ac0cd4b8f2ed8780be9c56065a468e4c60105f4e2b032d18543d30f02fa715819686b1feb38417d38ac0c9409d98ed9c0be9c560649ef16d9c7205f4e2b0324eca31591f82fa715818e70dead217417d38ac0c735b68dd4fc0be9c56063997f351fab05f4e2b0314c11bab50b02fa715818a5b201d1b7c17d38ac0c52ad9d45bbe0be9c5606194121d916f05f4e2b030c95bd06f1202fa71581864575cdea5417d38ac0c12061fb855e09ff2fb2608df9a95cdd04ff17973045e354dd83027f8baa97e265ffc225013fc5c4cbf0edb52a05e09fd2da25f8547a87aec04fe968f2f4192fe27bc827f4b2697a042291c50813fa582cbcfddf40bf2209fd2b925d7cdaef74a604fe15872ebd65487267027f0aa2975e2fa0ef5a813f8540cb8ed6d8dc7f809fc29825c74b359152404fe147f2e395a1c71ce027f0a1e96dc2e592dcb013f64fecb6dd85b5973209fb27725b6cd0992f8804fd93772d35714ee1b3027ec99a969a3e398e0f013f64bccb4ce26e01d0e09fb25625973e5b399c305f762b02cb948db377882fbb158165c4f7bcf3d817dd8ac0b0dfd4b883da0beec560586e96fba60e05f762b02c36a1e5bd3382fbb15815dafc326ddd017dd8ac0aed53be8774a0beec56057694b48c9bf05f7e2b02b33fc62839402fbf1581599a9999e82017df8ac0accaa8550e940befc5605564020e707205f7e2b02ab15807a8a502fbf1581558578a8755c17df8ac0a8c018b73a480befc560545ebaa06b4705f7e2b02a1e6a89162a027d4d342a498331545a4100c38352676f6ba1f9e09f53570ab255415ece704030dcb499d127891cf827d4d842b492631eb1ac100c36252671a38fc54809f53570ab232699402804028d47491bc0ed423e827d4d982b88a630a84a8100a3415246c6a43f88e09f53750b122058bbc1604028cc3491a75cb7baa827d4dac2bc828fed5b3c100a320522674a63b7e409f535c0ac1e2bf8284504028c3f48995cd1365c027d4dac2bc767bfee424100a2ff522639cb6acb209f536b0af1ca513504d04028bbb481871ad7def027d4dfc2cc70d5113ea8100a2de5205ff13f3ee409f53930b71bbeb84e8b04028b374817852347ec827d4e4c2dc6b1ce64a50100a2bd51e5c11f7cbc009f53ac0bc1a67055f7b04028ab34796845c4c2d027d4f1430467f9dcd600100a29c51e5812f74da009f53c50c119086943fb04028a2f471585a1f31f827d4f8c31c62c1349e70100a27b51c49ccdc738e09f54010cd184ea35ccf040289ab471201cbf95a027d50183385dc2898f54100a25a51a46436f537409f54240d4170359871d040289274691206620e8027d511c36c5a8b353da8100a23951a42c1a8d59a09f54510dd15d61dc1b1180288a3461040e74d70827d51e439455eb2f6114700a2185183f47720e2009f54a10ed1514cf01322002881f460f6348cd45827d52ac3bc5105c25dc4800a1f75163bd4abd93809f54c40f4139f5d13d72402879b458e87819a7b027d53103d04ac34a7af8900a1d651638692c7c0609f54c40f411c8a7311820028717450dad85aa6f027d52343a43d00c4f58480081b55143504bc6cbc09f54880e80e6d2b4e3920020693450cd544fc56027d52203a036b0992e9c700819451231a711e11609f548d0e90cface67091c02060f448bfeaa48a9027d52203a030eb5408ac70081735122e4fca8cb609f54830e70b81aa614d1802058b440b29992215027d51f83982b3c88134060081525101186b1cfd240014790e50a230d642e1802050744041a6d4ef00e0051e439426109e1018600813150e0f567fbfa6080147e0e608f097f22b18020483438393366786820051f8398216bf7ab20500811050e0d4c84f66008014830e707cf79938f140203ff4303154f523a020052343a41d31e9a11c50080ef50c0b66b6fb8208014970eb06cc26e0551402037b4302a027b801020052843b41939e33f2850080ce50a09a299c02c080147e0e60546a64a5a140202f742823310fc81020052343a41370c0b3ec50080ad50a07fd30f77c08014a60ee0478b57f20140202734201cd3acad082004dc02c007da0e5860500808c5080672f379c208013890b501c7baf2e4140201ef42016db047e7020048ac1bc04d97c674c100806b50604ffc1595808013d90c501381644261402023007002fba2492020100b5b10089aada06c40021cc05c0101f4fe84080403208b01cf6c1ee904008de82c804add21298201414024405e71997ac100223a07200c31e4b160804064095012550a9e4040090183380331ead52820101e02640346044d1c10021e0060006336c9fe080408709c
def far := wideRows 130 54 0x4d3fd2e4c4100a372ca62587ecae3808051b12531239f44ed704028d472908d8f86b500201468294844afb7fd1c100a330ca4214fdb647808051902511025f1af7a04028c3f2887d2fdc5a6020145fe9443ca032af90100a2eeca01d584c8d90080516f2500e32495e0504020b372806dd3b5e9c8201057a93c3512bbd97c10082acc9e19a1e4bcc0080414e24f0c5f41096c04020a2f2705f7cd6384820104f69382e07fc77a0100826ac9c162cda8ed4080412d24d0aace42add04020927268522b12c3902010472934277f980f681008228c9812f8d9fd32080410c24c091af4b2020402081f26045dbd0c71020103ee92c2177e6e36c10081e6c961004df36d008040eb24b0502814090482410080401c0e07030180c050281408040200c0603010080401
theorem valid : Trimmed late7 0 0 :=
  highTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passlate7
end Pine71.Tests
end
end UnitEarlyStep2
