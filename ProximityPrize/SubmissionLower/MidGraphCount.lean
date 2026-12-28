import ProximityPrize.SubmissionLower.MidGraphLocal
import ProximityPrize.SubmissionLower.Arc015
set_option linter.all false

set_option Elab.async false

/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

section Subspace
variable {E U : Type} [Field E] [CommRing U] [Algebra E U]

def times (x : U) (V : Submodule E U) := V.map (LinearMap.mul E U x)

instance times_finite {x : U} {V : Submodule E U} [FiniteDimensional E V] :
    FiniteDimensional E (times x V) := by unfold times;infer_instance

theorem times_rank [IsDomain U] {x : U} (hx : x ≠ 0) (V : Submodule E U) :
    finrank E (times x V) = finrank E V :=
  (Submodule.equivMapOfInjective (LinearMap.mul E U x)
    (fun _ _ h => mul_left_cancel₀ hx h) V).finrank_eq.symm

theorem residual_rank [IsDomain U] {D x : U} (hD : D ≠ 0)
    {V M P : Submodule E U} [FiniteDimensional E V] [FiniteDimensional E M]
    (h₁ : ∀ z ∈ P, D*z ∈ V) (h₂ : ∀ z ∈ P, x*(D*z) ∈ M) :
    finrank E (M ⊔ times x V : Submodule E U) + finrank E P ≤ finrank E M + finrank E V := by
  by_cases hx : x = 0
  · have h : times x V = ⊥ := by simp [times,hx]
    rw [h,sup_bot_eq]
    have h' : times D P ≤ V := by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
    exact Nat.add_le_add_left ((times_rank hD P).ge.trans (Submodule.finrank_mono h')) _
  have hi : times (x*D) P ≤ M ⊓ times x V := by
    rintro _ ⟨z,hz,rfl⟩
    change x*D*z ∈ M ⊓ times x V
    rw [mul_assoc]
    exact ⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
  have hr := Submodule.finrank_mono hi
  rw [times_rank (mul_ne_zero hx hD)] at hr
  rw [times_rank hx V] at he
  omega
end Subspace

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t : ℕ} {B : Box J}

abbrev up (Q : Ideal (Ext E)) (F : Poly E) := Ideal.Quotient.mk Q (inc E F)
abbrev pole (Q : Ideal (Ext E)) := Ideal.Quotient.mk Q (W E)

def level (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) :=
  (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap

def H (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) := finrank E (level B l Q n)

instance level_finite : FiniteDimensional E (level B l Q n) := by unfold level;infer_instance

theorem level_iff : x ∈ level B l Q n ↔
    ∃ f ∈ B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)), up Q f = x := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨f,hf,rfl⟩ := B.mem_view.mp hu
    exact ⟨f,hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,B.mem_view.mpr ⟨f,hf,rfl⟩,rfl⟩

theorem H_eq : H B l Q n =
    B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)) :=
  (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm

theorem H_chart (hl : 0 < l) (B : Box J) (Q : Ideal (Ext E)) (n : ℕ) :
    H B l Q (n*(500*l)) = affineHilbertFunction ((B.chart E).pull (base Q)) n := by
  rw [H_eq,←mul_assoc B.a n,←mul_assoc B.b n, Nat.mul_div_cancel _ (by omega : 0 < 500*l),
    Nat.mul_div_cancel _ (by omega : 0 < 500*l),B.size_chart]

theorem level_mono (hm : n ≤ m) : level B l Q n ≤ level B l Q m :=
  Submodule.map_mono (B.view_mono
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))

theorem H_mono (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) : Monotone (H B l Q) :=
  fun _ _ h => Submodule.finrank_mono (level_mono h)

theorem level_mul (hl : 0 < l) (hx : x ∈ level B l Q i) (hy : y ∈ level B l Q j) :
    x*y ∈ level B l Q (i+j) := by
  obtain ⟨p,hp,rfl⟩ := level_iff.mp hx
  obtain ⟨q,hq,rfl⟩ := level_iff.mp hy
  have hb (b : ℕ) : b*i/(500*l) + b*j/(500*l) ≤ b*(i+j)/(500*l) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 500*l),add_mul,mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  exact level_iff.mpr ⟨_,B.frame_mono (hb _) (hb _) (B.frame_mul hp hq),
    by simp only [up,map_mul]⟩

theorem level_one (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) :
    (1 : Ext E ⧸ Q) ∈ level B l Q n :=
  level_iff.mpr ⟨_,B.one_frame E _ _,by simp [up]⟩

theorem level_pow (hl : 0 < l) (hx : x ∈ level B l Q i) (n : ℕ) :
    x^n ∈ level B l Q (n*i) := by
  induction n with
  | zero => rw [pow_zero];exact level_one .. 
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact level_mul hl ih hx

theorem level_of_cap (hs : Speeds B l s v) (ho : WeightCap (fun _ => 1) a F)
    (ht : WeightCap Fin.val w F) (ha : 500*a ≤ n*s) (hw : 500*w ≤ n*v) :
    up Q F ∈ level B l Q n := by
  have hl : 0 < 500*l := by have := hs.pos;omega
  refine level_iff.mpr ⟨F,B.mem_frame.mpr ⟨?_,?_⟩,rfl⟩
  · rw [hs.first]
    apply ho.mono
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ = l*(500*a) := by ring
      _ ≤ l*(n*s) := Nat.mul_le_mul_left _ ha
      _ = l*s*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs.horizontal
  · rw [hs.second]
    apply ht.mono
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ = l*(500*w) := by ring
      _ ≤ l*(n*v) := Nat.mul_le_mul_left _ hw
      _ = l*v*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs.vertical

/-- D and A can use the wider allowance 270. S always fits in 253. -/
structure Room (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (D A S : Poly E) : Prop where
  pos : 0 < l
  nonzero : up Q D ≠ 0
  graph : pole Q * up Q D = up Q A
  den : up Q D ∈ level B l Q 270
  num : up Q A ∈ level B l Q 270
  lastSlot : up Q S ∈ level B l Q 253

theorem room (hs : Speeds B l s v) (hs' : 109 ≤ s) (hv : 109 ≤ v)
    (hz : Data R (s/2) ((v+1)/2)) (hd : sep R ∉ base Q) (he : eqn (sep R) (num d R) ∈ Q) :
    Room B l Q (sep R) (num d R) (last R) := by
  refine ⟨hs.pos,fun h => hd (show inc E (sep R) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact (show up Q (sep R) * pole Q = up Q (num d R) by
      unfold up pole
      rw [←map_mul]
      exact Ideal.Quotient.eq.mpr he)
  · exact level_of_cap hs hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega)
  · exact level_of_cap hs (hz.num_bounds d).1 (hz.num_bounds d).2 (by omega) (by omega)
  · exact level_of_cap hs hz.last_bounds.1 hz.last_bounds.2 (by omega) (by omega)

/-- Exponent of S that is present after combining W and V powers. -/
def need (m k : ℕ) := 2*k-m
def width (m k : ℕ) := 253*(m-need m k)
def factor (Q : Ideal (Ext E)) (S : Poly E) (m k : ℕ) := pole Q ^ k * up Q S ^ need m k
def layer (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z k : ℕ) :=
  times (factor Q S m k) (level B l Q (width m k + 270*(z+1)))

def rows (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z : ℕ) :
    ℕ → Submodule E (Ext E ⧸ Q)
  | 0 => layer B l Q S m z 0
  | k+1 => rows B l Q S m z k ⊔ layer B l Q S m z (k+1)

instance layer_finite : FiniteDimensional E (layer B l Q S m z k) := by unfold layer;infer_instance
instance rows_finite : FiniteDimensional E (rows B l Q S m z k) := by
  induction k with
  | zero => rw [rows];infer_instance
  | succ k ih => rw [rows];infer_instance

theorem inside_rows (h : i ≤ k) : layer B l Q S m z i ≤ rows B l Q S m z k := by
  induction k with
  | zero => rw [show i=0 by omega,rows]
  | succ k ih =>
    rw [rows]
    rcases eq_or_lt_of_le h with he|he
    · rw [he];exact le_sup_right
    exact (ih (by omega)).trans le_sup_left

theorem Room.reduction (h : Room B l Q D A S) (hk : k+1 ≤ m)
    (hx : x ∈ level B l Q (width m (k+1)+270*z)) :
    factor Q S m (k+1) * (up Q D*x) ∈ rows B l Q S m z k := by
  let j := need m (k+1)-need m k
  have hsum : need m k+j = need m (k+1) := by unfold j need;omega
  have hn : 253*j+(270+(width m (k+1)+270*z)) ≤ width m k + 270*(z+1) := by
    unfold width j need
    omega
  have hy := level_mul h.pos (level_pow h.pos h.lastSlot j) (level_mul h.pos h.num hx)
  apply inside_rows (le_refl k)
  refine ⟨_,level_mono (by rw [mul_comm j];exact hn) hy,?_⟩
  change factor Q S m k * _ = _
  rw [factor,factor,←hsum,pow_add,pow_succ,←h.graph]
  ring

theorem Room.bound [Q.IsPrime] (h : Room B l Q D A S) (hk : k ≤ m) (z : ℕ) :
    finrank E (rows B l Q S m z k) +
        ∑ i ∈ range k, H B l Q (width m (i+1)+270*z) ≤
      H B l Q (253*m+270*(z+1)) + ∑ i ∈ range k, H B l Q (width m (i+1)+270*(z+1)) := by
  induction k with
  | zero =>
    have he : factor Q S m 0 = 1 := by simp [factor,need]
    rw [rows,layer,he,times_rank one_ne_zero,
      show width m 0 = 253*m by unfold width need;omega]
    simp [H]
  | succ k ih =>
    have step := residual_rank (M:=rows B l Q S m z k)
      (V:=level B l Q (width m (k+1)+270*(z+1)))
      (P:=level B l Q (width m (k+1)+270*z)) h.nonzero
      (fun _ hx => level_mono (by omega) (level_mul h.pos h.den hx))
      (fun _ hx => h.reduction hk hx)
    rw [rows,sum_range_succ,sum_range_succ]
    simp only [layer,H] at *
    have hb := ih (by omega)
    omega

/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m : ℕ) :
    (Ext E ⧸ Q) → Prop
  | single (r j : ℕ) (x : Ext E ⧸ Q) (hr : 2*r+j ≤ m)
      (hx : x ∈ level B l Q (253*(m-j))) :
      Cover B l Q S m (pole Q ^ r * (up Q S * pole Q)^j * x)
  | add {x y : Ext E ⧸ Q} (hx : Cover B l Q S m x) (hy : Cover B l Q S m y) :
      Cover B l Q S m (x+y)

namespace Cover
theorem mul_single (hl : 0 < l) (hx : Cover B l Q S m x) (hr : 2*r+j ≤ n)
    (hy : y ∈ level B l Q (253*(n-j))) :
    Cover B l Q S (m+n) (x * (pole Q ^ r * (up Q S*pole Q)^j * y)) := by
  induction hx with
  | single p q u hp hu =>
    have hz := single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
      (by omega) (level_mono (by omega) (level_mul hl hu hy))
    rw [pow_add,pow_add] at hz
    convert hz using 1
    ring
  | add _ _ ih iq => rw [add_mul];exact ih.add iq

theorem mul (hl : 0 < l) (hx : Cover B l Q S m x) (hy : Cover B l Q S n y) :
    Cover B l Q S (m+n) (x*y) := by
  induction hy with
  | single r j u hr hu => exact mul_single hl hx hr hu
  | add _ _ ih iq => rw [mul_add];exact ih.add iq

theorem collect (hl : 0 < l) (hS : up Q S ∈ level B l Q 253) (hx : Cover B l Q S m x) (z : ℕ) :
    x ∈ rows B l Q S m z m := by
  induction hx with
  | single r j u hr hu =>
    let k := r+j
    have hk : k ≤ m := by unfold k;omega
    have hj : need m k ≤ j := by unfold need k;omega
    let p := j-need m k
    have hj' : need m k+p=j := by unfold p;omega
    have hv := level_mul hl (level_pow hl (show up Q S ∈ level B l Q 253 from by
      exact hS) p) hu
    have hw : p*253+253*(m-j) ≤ width m k+270*(z+1) := by unfold width;omega
    apply inside_rows hk
    refine ⟨_,level_mono hw hv,?_⟩
    change factor Q S m k * _ = _
    rw [factor,show k = r+j from rfl,pow_add,mul_pow]
    have he : up Q S ^ need m k * up Q S ^ p = up Q S ^ j := by rw [←pow_add,hj']
    rw [←he]
    ring
  | add _ _ ih iq => exact Submodule.add_mem _ ih iq

theorem slot (hl : 0 < l) (i : Slots B l) :
    Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((chart B hl R).tile (MvPolynomial.X i))) := by
  have he : (chart B hl R).tile (MvPolynomial.X i) = tile B l R i := aeval_X ..
  rw [he]
  cases i with
  | inr j =>
    have h := single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
      (level_one B l Q (253*(500*l-j.val)))
    simpa [tile,V,up,pole] using h
  | inl z =>
    obtain ⟨p,i⟩ := z
    have hm : monomial p.val 1 ∈ B.frame E (B.a*253) (B.b*253) := by
      rw [Box.frame,mem_restrictSupport_iff]
      rw [support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
      exact p.property
    have hz : up Q (monomial p.val 1) ∈ level B l Q (253*(500*l-0)) := by
      apply level_iff.mpr
      rw [Nat.sub_zero,←mul_assoc B.a 253,←mul_assoc B.b 253,Nat.mul_div_cancel _ (by omega : 0 < 500*l),
        Nat.mul_div_cancel _ (by omega : 0 < 500*l)]
      exact ⟨_,hm,rfl⟩
    have h := single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
    simpa [tile,up,pole,mul_comm] using h

theorem polynomial (hl : 0 < l) {p : MvPolynomial (Slots B l) E} (hp : p.totalDegree ≤ n) :
    Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile p)) := by
  refine degree_induct (fun k f =>
    Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile f))) ?_ ?_ ?_ hp
  · intro k c
    have hh : up Q (C c) ∈ level B l Q (253*(k*(500*l)-0)) := by
      exact level_iff.mpr ⟨_,B.mem_frame.mpr ⟨(WeightCap.const c).mono (Nat.zero_le _),
        (WeightCap.const c).mono (Nat.zero_le _)⟩,rfl⟩
    have h := single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
    rw [show (chart B hl R).tile (C c) = C c from (chart B hl R).tile.commutes c]
    simpa [up,inc] using h
  · intro k p q hp hq
    rw [map_add,map_add]
    exact hp.add hq
  · intro k p i hp
    rw [map_mul,map_mul,Nat.succ_mul]
    exact mul hl hp (slot hl i)

end Cover

def midgraph_view (hl : 0 < l) (R : Poly E) (Q : Ideal (Ext E)) (n : ℕ) :=
  (quotientDegreeLE ((chart B hl R).pull Q) n).map ((chart B hl R).factor Q).toLinearMap

instance midgraph_finite {hl : 0 < l} :
    FiniteDimensional E (midgraph_view (B:=B) hl R Q n) := by unfold midgraph_view;infer_instance

def graphH (B : Box J) (hl : 0 < l) (R : Poly E) (Q : Ideal (Ext E)) (n : ℕ) :=
  affineHilbertFunction ((chart B hl R).pull Q) n

theorem graphH_rank (hl : 0 < l) (R : Poly E) (Q : Ideal (Ext E)) (n : ℕ) :
    graphH B hl R Q n = finrank E (midgraph_view (B:=B) hl R Q n) :=
  (Submodule.equivMapOfInjective ((chart B hl R).factor Q).toLinearMap
    ((chart B hl R).factor_bij Q).1 _).finrank_eq

theorem graphH_lower (hl : 0 < l) (B : Box J) (R : Poly E) (Q : Ideal (Ext E)) (n : ℕ) :
    affineHilbertFunction ((B.chart E).pull (base Q)) (253*n) ≤ graphH B hl R Q n := by
  rw [← B.size_chart,graphH_rank]
  have hle : (B.view (base Q) (B.a*(253*n)) (B.b*(253*n))).map
      (inclusion Q).toLinearMap ≤ midgraph_view (B:=B) hl R Q n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,rfl⟩ := B.mem_view.mp hx
    obtain ⟨hp₁,hp₂⟩ := B.mem_frame.mp hp
    obtain ⟨g,hg,he⟩ := chart_base B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
    rw [pow_zero,mul_one] at he
    refine ⟨_,mk_mem_quotientDegreeLE hg,?_⟩
    change Ideal.Quotient.mk Q ((chart B hl R).tile g) = Ideal.Quotient.mk Q (inc E p)
    rw [he]
  exact (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
    (Submodule.finrank_mono hle)

theorem Room.raw [Q.IsPrime] (h : Room B l Q D A (last R)) (n z : ℕ) :
    graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+270*z) ≤
      H B l Q (253*(n*(500*l))+270*(z+1)) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+270*(z+1)) := by
  have hle : midgraph_view (B:=B) h.pos R Q n ≤ rows B l Q (last R) (n*(500*l)) z (n*(500*l)) := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hu
    exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) z
  rw [graphH_rank]
  exact (Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound le_rfl z)

theorem Room.telescope [Q.IsPrime] (h : Room B l Q D A (last R)) (n z : ℕ) :
    z*graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)) ≤
      z*H B l Q (253*(n*(500*l))+270*z) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+270*z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hm := Nat.mul_le_mul_left z (H_mono B l Q
      (show 253*(n*(500*l))+270*z ≤ 253*(n*(500*l))+270*(z+1) by omega))
    have hs := h.raw n z
    rw [Nat.succ_mul z,Nat.succ_mul z]
    omega

end Aster71.MidPole
end

/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical

section Estimates
open Polynomial
variable {P : Polynomial ℚ}

theorem eval_quad (h : P.natDegree ≤ 2) (x : ℚ) :
    P.eval x = P.coeff 2*x^2 + P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 3 by omega)]
  simp [sum_range_succ]
  ring

theorem eval_line (h : P.natDegree ≤ 1) (x : ℚ) :
    P.eval x = P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 2 by omega)]
  simp [sum_range_succ]
  ring

theorem coeff_quad_le (h : P.natDegree ≤ 2) {a b c : ℚ}
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≤ a*(n:ℚ)^2+b*n+c) :
    P.coeff 2 ≤ a := by
  let M := Polynomial.monomial 2 a + Polynomial.monomial 1 b + Polynomial.C c
  have hm : M.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_add_le ..).trans
      (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans (by decide)))
  have hh : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≤ M.eval (n:ℚ) := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
  have ht := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
  simpa [M,Polynomial.coeff_monomial] using ht

theorem coeff_line_ge (h : P.natDegree ≤ 1) {a b : ℚ}
    (he : ∀ᶠ n : ℕ in atTop, a*(n:ℚ)+b ≤ P.eval (n:ℚ)) :
    a ≤ P.coeff 1 := by
  let M := Polynomial.monomial 1 a + Polynomial.C b
  have hm : M.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
  have hh : ∀ᶠ n : ℕ in atTop, M.eval (n:ℚ) ≤ P.eval (n:ℚ) := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
  have ht := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
  simpa [M,Polynomial.coeff_monomial] using ht

theorem ramp_sum (n : ℕ) :
    (∑ i ∈ range n, ((n:ℚ) - i - 1)) = n*(n-1:ℚ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hh : ∑ i ∈ range n, ((n:ℚ)+1-i-1) =
        ∑ i ∈ range n, (((n:ℚ)-i-1)+1) := by
      exact sum_congr rfl fun i _ => by ring
    rw [hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
    ring

theorem area (n : ℕ) :
    (∑ i ∈ range (n+n), (width (n+n) (i+1) : ℚ)) ≤ 253*3*((n+n:ℕ):ℚ)^2/4 := by
  rw [sum_range_add]
  have hf : (∑ i ∈ range n, (width (n+n) (i+1) : ℚ)) = n*(253*(n+n:ℚ)) := by
    have hh (i : ℕ) (hi : i ∈ range n) : width (n+n) (i+1) = 253*(n+n) := by
      have := mem_range.mp hi
      unfold width need
      omega
    rw [sum_congr rfl (fun i hi => Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
    push_cast
    rfl
  have ht : (∑ i ∈ range n, (width (n+n) (n+i+1) : ℚ)) =
      506*(∑ i ∈ range n, ((n:ℚ)-i-1)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have he := mem_range.mp hi
    have hh : width (n+n) (n+i+1) = 506*(n-(i+1)) := by unfold width need;omega
    rw [hh,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hf,ht,ramp_sum]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) n]

/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference {f : ℕ → ℕ} (hm : Monotone f) (hp : P.natDegree ≤ 2)
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) = (f n:ℚ)) :
    ∃ d : ℚ, ∀ n : ℕ, (f (n+27001):ℚ) ≤ (f n:ℚ) + 2*P.coeff 2*27001*n + d := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  let D := fun n : ℕ => (f (n+27001):ℚ) - f n - 2*P.coeff 2*27001*n
  let u := P.coeff 2 * 27001^2 + P.coeff 1 * 27001
  refine ⟨max u (∑ i ∈ range k, |D i|),fun n => ?_⟩
  by_cases h : n < k
  · have hh : |D n| ≤ ∑ i ∈ range k, |D i| :=
      single_le_sum (f:=fun i => |D i|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    have hx := (le_abs_self (D n)).trans (hh.trans (le_max_right u _))
    unfold D at hx ⊢
    linarith only [hx]
  have h₁ := hk n (by omega)
  have h₂ := hk (n+27001) (by omega)
  rw [←h₁,←h₂,eval_quad hp,eval_quad hp]
  push_cast
  have hh := le_max_left u (∑ i ∈ range k, |D i|)
  unfold u at hh ⊢
  linarith only [hh]

end Estimates

local notation "J" => Fin 4
local notation "Y" => Option J
variable {E : Type} [Field E] {Q : Ideal (MvPolynomial Y E)}
  {D A R : MvPolynomial J E} {B : Box J} {l : ℕ}

theorem H_diff (hl : 0 < l) (hd : dim (base Q) = 2) (B : Box J) :
    ∃ d : ℚ, ∀ t : ℕ, (H B l Q (t+270*(100*(500*l))):ℚ) ≤
      H B l Q t + (2 * coeff (B.chart E) (base Q) 2 * 27001 / (500*l:ℚ))*t + d := by
  let P := (B.chart E).pull (base Q)
  have hm : Monotone (affineHilbertFunction P) := by
    intro i j h
    unfold P
    rw [←H_chart hl,←H_chart hl]
    exact H_mono B l Q (Nat.mul_le_mul_right _ h)
  have hp : dim P = 2 := ((B.chart E).dimension (base Q)).trans hd
  obtain ⟨d,h⟩ := difference hm hp.le (eventually_eval_affineHilbertPolynomial P)
  refine ⟨d,fun t => ?_⟩
  let n := t/(500*l)
  have h₁ : n*(500*l) ≤ t := Nat.div_mul_le_self .. 
  have h₂ : t < (n+1)*(500*l) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hu := H_mono B l Q
    (show t+270*(100*(500*l)) ≤ (n+27001)*(500*l) by
      rw [add_mul] at h₂ ⊢
      omega)
  have hv := H_mono B l Q h₁
  rw [H_chart hl] at hu hv
  let c := coeff (B.chart E) (base Q) 2
  have hc : 0 ≤ c := coeff_nonneg hd.le
  have ht : (n:ℚ) ≤ t/(500*l:ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hz := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*c*27001 by positivity)
  rw [←mul_div_assoc,mul_comm (2*c*27001) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
  exact (Nat.cast_le.mpr hu).trans ((h n).trans
    (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))

theorem fraction_bound {N m n : ℕ} (hN : 0 < N) (hm : m = n*N)
    (h2 : ∃ z, m=z+z) {c d b u f : ℚ} (hc : 0 ≤ c)
    (hs : (100*N:ℚ)*f ≤
      (100*N:ℚ)*(c*(253*n+27000:ℚ)^2+b*(253*n+27000:ℚ)+u) +
      (2*c*27001/N)*(∑ i ∈ range m,(width m (i+1):ℚ)) + m*d) :
    f ≤ (166500*c)*(n:ℚ)^2 +
        (2*c*253*27000 + b*253+d/100)*(n:ℚ) +
        (c*27000^2 + b*27000+u) := by
  have hw : (∑ i ∈ range m,(width m (i+1):ℚ)) ≤ 253*3*(m:ℚ)^2/4 := by
    obtain ⟨z,hz⟩ := h2
    rw [hz]
    exact area z
  have ht := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*c*27001/(N:ℚ) by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (100*N:ℚ))
  refine hs.trans ?_
  refine (add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
  rw [hm,Nat.cast_mul]
  have he : (2*c*27001/N)*(253*3*((n:ℚ)*N)^2/4) =
      2*c*27001*253*3*(n:ℚ)^2*N/4 := by
    field_simp
    <;> ring
  rw [he]
  linarith only [show 0 ≤ c*(n:ℚ)^2*N by positivity]

theorem Room.estimate [Q.IsPrime] (h : Room B l Q D A (last R))
    (hd : dim (base Q) = 2) :
    ∃ a b : ℚ, ∀ᶠ n : ℕ in atTop, (graphH B h.pos R Q n : ℚ) ≤
      (166500*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b := by
  let N := 500*l
  let T := 100*N
  let p := affineHilbertPolynomial ((B.chart E).pull (base Q))
  let c := coeff (B.chart E) (base Q) 2
  have hc : 0 ≤ c := coeff_nonneg hd.le
  have hp : p.natDegree ≤ 2 := ((B.chart E).dimension _).trans_le hd.le
  have hl := h.pos
  have hN : 0 < N := by unfold N;omega
  obtain ⟨d,hf⟩ := H_diff h.pos hd B
  refine ⟨2*c*253*27000+p.coeff 1*253+d/100,
    c*27000^2+p.coeff 1*27000+p.coeff 0,?_⟩
  obtain ⟨r,hr⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
    ((B.chart E).pull (base Q)))
  filter_upwards [eventually_ge_atTop r] with n hn
  let m := n*N
  have hm : ∃ z,m=z+z := ⟨n*(250*l),by unfold m N;ring⟩
  refine fraction_bound (N:=N) (m:=m) hN rfl hm hc ?_
  have ht := h.telescope n T
  have hv : (H B l Q (253*m+270*T):ℚ) =
      c*(253*n+27000:ℚ)^2+p.coeff 1*(253*n+27000:ℚ)+p.coeff 0 := by
    rw [show 253*m+270*T = (253*n+27000)*(500*l) by unfold m T N;ring,H_chart h.pos,
        ←hr _ (show r ≤ 253*n+27000 by omega)]
    rw [eval_quad hp]
    push_cast
    rfl
  have hsum : (∑ i ∈ range m,(H B l Q (width m (i+1)+270*T):ℚ)) ≤
      ∑ i ∈ range m, ((H B l Q (width m (i+1)):ℚ) +
        (2*c*27001/(N:ℚ))*(width m (i+1):ℚ)+d) := by
    refine sum_le_sum fun i hi => ?_
    have h' := hf (width m (i+1))
    simpa only [T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
  have ht' : (T:ℚ)*graphH B h.pos R Q n + (∑ i ∈ range m, (H B l Q (width m (i+1)):ℚ)) ≤
      T*(H B l Q (253*m+270*T):ℚ) +
      ∑ i ∈ range m, (H B l Q (width m (i+1)+270*T):ℚ) := by
    exact_mod_cast ht
  rw [hv] at ht'
  rw [show (100:ℚ)*N = T by unfold T;push_cast;rfl]
  linarith only [ht',hsum]

theorem Room.upper [Q.IsPrime] (h : Room B l Q D A (last R))
    (hd : dim (base Q) = 2) (hq : dim Q = 2) :
    coeff (chart B h.pos R) Q 2 ≤ 166500 * coeff (B.chart E) (base Q) 2 := by
  obtain ⟨a,b,he⟩ := h.estimate hd
  let I := (chart B h.pos R).pull Q
  have hi : (affineHilbertPolynomial I).natDegree ≤ 2 :=
    ((chart B h.pos R).dimension Q).trans_le hq.le
  apply coeff_quad_le hi (b:=a) (c:=b)
  filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
  rw [hl]
  exact hn

theorem lower (hl : 0 < l) (B : Box J) (R : MvPolynomial J E)
    (hd : dim (base Q) = 1) (hq : dim Q = 1) :
    251 * coeff (B.chart E) (base Q) 1 ≤ coeff (chart B hl R) Q 1 := by
  let I := (chart B hl R).pull Q
  let P := (B.chart E).pull (base Q)
  have hi : (affineHilbertPolynomial I).natDegree ≤ 1 :=
    ((chart B hl R).dimension Q).trans_le hq.le
  have hp : (affineHilbertPolynomial P).natDegree ≤ 1 :=
    ((B.chart E).dimension _).trans_le hd.le
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num : (251:ℚ) ≤ 253)
    (coeff_nonneg (B:=B.chart E) hd.le)) ?_
  apply coeff_line_ge hi (b:=(affineHilbertPolynomial P).coeff 0)
  obtain ⟨r,hr⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
  filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
  have ht := hr (253*n) (by omega)
  rw [eval_line hp] at ht
  push_cast at ht
  rw [he]
  have hu : (affineHilbertFunction P (253*n):ℚ) ≤ affineHilbertFunction I n :=
    Nat.cast_le.mpr (graphH_lower hl B R Q n)
  change 253*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0 ≤ _
  linarith only [ht,hu]

end Aster71.MidPole
end
