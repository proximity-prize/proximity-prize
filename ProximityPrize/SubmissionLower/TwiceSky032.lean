-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky030
import ProximityPrize.SubmissionLower.TwiceSky031
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasPaneWeight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
def multiplier (axis : Bool) (E : ℚ) : ℚ := if axis then E else 1
structure ScaleEq (G C : ℕ) (E : ℚ) : Prop where
  pos : 0 < C
  large : 0 < E
  ratio : (G:ℚ) = E*C
theorem ScaleEq.fac (hs : ScaleEq G C E) : 0 < Atlas71.Physical.factor C :=
  mul_pos (Nat.cast_pos.mpr hs.pos) (by norm_num)
theorem ScaleEq.mass (hs : ScaleEq G C E) (axis : Bool) :
    multiplier axis E * (normal2 axis G C:ℚ) = E*C^2 := by
  cases axis <;> simp [multiplier,normal2,hs.ratio,pow_two,mul_assoc]
theorem ScaleEq.norm (hs : ScaleEq G C E) (axis : Bool) (m x : ℚ) :
    multiplier axis E*x/(E*Dual.V) * m / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      x * m / (Dual.V*88024^2) := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  calc
    _ = multiplier axis E * (normal2 axis G C:ℚ) * x * m / (E*Dual.V*(Atlas71.Physical.factor C)^2) := by ring
    _ = _ := by rw [hs.mass,Atlas71.Physical.factor];field_simp
theorem base_mass : (spaceMass 3 (rest orderBoth limits):ℚ) = Dual.V * 88024^3 := by
  norm_num [spaceMass,Dual.V,Nat.factorial]
theorem degree_jet (hs : ScaleEq G C E) (hp : Parent P axis) :
    multiplier axis E*degreeG P / (E*Dual.V) * (spaceMass 3 (rest orderBoth limits):ℚ) /
      (Atlas71.Physical.factor C)^2 * normal2 axis G C = deg (P.map (generic slots Ω)) baseBox := by
  rw [hs.norm,base_mass,degree_base hp,Dual.V]
  ring
theorem degreeG_nn (hp : Parent P axis) : 0 ≤ degreeG P :=
  div_nonneg (mixed_nonneg (seeds_proper.cons jet_good) hp.size.le) (by norm_num)
theorem mult_pos (he : 0 < E) (axis : Bool) : 0 < multiplier axis E := by
  cases axis <;> simp [multiplier,he]
namespace Pane
variable (p : Pane)
def surfQ (E : ℚ) (P : Ideal R) := (p.surf P + p.β*surfaceN P) / (4*p.β*Dual.V*E)
def lineQ (E : ℚ) (P : Ideal R) := p.count P / (4*p.β*Dual.V*E^2)
def actual (E : ℚ) (axis : Bool) (P : Ideal R) := multiplier axis E * p.H P
theorem actual_nn (he : 0 < E) (hp : Parent P axis) : 0 ≤ p.actual E axis P := by
  have hI : 0 ≤ p.I P := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good p.gu).cons jet_good) hp.size.le) (by norm_num)
  exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (degreeG_nn hp) (by norm_num))
    (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem surf_nn (hp : Surface P) : 0 ≤ p.surf P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good p.gu) hp.size.le) (by norm_num)
theorem surfQ_nn (he : 0 < E) (hp : Surface P) : 0 ≤ p.surfQ E P := by
  have hn : 0 ≤ surfaceN P := mixed_nonneg seeds_proper hp.size.le
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (add_nonneg (p.surf_nn hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem lineQ_nn (he : 0 < E) (hp : Line P) : 0 ≤ p.lineQ E P := by
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (mixed_nonneg (l:=[p.u]) (by simpa [ProperList] using p.gu) hp.size.le) (by positivity)
theorem weight_parent (hs : ScaleEq G C E) (hp : Parent P axis) :
    p.actual E axis P / (E*Dual.V) * p.W / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      deg (p.image P) p.D := by
  rw [actual,hs.norm,p.W_expr,p.degree_H hp,Dual.V]
  ring
theorem weight_surf (hs : ScaleEq G C E) (hp : Surface P) :
    p.surfQ E P * p.W / (Atlas71.Physical.factor C)^3 * (C*C*G:ℕ) = deg (p.image P) p.D := by
  rw [surfQ,p.W_expr,p.degree_surf hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
theorem weight_line (hs : ScaleEq G C E) (hp : Line P) :
    p.lineQ E P * p.W / (Atlas71.Physical.factor C)^4 * (C*C*G^2:ℕ) = deg (p.image P) p.D := by
  rw [lineQ,p.W_expr,p.degree_line hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
end Pane
end Iris71.Geo
end
end

/- AtlasTicks71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
def age (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) := (N.top P:ℚ)/unitC C
def Over (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (d : ℕ) (t : ℚ) : Prop :=
  ∀ J : Ideal R, J.IsPrime → J < P → dim J = d → t ≤ age N C J
def Early (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (z s x : ℚ) :=
  age N C P ≤ x ∧ Over N C P 4 (z+s)
def Later (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (k : ℕ) (z s b r : ℚ) :=
  age N C P ≤ baseTime z b k ∧ Over N C P 4 (z+s) ∧ Over N C P 3 (z+r) ∧ Over N C P 2 z
def Child (P : Ideal R) (k : ℕ) := (k = 0 ∧ Line P) ∨ (k = 1 ∧ Surface P)
theorem Child.prime (h : Child P k) : P.IsPrime := h.elim (fun hl => hl.2.prime) (fun hs => hs.2.prime)
theorem Child.size (h : Child P k) : dim P = k + 1 := by
  rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩
  · exact hl.size
  · exact hs.size
theorem Child.small (h : Child P k) : k ≤ 1 := by
  rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩ <;> decide
theorem Child.light (h : Child P k) : TwoLight P := h.elim (fun hl => hl.2.light) (fun hs => hs.2.light)
namespace Pane
variable (p : Pane) {M : Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct : Restriction p.π := restricted p.e Ω
theorem child_ind (h : Child P k) : independent p.e P :=
  h.elim (fun hl => p.line hl.2) (fun hs => p.ind hs.2.prime hs.2.seeds)
theorem shift (hm : M.IsPrime) : dim (M.comap p.π) = dim M + 1 := by
  have h := project_dimension (fraction_model Ω (Fin 1)) (generic_right p.e Ω)
    (fun i => ⟨p.e (.inl i),generic_left p.e Ω i⟩) hm (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin,Nat.add_comm] at h
  exact h
theorem compare (hp : P.IsPrime) (hi : independent p.e P) (hj : J.IsPrime)
    (hj' : independent p.e J) (h : p.image P ≤ p.image J) : P ≤ J := by
  have he := Ideal.comap_mono (f:=p.π) h
  rwa [p.center hp hi,p.center hj hj'] at he
theorem lift_strict (hp : P.IsPrime) (hi : independent p.e P) (h : M < p.image P) :
    M.comap p.π < P := by
  conv_rhs => rw [← p.center hp hi]
  exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he => h.not_ge (p.direct.eq_le he))
theorem height_eq (hp : P.IsPrime) (hi : independent p.e P) :
    height N p.π (unitC C) (p.image P) = age N C P := by
  rw [height,p.center hp hi]; rfl
theorem depth_parent (hp : Parent P axis) (ht : Early N C P z s x)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    parentFloor a z s (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.ind hp.prime hp.seeds) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have he : dim M = 3 := by omega
  rw [he]
  exact ht.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
theorem depth_child (hp : Child P k) (ht : Later N C P k z s b r)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    childFloor a z s r (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.child_ind hp) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have h₀ : 1 ≤ dim M := by omega
  interval_cases he : dim M
  · exact ht.2.2.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
end Pane
end Iris71.Geo
end
end

/- AtlasPaneSites71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
def cost (E : ℚ) (P : Ideal R) (k : ℕ) := if k = 0 then p.lineQ E P else p.surfQ E P
def scaleChild (G C k : ℕ) := C*C*G^(2-k)
theorem parent_probe (q : Weigh N G C) (hp : Parent P axis) :
    ∃ Q : Probe N p.π (p.image P) 4 (normal2 axis G C), Accounts Q 1 := by
  have hi := p.ind hp.prime hp.seeds
  apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
  · rw [p.center hp.prime hi]; exact hp
  · rw [p.center hp.prime hi]; exact p.dimension hp.prime hi
theorem child_probe (q : Weigh N G C) (hp : Child P k) :
    ∃ Q : Probe N p.π (p.image P) 4 (scaleChild G C k), Accounts Q 1 := by
  have hi := p.child_ind hp
  have hc := p.center hp.prime hi
  have h := q.two p.direct (p.prime hp.prime hi) (by rw [hc];exact hp.light)
    (by rw [hc,hp.size];have := hp.small;omega)
    (r:=1) (by rw [hc];exact p.dimension hp.prime hi) (n:=4) rfl
  rw [hc,hp.size,show 3-(k+1) = 2-k by omega] at h
  exact h
theorem child_nonneg (hs : 0 < E) (hp : Child P k) : 0 ≤ p.cost E P k := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.lineQ_nn hs h
  · exact p.surfQ_nn hs h
theorem weight_child (hs : ScaleEq G C E) (hp : Child P k) :
    p.cost E P k * p.W / (unitC C)^(4-k) * scaleChild G C k = deg (p.image P) p.D := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.weight_line hs h
  · rw [scaleChild,show 2-1=1 by decide,pow_one]
    exact p.weight_surf hs h
theorem site_parent (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Parent P axis)
    (ht : Early N C P z s x) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) x (p.actual E axis P/(E*Dual.V)) 2
      (parentFloor a z s) := by
  have hi := p.ind hp.prime hp.seeds
  obtain ⟨Q,hQ⟩ := p.parent_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
    div_nonneg (p.actual_nn hs.large hp) (mul_pos hs.large Dual.V_pos).le,
    ⟨_,⟨Q⟩,(p.weight_parent hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_parent hp ht a⟩
theorem site_child (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Child P k)
    (ht : Later N C P k z s b r) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) (baseTime z b k) (p.cost E P k) k
      (childFloor a z s r) := by
  have hi := p.child_ind hp
  obtain ⟨Q,hQ⟩ := p.child_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.child_nonneg hs.large hp,
    ⟨_,⟨Q⟩,(p.weight_child hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_child hp ht a⟩
theorem parent_mass (q : Weigh N G C) (hp : Parent P axis) (hj : Child J k) (h : P ≤ J)
    {Q : Probe N p.π (p.image J) 4 l} (hq : Accounts Q 1) :
    (normal2 axis G C:ℚ) ≤ Q.T.mass 2 (p.image P) := by
  have hi := p.ind hp.prime hp.seeds
  have hc := p.center hp.prime hi
  have hd := Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
  change dim (p.image P) = 2 at hd
  have hr := hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
    (by rw [hc,hd,hp.size]) (by omega)
  rw [hc,hd] at hr
  exact hr _ (q.floor hp)
end Pane
end Iris71.Geo
end
end

/- AtlasFactors71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable (E : (Fin 3 ⊕ κ) ≃ τ) {D : Submodule F (MvPolynomial τ F)}
theorem van_unit (N : Net K σ) (I : Ideal A) (hu : IsUnit f) : van N I f = 0 := by
  by_cases hp : I.IsPrime
  · exact Nat.eq_zero_of_not_pos fun hh =>
      hp.ne_top (Ideal.eq_top_of_isUnit_mem _ ((van_pos N hp hu.ne_zero).mp hh) hu)
  simp [van,hp]
theorem make_factors (N : Net K σ) (hp : Restriction π) (hD : Good D)
    (hd : dim (⊥ : Ideal B) ≤ n+1) (hf : f ≠ 0) :
    ∃ (k : ℕ) (q : ℕ → A), (∀ i < k, Prime (q i) ∧ q i ∣ f) ∧
      (∑ i ∈ range k, price E D n (π (q i))) ≤ price E D n (π f) ∧
      ∀ I, (∑ i ∈ range k, van N I (q i)) = van N I f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ a ha =>
    exact ⟨0,fun _ => 1,by simp,by rw [sum_range_zero];exact price_nonneg E hD hd _,
      fun I => by rw [sum_range_zero,van_unit _ _ ha]⟩
  | h₃ a p ha hpr ih =>
    obtain ⟨k,q,hq,hm,hv⟩ := ih ha
    let g := Function.update q k p
    have he : g k = p := Function.update_self _ _ _
    have hl {i : ℕ} (hi : i < k) : g i = q i := Function.update_of_ne hi.ne _ _
    refine ⟨k+1,g,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hu
      · rw [he];exact ⟨hpr,dvd_mul_right _ _⟩
      rw [hl hu]
      exact ⟨(hq i hu).1,(hq i hu).2.trans (dvd_mul_left _ _)⟩
    · rw [sum_range_succ,he,map_mul,add_comm]
      refine (add_le_add le_rfl (le_trans (le_of_eq ?_) hm)).trans
        (price_add E D hD hd ((map_ne_zero_iff π hp.1).mpr hpr.ne_zero)
          ((map_ne_zero_iff π hp.1).mpr ha))
      exact sum_congr rfl fun i hi => by rw [hl (mem_range.mp hi)]
    intro I
    rw [sum_range_succ,he,van_mul _ _ hpr.ne_zero ha,add_comm,← hv I]
    congr 1
    exact sum_congr rfl fun i hi => by rw [hl (mem_range.mp hi)]
theorem price_dvd (hD : Good D) (hd : dim (⊥ : Ideal B) ≤ n+1) (hx : x ≠ 0) (hy : y ∣ x) :
    price E D n y ≤ price E D n x :=
  mixed_mono (ProperList.replicate hD n) (by simpa using hd) (envelope_good E _)
    (envelope_good E _) (envelope_dvd E hy hx)
theorem Restriction.clear (hp : Restriction π) (hx : x ≠ 0) :
    ∃ (f : A) (y : B), f ≠ 0 ∧ π f = x*y ∧ π f ∣ x := by
  obtain ⟨f,g,he,hg⟩ := hp.2 x
  refine ⟨f,π g,?_,he,?_⟩
  · exact (map_ne_zero_iff π hp.1).mp (by rw [he];exact mul_ne_zero hx hg.ne_zero)
  rw [he]
  exact (mul_dvd_mul_left x (hg.dvd : π g ∣ 1)).trans (by rw [mul_one])
end Atlas71.Multi
end
end

/- AtlasLayer71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
def orders (N : Net K σ) (π : A →ₐ[K] B) (J' : ι → Ideal B) (C : ℕ) (f : A) (i : ι) :=
  (van N ((J' i).comap π) f:ℚ) / C
def rate (E : (Fin 3 ⊕ κ) ≃ τ) (D : Submodule F B) (n : ℕ) (D₀ : ℕ) (x : B) :=
  normalized (price E D (n+1) x) D₀
theorem LayerData.profile
    (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hd : P.dim = n+2) (h : 0 < R) : Iris71.Profile P.dim R (ratio d 1) (ratio d 2) := by
  rw [hd]
  have he := P.good
  unfold Iris71.GoodDim at he
  rcases he with he|he
  · have hn : n = 1 := by omega
    subst n
    exact p.three.profile h
  · have hn : n = 2 := by omega
    subst n
    exact p.four.profile h
structure Targets (N : Net K σ) (π : A →ₐ[K] B) (J' : ι → Ideal B)
    (U : Finset ι) (P : Iris71.Motion) (n C : ℕ) (D : Submodule F B) (D₀ : ℕ)
    (W : ι → ℚ) (m : ι → ℕ) where
  direct : Restriction π
  positive : 0 < C
  size : P.dim = n+2
  probe : ∀ i, Probe N π (J' i) (n+2) (m i)
  dim_eq : ∀ i ∈ U, dim (J' i) = n
  distinct : Set.InjOn J' U
  nonneg : ∀ i ∈ U, 0 ≤ W i
  weight : ∀ i ∈ U, charge P.E P.V D₀ C (W i) * m i ≤ deg (J' i) D
theorem layer_motion (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.Factor U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.Layer ℕ U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated E (m:=14448) (D:=88024) (by decide)
    p.stage p.pos p.sub hi
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨ratio d 1,ratio d 2,p.profile hh.size hr,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := paid_squares hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
end Atlas71.Multi
end
end

/- AtlasMoving71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
def Touch (N : Net K σ) (π : A →ₐ[K] B) (J : Ideal B) (C : ℕ) :=
  ∃ g ∈ J.comap π, ∃ j, N.w j = C ∧ pderiv j g ∉ J.comap π
theorem Targets.moving (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (h : Targets N π J' U P n C D (d 0) W m)
    (q : Stage D (enlarge (liftSystem F π (N.V t))) ⊥ (n+2) d) (hi : IndexTwo D n)
    (hd : Fintype.card σ = n + 2 + r)
    (hc : ∀ i ∈ U, dim ((J' i).comap π) = n+r)
    {j : σ} (hf : f ≠ 0) (hf' : pderiv j f ≠ 0) (hw : N.w j = C)
    (hy : NZ (Ideal.span {π f}) (π (pderiv j f)))
    (hx : π (pderiv j f) ∈ envelope E (π f))
    (hz : P.Y ≤ rate E D n (d 0) (π f))
    (hl : ∀ i ∈ U, orders N π J' C f i ≤ rate E D n (d 0) (π f) / P.Y ∨
      (Touch N π (J' i) C ∧ (m i:ℚ) = P.E * C * C)) :
    P.Factor U W count (orders N π J' C f) (rate E D n (d 0) (π f)) := by
  let B₀ := envelope E (π f)
  have hB : Good B₀ := envelope_good E _
  obtain ⟨S,hS,hs⟩ := pair_total q.good hB q.dim_le
    ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
  have hm := hi _ hB
  have hv := q.dim_deg.2
  rw [deg,q.dim_deg.1] at hv
  rw [hv] at hm
  have hD : (0:ℚ) < d 0 := Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
  have h₁ : (d 0:ℚ) * (∑ i ∈ U, copies S (J' i) * deg (J' i) D) ≤
      price E D (n+1) (π f) ^ 2 :=
    (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
  refine Or.inr (Or.inl ⟨_,factor_normal
    (cost:=fun i => van N ((J' i).comap π) f)
    (b:=fun i => m i) (a:=fun i => copies S (J' i)) (val:=fun i => deg (J' i) D)
    (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
    h.weight (fun i _ => copies_nonneg _ _) h₁ hz ?_ ?_⟩)
  · intro i hq
    have ht := (h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
    rw [hw] at ht
    exact partial_cost ht
  · intro i hq
    rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
    · exact Or.inl ha
    right
    have hh := light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
      (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
      (by rw [hc i hq,hd];omega) (by rw [hc i hq,h.dim_eq i hq])
    rw [hw] at hh
    rw [he]
    have hE := P.heavy
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
    ring
end Atlas71.Multi
end
end

/- AtlasRateJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K] [Fintype σ] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {f : MvPolynomial σ K}
def staticFee (E : (Fin 3 ⊕ ι) ≃ σ) (f : MvPolynomial σ K) :=
  jetArea (wt (jetF E) f) (wt (idxF E) f)
theorem Aligned.jet_wt (h : Aligned E F e j) (f : MvPolynomial σ K) :
    wt (jetF F) (generic e K f) = wt (jetF E) f := by
  rw [wt_generic]
  simp only [jetF,keep_at,h.jet]
  rfl
theorem Aligned.idx_wt (h : Aligned E F e j) (f : MvPolynomial σ K) :
    wt (idxF F) (generic e K f) = wt (idxF E) f := by
  rw [wt_generic]
  simp only [idxF,keep_at,h.jet]
  rfl
theorem Aligned.seed_wt (h : Aligned E F e j) (f : MvPolynomial σ K) (i : κ) :
    wt (seedF F i) (generic e K f) = wt (seedF E (j (.inl i))) f := by
  rw [wt_generic]
  simp only [seedF,keep_at,h.seed]
  rfl
def faceRate (F : (Fin 3 ⊕ κ) ≃ τ) (e : (τ ⊕ ν) ≃ σ) (B : κ → ℕ)
    (f : MvPolynomial σ K) :=
  rate F (paddedBox F (Param K ν) B) (Fintype.card τ - 2)
    (spaceMass (Fintype.card τ) B) (generic e K f)
variable [Infinite K]
theorem Aligned.first_rate {F : (Fin 3 ⊕ Fin 0) ≃ τ} {j : (Fin 0 ⊕ ν) ≃ ι}
    (h : Aligned E F e j) (B : Fin 0 → ℕ) (hf : f ≠ 0) :
    faceRate F e B f = staticFee E f / spaceVolume := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  have ht : Fintype.card τ = 3 := by rw [← Fintype.card_congr F]; simp
  rw [faceRate,rate,ht,show 3-2+1=2 by decide,
    unit3 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt]
  rfl
theorem Aligned.other_rate {F : (Fin 3 ⊕ Fin 1) ≃ τ} {j : (Fin 1 ⊕ ν) ≃ ι}
    (h : Aligned E F e j) (B : Fin 1 → ℕ) (hf : f ≠ 0) :
    faceRate F e B f = 3/4 * (staticFee E f / spaceVolume) +
      (wt (seedF E (j (.inl 0))) f:ℚ)*88024 / (4*((B 0:ℚ)+1)) := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  have ht : Fintype.card τ = 4 := by rw [← Fintype.card_congr F]; simp
  rw [faceRate,rate,ht,show 4-2+1=3 by decide,
    unit4 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt,h.seed_wt]
  rfl
end Atlas71.Multi
end
end

/- AtlasSmallFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
theorem wt_divisor {u : (Fin 5 →₀ ℕ) → ℕ} (hu : ∀ a b, u (a+b) = u a + u b)
    (hd : F ∣ H) (hn : H ≠ 0) : wt u F ≤ wt u H := by
  obtain ⟨g,rfl⟩ := hd
  unfold wt
  rw [sup_weight_mul_field u hu (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _
theorem factorBox {m w : ℕ} {A₀ : Fin 2 → ℕ}
    (hd : F ∣ H) (hn : H ≠ 0) (hb : H ∈ boxSpace slots Ω m w A₀) :
    F ∈ boxSpace slots Ω m w A₀ := by
  rw [box_mem slots] at hb ⊢
  exact ⟨(wt_divisor (jetF_add slots) hd hn).trans hb.1,
    (wt_divisor (idxF_add slots) hd hn).trans hb.2.1,
    fun i => (wt_divisor (seedF_add slots i) hd hn).trans (hb.2.2 i)⟩
def SmallFactor (F : R) := F ∈ boxSpace slots Ω 88021 28892 limits
theorem small_var (h : SmallFactor F) (i : Fin 5) : degreeOf i F < p7000 := by
  obtain ⟨hx,_,hs⟩ := (box_mem slots).mp h
  have h₁ := hs 0
  have h₂ := hs 1
  rw [seed_wt] at h₁ h₂
  change degreeOf 3 F ≤ 3611999 at h₁
  change degreeOf 4 F ≤ 277199 at h₂
  apply Nat.lt_of_le_of_lt _ (show 3611999 < p7000 by decide)
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  have he := (Finset.le_sup (f:=jetF slots) hd).trans hx
  change d 0+d 1+d 2 ≤ 88021 at he
  have hv := MvPolynomial.degreeOf_le_iff.mp h₁ d hd
  have hw := MvPolynomial.degreeOf_le_iff.mp h₂ d hd
  fin_cases i
  · change d 0 ≤ _; omega
  · change d 1 ≤ _; omega
  · change d 2 ≤ _; omega
  · exact hv
  · exact hw.trans (by decide)
theorem small_deriv (h : SmallFactor F) (hi : degreeOf i₀ F ≠ 0) : pderiv i₀ F ≠ 0 := by
  apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff Ω p7000]
  exact fun hd => (small_var h i₀).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd)
theorem factor_deriv (h : SmallFactor F) (hp : Prime F) : ∃ i, pderiv i F ≠ 0 := by
  by_contra! hh
  have hzero : F.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact small_deriv h (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hh i)
  have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp hzero
  have hn : F.coeff 0 ≠ 0 := fun h => hp.ne_zero (by rw [he,h,map_zero])
  apply hp.not_unit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
def Fixed (F : R) := degreeOf 3 F = 0 ∧ degreeOf 4 F = 0
theorem Fixed.deriv (h : Fixed F) (i : Fin 5) : Fixed (pderiv i F) :=
  ⟨Nat.eq_zero_of_le_zero ((deriv_degree 3 i F).trans h.1.le),
    Nat.eq_zero_of_le_zero ((deriv_degree 4 i F).trans h.2.le)⟩
theorem moving_deriv (q : Weigh N G C) (h : SmallFactor F) (hn : ¬ Fixed F) :
    ∃ i, pderiv i F ≠ 0 ∧ N.w i = C := by
  by_cases h₃ : degreeOf 3 F = 0
  · exact ⟨4,small_deriv h (fun h₄ => hn ⟨h₃,h₄⟩),q.second⟩
  exact ⟨3,small_deriv h h₃,q.first⟩
end Iris71.Geo
end
end

/- AtlasFixed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
local notation "BaseJet" => MvPolynomial (Fin 3) Ω
local notation "embed" => (rename (xSlot slots) : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
theorem jet_inj : Function.Injective (xSlot slots) :=
  fun _ _ he => Sum.inl.inj (slots.injective he)
theorem Fixed.of_jet (h : Fixed F) : ∃ f : BaseJet, embed f = F := by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ jet_inj
  intro i hi
  have hh := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact (hh h.1).elim
  · exact (hh h.2).elim
theorem fixed_jet (f : BaseJet) : Fixed (embed f) := by
  have he (i : Fin 5) (hi : ∀ j, xSlot slots j ≠ i) : degreeOf i (embed f) = 0 := by
    by_contra hn
    obtain ⟨j,_,h⟩ := MvPolynomial.mem_vars_rename _ _
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
    exact hi j h
  exact ⟨he 3 (by intro j;fin_cases j <;> decide),he 4 (by intro j;fin_cases j <;> decide)⟩
theorem jet_axis (hp : Parent P true) : jetIdeal P = ⊥ := by
  have hd : dim (jetIdeal P) = 3 := hp.jets
  exact (prime_eq_of_dim (show (⊥ : Ideal BaseJet).IsPrime from inferInstance)
    (hp.prime.comap embed).ne_top bot_le (by rw [dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
theorem Fixed.linked (hf : Fixed F) (h₀ : F ≠ 0) (hp : Parent P axis)
    (hm : F ∈ P) : axis = false := by
  cases axis
  · rfl
  obtain ⟨f,rfl⟩ := hf.of_jet
  have he : f ∈ jetIdeal P := hm
  rw [jet_axis hp,Ideal.mem_bot] at he
  exact False.elim (h₀ (by rw [he,map_zero]))
theorem Fixed.dvd (hf : Fixed F) (hF : Prime F) (hp : Parent P axis)
    (hm : F ∈ P) (h : Fixed H) (hh : H ∈ P) : F ∣ H := by
  obtain rfl := hf.linked hF.ne_zero hp hm
  have hd : dim (jetIdeal P) = 2 := hp.jets
  obtain ⟨g,hg,he⟩ := prime_view hp.prime jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  have hx (y : R) (hy : Fixed y) (hi : y ∈ P) : embed g ∣ y := by
    obtain ⟨f,rfl⟩ := hy.of_jet
    have hf' : f ∈ P.comap embed := hi
    rw [he,Ideal.mem_span_singleton] at hf'
    exact map_dvd embed hf'
  exact ((hF.irreducible.dvd_iff.mp (hx F hf hm)).resolve_left hg.not_isUnit).dvd.trans (hx H h hh)
theorem Fixed.bound (q : Weigh N G C) (hf : Fixed F) (hF : Prime F)
    (hs : SmallFactor F) (hp : Parent P axis) : van N P F ≤ G := by
  by_contra! ht
  have hm := (van_pos N hp.prime hF.ne_zero).mp ((Nat.zero_le _).trans_lt ht)
  obtain ⟨i,hi⟩ := factor_deriv hs hF
  have hd := (van_pos N hp.prime hi).mp
    ((Nat.sub_pos_of_lt ((q.high i).trans_lt ht)).trans_le (van_partial N hp.prime hF.ne_zero hi))
  have hu := hf.dvd hF hp hm (hf.deriv i) hd
  exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu hi)
end Iris71.Geo
end
end

/- AtlasFixedJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
abbrev JetRing := MvPolynomial (Fin 3) Ω
abbrev fromJet : JetRing →ₐ[Ω] R := rename (xSlot slots)
abbrev jetCarry := carry fromJet
structure JetLaw (P : Ideal R) (f : JetRing) (b a : ℕ) : Prop where
  prime : Prime (fromJet f)
  equation : jetIdeal P = Ideal.span {f}
  first : ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,S] = b * mixed (jetIdeal P) [u,v]
  second : ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,T] = a * mixed (jetIdeal P) [u,v]
theorem JetLaw.mem {m n : ℕ} (q : JetLaw P f m n) : fromJet f ∈ P := by
  change f ∈ jetIdeal P
  rw [q.equation];exact Ideal.mem_span_singleton_self _
theorem JetLaw.test {m n : ℕ} (q : JetLaw P f m n) (hp : Parent P false)
    (h : Fixed F) : F ∈ P ↔ fromJet f ∣ F := by
  exact ⟨(fixed_jet f).dvd q.prime hp q.mem h,fun hd => P.mem_of_dvd hd q.mem⟩
theorem mixed_fibre (hp : P.IsPrime) (hd : dim P = 3) (hi : dim (jetIdeal P) = 2)
    (hU : Good U) : ∃ b : ℕ, ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,U] = b * mixed (jetIdeal P) [u,v] := by
  obtain ⟨b,hb⟩ := growth_projection hp fromJet (by change dim P ≤ dim (jetIdeal P)+1;rw [hd,hi]) hU
  refine ⟨b,fun u v hu hv => ?_⟩
  have hl : ProperList [u,v] :=
    ((show ProperList [] by simp [ProperList]).cons hv).cons hu
  have hx := hb _ hl (show dim (jetIdeal P) ≤ 2 from hi.le)
  have h₁ : Good (jetCarry u) := carry_good fromJet hu
  have h₂ : Good (jetCarry v) := carry_good fromJet hv
  rw [mixed_perm (I:=P) ((repeat_pair h₂ hU).cons h₁) hd.le
    (((List.Perm.swap U (jetCarry v) []).cons (jetCarry u)).trans
      (List.Perm.swap U (jetCarry u) [jetCarry v]))]
  exact hx
theorem jet_law (hp : Parent P false) : ∃ f b a, JetLaw P f b a := by
  have hd : dim (jetIdeal P) = 2 := hp.jets
  obtain ⟨f,hf,he⟩ := prime_view hp.prime jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  obtain ⟨b,hb⟩ := mixed_fibre hp.prime hp.size hd S_good
  obtain ⟨a,ha⟩ := mixed_fibre hp.prime hp.size hd T_good
  exact ⟨f,b,a,hf,he,hb,ha⟩
end Iris71.Geo
end
end

/- AtlasJetCarry71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
abbrev jetBox : Submodule Ω JetRing := paddedBox threeSlots Ω (rest orderBoth limits)
theorem jet_weight (f : JetRing) : wt (jetF slots) (fromJet f) = wt (jetF threeSlots) f := by
  rw [fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  simp only [jetF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
  rfl
theorem jet_index_weight (f : JetRing) : wt (idxF slots) (fromJet f) = wt (idxF threeSlots) f := by
  rw [fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  simp only [idxF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
  rfl
theorem fromJet_mem (f : JetRing) (m w : ℕ) :
    fromJet f ∈ boxSpace slots Ω m w ![0,0] ↔
    f ∈ boxSpace threeSlots Ω m w (fun _ => 0) := by
  rw [box_mem slots,box_mem threeSlots,jet_weight,jet_index_weight]
  have hx : ∀ i : Fin 2, wt (seedF slots i) (fromJet f) ≤ ![0,0] i := by
    intro i
    rw [seed_wt]
    fin_cases i
    · exact (fixed_jet f).1.le
    · exact (fixed_jet f).2.le
  simp [hx]
theorem zero_seeds (h : F ∈ boxSpace slots Ω i j ![0,0]) : Fixed F := by
  have hs := ((box_mem slots).mp h).2.2
  have h₃ := hs 0
  have h₄ := hs 1
  rw [seed_wt] at h₃ h₄
  exact ⟨Nat.eq_zero_of_le_zero h₃,Nat.eq_zero_of_le_zero h₄⟩
theorem carry_box (m w : ℕ) : jetCarry (boxSpace threeSlots Ω m w (fun _ => 0)) =
    boxSpace slots Ω m w ![0,0] := by
  ext F
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (fromJet_mem f m w).mpr hf
  intro hF
  obtain ⟨f,rfl⟩ := (zero_seeds hF).of_jet
  exact ⟨f,(fromJet_mem f m w).mp hF,rfl⟩
theorem jet_box_eq : jetCarry jetBox = «Y» := by
  rw [«Y»,← carry_box]
  congr 1
  unfold jetBox paddedBox
  congr 1
  funext i
  exact Fin.elim0 i
end Iris71.Geo
end
end

/- AtlasFixedArea71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
variable {m : ℕ}
theorem jet_box_good : Good jetBox := padded_good ..
theorem jet_area_eq (hf : f ≠ 0) :
    mixed (Ideal.span {f}) [jetBox,jetBox] = 88024^2 * staticFee slots (fromJet f) := by
  have hs : Sharp jetBox (envelope threeSlots f) f :=
    box_sharp threeSlots (D:=88024) (m:=14448) (by decide) _ hf
  have he : price threeSlots jetBox 2 f = mixed (Ideal.span {f}) [jetBox,jetBox] := by
    unfold price mixed
    rw [hs.symbol (n:=2) (padded_ample threeSlots Ω (rest orderBoth limits)) jet_box_good (envelope_good ..) (by rw [dim_zero_ideal];decide)]
    rfl
  rw [←he,staticFee,jet_weight,jet_index_weight]
  have hu := unit3 (E:=threeSlots) (rest orderBoth limits) hf
  rw [Multi.normalized,base_mass,Dual.V,spaceVolume] at hu
  unfold jetBox
  linarith only [hu]
theorem JetLaw.degreeI_eq (q : JetLaw P f m n) :
    degreeI P = (m:ℚ) * staticFee slots (fromJet f) := by
  have hf : f ≠ 0 := fun h => q.prime.ne_zero (by rw [h,map_zero])
  have h := q.first _ _ jet_box_good jet_box_good
  rw [jet_box_eq,q.equation,jet_area_eq hf] at h
  rw [degreeI,h]
  ring
theorem JetLaw.degreeJ_eq (q : JetLaw P f m n) :
    degreeJ P = (n:ℚ) * staticFee slots (fromJet f) := by
  have hf : f ≠ 0 := fun h => q.prime.ne_zero (by rw [h,map_zero])
  have h := q.second _ _ jet_box_good jet_box_good
  rw [jet_box_eq,q.equation,jet_area_eq hf] at h
  rw [degreeJ,h]
  ring
end Iris71.Geo
end
end

/- IrisGeoDirectFixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C Z₀ J : Ideal R} {F : R} {d : ℕ}
local notation "v" => MvPolynomial.X
abbrev PairRing := MvPolynomial (Fin 2) Ω
abbrev fromPair : PairRing →ₐ[Ω] R := rename pairVar
theorem pair_inj : Function.Injective pairVar := by intro i j;fin_cases i <;> fin_cases j <;> decide
theorem pair_excludes (f : PairRing) (i : Fin 5) (hi : 2 ≤ i) :
    degreeOf i (fromPair f) = 0 := by
  by_contra h
  obtain ⟨j,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  subst i
  fin_cases j <;> revert hi <;> decide
theorem moving_full (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F) : PairFull Z₀ := by
  apply bot_unique
  intro f hf
  rw [Ideal.mem_bot]
  by_contra hn
  have h₁ := (q.test (fromPair f) (pair_excludes f 2 le_rfl)).mp hf
  have h₂ := var_dvd 4 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
  rw [pair_excludes f 4 (by decide)] at h₂
  exact (not_le_of_gt hb) h₂
theorem fixed_dimension (hp : C.IsPrime) (he : pEquation ∈ C) (hs : ¬ Nonconstant C 3) :
    dim (jetIdeal C) = dim C := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  obtain ⟨d,hd⟩ := not_forall_not.mp (graph_fourth he hs)
  let e : R →ₐ[Ω] JetRing := aeval ![v 0,v 1,v 2,MvPolynomial.C c,MvPolynomial.C d]
  let f := geomPoint C
  have hf (g : R) : g ∈ C ↔ f g = 0 := by
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (fun I => g ∈ I) (ker_geomPoint C).symm)
  have hh : (f.comp fromJet).comp e = f := by
    ext i
    unfold e
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
    fin_cases i
    · exact congrArg f (rename_X _ _)
    · exact congrArg f (rename_X _ _)
    · exact congrArg f (rename_X _ _)
    · rw [hf,map_sub,sub_eq_zero] at hc
      exact (congrArg f (rename_C _ _)).trans hc.symm
    rw [hf,map_sub,sub_eq_zero] at hd
    exact (congrArg f (rename_C _ _)).trans hd.symm
  have heq : (jetIdeal C).comap e = C := by
    ext g
    change fromJet (e g) ∈ C ↔ _
    rw [hf,hf]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hh g))
  have hv := dim_pullback e (hp.comap fromJet)
  rw [show (C.comap fromJet).comap e = C from heq] at hv
  exact (dim_pullback fromJet hp).antisymm hv
theorem pair_transfer (h : jetIdeal J = jetIdeal C) : J.comap fromPair = C.comap fromPair := by
  let e := rename (![0,1] : Fin 2 → Fin 3) (R:=Ω)
  have he : fromJet.comp e = fromPair := by
    ext i
    unfold e
    rw [AlgHom.comp_apply,rename_X,fromJet,rename_X,fromPair,rename_X]
    fin_cases i <;> rfl
  rw [← he]
  exact congrArg (fun I : Ideal JetRing => I.comap e) h
theorem static_drop (h : Parent Z₀ false) (h₀ : PairFull Z₀) (hp : C.IsPrime) (hl : Z₀ ≤ C)
    (hs : ¬ PairFull C) : dim (jetIdeal C) ≤ 1 := by
  have ht : jetIdeal Z₀ < jetIdeal C := by
    refine lt_of_le_of_ne (fun _ hx => hl hx) ?_
    intro he
    exact hs ((pair_transfer he).symm.trans h₀)
  have he := dim_strict (h.prime.comap fromJet) ht (hp.comap fromJet).ne_top
  change dim (jetIdeal C) < dim (jetIdeal Z₀) at he
  have hd : dim (jetIdeal Z₀) = 2 := h.jets
  omega
theorem static_slice (h : Parent Z₀ false) (h₀ : PairFull Z₀) (hp : C.IsPrime) (hl : Z₀ ≤ C)
    (hs : ¬ PairFull C) (hv : J.IsPrime) (hd : dim J = 1) (hj : C ≤ J)
    (he : pEquation ∈ J) (hs' : ¬ Nonconstant J 3) :
    C.comap fromPair = J.comap fromPair := by
  apply pair_transfer
  refine prime_eq_of_dim (hp.comap fromJet) (hv.comap fromJet).ne_top (fun _ hx => hj hx) ?_
  rw [show dim (jetIdeal J) = 1 from (fixed_dimension hv he hs').trans hd]
  exact static_drop h h₀ hp hl hs
end Iris71.Geo.Flow
end
end

/- IrisGeoStaticPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {J : Ideal R} {i : Fin 2}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
theorem pair_width (f : PairRing) : planeX (fromPair f) = f.totalDegree := by
  rw [planeX,fromPair,wt,support_rename_of_injective pair_inj,Finset.sup_image,totalDegree]
  apply Finset.sup_congr rfl
  intro m hm
  have hh : Finsupp.mapDomain pairVar m 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le
    rw [fromPair,support_rename_of_injective pair_inj]
    exact Finset.mem_image_of_mem _ hm
  change Finsupp.mapDomain pairVar m (pairVar 0)+Finsupp.mapDomain pairVar m (pairVar 1)+
    Finsupp.mapDomain pairVar m 2 = m.degree
  rw [Finsupp.mapDomain_apply_of_injective pair_inj,Finsupp.mapDomain_apply_of_injective pair_inj,
      hh,Finsupp.degree_eq_sum,Fin.sum_univ_two,add_zero]
theorem pair_frame : carry fromPair (standard (Fin 2) Ω) ≤ B₁ := by
  rintro _ ⟨f,hf,rfl⟩
  change fromPair f ∈ B₁
  rw [frame,box_mem]
  have hh : planeX (fromPair f) ≤ 1 := by
    rw [pair_width];simpa [standard,mem_restrictTotalDegree] using hf
  refine ⟨hh,?_,?_⟩
  · apply Finset.sup_le
    intro m hm
    have hu := (Finset.le_sup (f:=jetF slots) hm).trans hh
    have hv := degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le _ hm
    change m 0+m 1+m 2 ≤ 1 at hu
    change m 1+2*m 2 ≤ 1
    omega
  intro j
  rw [seed_wt]
  fin_cases j
  · exact (pair_excludes f 3 (by decide)).le
  exact (pair_excludes f 4 (by decide)).le
theorem pair_dim (h : J.IsPrime) (hd : dim J = 1) (hv : Nonconstant J (pairVar i)) :
    dim (J.comap fromPair) = 1 := by
  have hm := (dim_pullback fromPair h).trans hd.le
  by_contra hn
  have hz : dim (J.comap fromPair) = 0 := by omega
  let T := PairRing ⧸ J.comap fromPair
  let : (J.comap fromPair).IsPrime := h.comap _
  let : Module.Finite Ω T := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
  let f := Ideal.Quotient.mkₐ Ω (J.comap fromPair)
  obtain ⟨a,ha⟩ := closed_const (IsIntegral.of_finite Ω (f (v i))).isAlgebraic
  have hh : v i-MvPolynomial.C a ∈ J.comap fromPair := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ha
  apply hv a
  rwa [Ideal.mem_comap,fromPair,map_sub,rename_X,rename_C] at hh
theorem pair_equation (h : J.IsPrime) (hd : dim J = 1)
    (hv : Nonconstant J 0 ∨ Nonconstant J 1) :
    ∃ f : PairRing, fromPair f ≠ 0 ∧ f ∈ J.comap fromPair ∧
      (planeX (fromPair f):ℚ) ≤ mixed J [B₁] := by
  have hi : dim (J.comap fromPair) = 1 := by
    rcases hv with hv|hv
    · exact pair_dim (i:=0) h hd hv
    exact pair_dim (i:=1) h hd hv
  obtain ⟨f,hf,he⟩ := prime_view h pair_inj
    (show dim (J.comap fromPair)+1 = Fintype.card (Fin 2) by rw [hi];decide)
  have hh : J.comap fromPair = Ideal.span {f} := he
  have hn : f ≠ 0 := fun hz => hf.ne_zero (by simp [hz])
  refine ⟨f,hf.ne_zero,by rw [hh];exact Ideal.mem_span_singleton_self _,?_⟩
  have hu := ordinary_deg (J.comap fromPair)
  rw [deg,hi,List.replicate_succ,List.replicate_zero,hh,affineDegree_span_singleton hn] at hu
  obtain ⟨d,hp,hm⟩ := projection_degree h fromPair (hd.trans hi.symm)
  have hb := hm [standard (Fin 2) Ω] (by simpa [ProperList] using standard_good (Fin 2) Ω) (by simp [hi])
  rw [List.map_cons,List.map_nil,hh,hu] at hb
  rw [pair_width]
  apply le_trans _ (mixed_mono (by simp [ProperList]) hd.le
    (carry_good fromPair (standard_good _ _)) (frame_good ..) pair_frame)
  rw [hb]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hp)
end Iris71.Geo.Flow
end
end
end Twice
