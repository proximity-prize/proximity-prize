-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High033

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasLensControl71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
abbrev π := generic l₀.e Ω
abbrev image (P : Ideal R) := P.map l₀.π
abbrev D := paddedBox l₀.u Fν l₀.lim
abbrev W := spaceMass (l₀.n+2) l₀.lim
structure Compatible (Q : Motion) (E : ℚ) : Prop where
  size : Q.dim = l₀.n + 2
  heavy : Q.E = E
  volume : Q.V = Dual.V
  threshold : Q.Y ≤ l₀.coeff * topRate
  staticCost : E * Dual.V ≤ Q.C * l₀.coeff
def Screen (Q : Motion) (P : Ideal R) := ∃ F d, PlaneLaw P F d ∧ Q.Y ≤ l₀.magnitude F
theorem direct : Restriction l₀.π := restricted l₀.e Ω
theorem prime (hp : Parent P axis) : (l₀.image P).IsPrime :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).1
theorem center (hp : Parent P axis) : (l₀.image P).comap l₀.π = P :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).2
theorem dim_eq (hp : Parent P axis) : dim (l₀.image P) = l₀.n := by
  have he := generic_dimension l₀.e hp.prime (l₀.primary hp)
  rw [hp.size] at he
  have := l₀.add
  unfold image π
  omega
theorem probe (q : Weigh N G C) (hp : Parent P axis) :
    Nonempty (Probe N l₀.π (l₀.image P) (l₀.n+2) (normal2 axis G C)) := by
  have ha := l₀.add
  obtain ⟨p,_⟩ := q.parent l₀.direct (l₀.prime hp) (n:=l₀.n+2)
    (r:=Fintype.card ν) (axis:=axis) (by rw [l₀.center hp];exact hp)
    (by rw [l₀.dim_eq hp,l₀.center hp,hp.size];exact ha) (by omega)
  exact ⟨p⟩
theorem cost_nonneg (F : R) : 0 ≤ l₀.magnitude F :=
  (mul_nonneg l₀.positive.le (intrinsic_nn F)).trans (l₀.rel F)
theorem price_eq (h : F ≠ 0) :
    rate l₀.u l₀.D l₀.n l₀.W (l₀.π F) = l₀.magnitude F := by
  have he := l₀.price h
  rw [faceRate,l₀.card,Nat.add_sub_cancel] at he
  exact he
theorem charge_eq (hs : ScaleEq G C E) (hm : l₀.Compatible Q E) (hp : Parent P axis) :
    Atlas71.Multi.charge Q.E Q.V l₀.W C (l₀.bill E axis P) * normal2 axis G C = deg (l₀.image P) l₀.D := by
  rw [Atlas71.Multi.charge,hm.heavy,hm.volume]
  refine Eq.trans ?_ (l₀.degree hs hp)
  unfold Atlas71.Physical.factor
  ring
theorem floor (hm : l₀.Compatible Q E) (h : l₀.Screen Q P) (hF : F ≠ 0) (hP : F ∈ P) :
    Q.Y ≤ l₀.magnitude F ∧ Q.Y * degreeOf 2 F ≤ l₀.magnitude F := by
  have he : Q.Y * degreeOf 2 F ≤ l₀.magnitude F := calc
    _ ≤ l₀.coeff * topRate * degreeOf 2 F := mul_le_mul_of_nonneg_right hm.threshold (Nat.cast_nonneg _)
    _ ≤ l₀.coeff * intrinsic F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (high_factor _) l₀.positive.le
    _ ≤ _ := l₀.rel F
  refine ⟨?_,he⟩
  by_cases hd : degreeOf 2 F = 0
  · obtain ⟨f,d,hf,hc⟩ := h
    exact hc.trans (l₀.dvd ((hf.test F hd).mp hP) hF)
  exact (le_mul_of_one_le_right Q.degree.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)).trans he
theorem axis_control (hm : l₀.Compatible Q E) (h : l₀.Screen Q P)
    (q : Weigh N G C) (hp : Parent P true) (hf : Prime F) (hs : SmallFactor F) :
    (van N P F:ℚ)/C ≤ l₀.magnitude F / Q.Y := by
  by_cases ht : F ∈ P
  · have hc := l₀.floor hm h hf.ne_zero ht
    obtain ⟨f,d,hf',_⟩ := h
    obtain ⟨i,hi⟩ := factor_deriv hs hf
    have hd : jetPlaces.card = dim P := by rw [hp.size];decide
    have hu := Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
      hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
    apply le_trans (b:=((max (degreeOf 2 F) 1:ℕ):ℚ))
    · apply (div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
      rw [mul_comm]
      exact_mod_cast hu
    rw [le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
    exact max_le hc.2 hc.1
  rw [Nat.eq_zero_of_not_pos (mt (van_pos N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
  exact div_nonneg (l₀.cost_nonneg _) Q.degree.le
end Lens
end Iris71.Geo
end
end

/- AtlasLensTargets71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
def Invoices (Q : Motion) (U₀ : Finset κ) (M : κ → Ideal R) (count : κ → ℚ) : Prop :=
  ∀ F : R, Prime F → Fixed F → SmallFactor F →
    staticFee slots F < Q.L → ∀ I ⊆ U₀, (∀ i ∈ I, F ∈ M i) →
    (∑ i ∈ I, count i) ≤ Q.A * staticFee slots F ^ 3
theorem targets (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i)) :
    Nonempty (Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D l₀.W
      w (fun i => normal2 (ax i) G C)) := by
  refine ⟨⟨l₀.direct,hs.pos,hm.size,fun i => (l₀.probe q (hp i)).some,fun i _ => l₀.dim_eq (hp i),?_,?_,?_⟩⟩
  · intro i hi j hj he
    exact hn hi hj ((l₀.center (hp i)).symm.trans ((congrArg (Ideal.comap l₀.π) he).trans (l₀.center (hp j))))
  · intro i hi
    rw [hw i hi];exact l₀.nn hs.large (hp i)
  intro i hi
  rw [hw i hi]
  exact (l₀.charge_eq hs hm (hp i)).le
theorem static_bound (hm : l₀.Compatible Q E) (F : R) :
    Q.E * staticFee slots F ≤ Q.C * l₀.magnitude F := by
  rw [hm.heavy]
  calc
    _ = E * Dual.V * intrinsic F := by rw [intrinsic,Dual.V];ring
    _ ≤ Q.C * l₀.coeff * intrinsic F := mul_le_mul_of_nonneg_right hm.staticCost (intrinsic_nn _)
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (l₀.rel _) Q.constant.le
theorem order_eq (q : Parent P axis) (F : R) :
    (van N ((l₀.image P).comap l₀.π) F:ℚ)/C = (van N P F:ℚ)/C := by rw [l₀.center q]
theorem fixed_bill (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i) (hc : Invoices Q U₀ M count)
    (hf : Prime F) (hh : Fixed F) (hb : SmallFactor F) :
    Q.Factor U₀ w count (orders N l₀.π (fun i => l₀.image (M i)) C F) (l₀.magnitude F) := by
  let I := U₀.filter (fun i => F ∈ M i)
  refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
    fun ht => hc F hf hh hb ht I (filter_subset _ _) (fun i h => (mem_filter.mp h).2),
    l₀.static_bound hm F,?_⟩)
  rw [mul_sum,show I = U₀.filter (fun i => F ∈ M i) from rfl,Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  rw [Multi.orders,l₀.center (hp i)]
  split
  · rw [mul_comm Q.E]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),← hs.ratio]
    exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
  next he =>
    rw [Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
      Nat.cast_zero,zero_div,mul_zero]
theorem touching (q : Weigh N G C) (hp : Parent P false) : Touch N l₀.π (l₀.image P) C := by
  obtain ⟨f,hf,hd⟩ := (show OneLight P from hp.light)
  rw [Touch,l₀.center hp]
  rcases hd with hd|hd
  · exact ⟨f,hf,3,q.first,hd⟩
  · exact ⟨f,hf,4,q.second,hd⟩
end Lens
end Iris71.Geo
end
end

/- AtlasLensFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem volume_eq (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    d₀ 0 = l₀.W := p.volume
theorem layer_ne (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    N.V j₀ ≠ ⊥ := by
  intro he
  have h : liftSystem Fν l₀.π (N.V j₀) = ⊥ := by simp [liftSystem,he]
  apply p.pos
  rw [h]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
theorem per_factor (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 11000 3608 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π (N.V j₀)), l₀.π F ∣ f) :
    Q.Factor U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e (l₀.layer_ne p) hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_bill q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_control hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
end Lens
end Iris71.Geo
end
end

/- AtlasLensSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem layer (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 11000 3608 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.Layer ℕ U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_motion p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_factor q hs hm p hbox hp hl h.some hc)
theorem Invoices.lift (hc : Invoices Q U₀ M count) {I : Finset κ} (hi : I ⊆ U₀) :
    Invoices Q I.attach (fun j => M j) (fun j => count j) := by
  intro F hf hh hb hl S hS hs
  have h := hc F hf hh hb hl (S.image Subtype.val)
    (by intro i h;obtain ⟨k,_,rfl⟩ := mem_image.mp h;exact hi k.property)
    (by intro i h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact hs k hk)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h
theorem source (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 11000 3608 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) : Q.Source ℕ rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_⟩
  intro I hI _ i hi hR
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hR
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.Layer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.layer (M:=fun k : J => M k) (ax:=fun k => ax k) q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (hc.lift hU) (fun k _ => (hp' k).2.2.2)
end Lens
end Iris71.Geo
end
end

/- AtlasPaneSum71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment (E b r : ℚ) (P : Ideal R) (k : ℕ) := share b k r (p.cost E P k)
theorem pay_nn (hs : 0 < E) (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : Child P k) :
    0 ≤ p.payment E b r P k := by
  have := p.child_nonneg hs hp
  unfold payment share
  split <;> positivity
theorem coarse (q : Weigh N G C) (hs : ScaleEq G C E) (hz : 0 ≤ z) (hs' : 0 < s)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (f i))
    (ht : ∀ i ∈ U₀, Early N C (M i) z s (t i)) (hl : ∀ i ∈ U₀, z ≤ t i) :
    CoarseSource rows z s (E*Dual.V) U₀ (fun i => p.actual E (f i) (M i)) t := by
  refine hF.coarse (L:=fun i => p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
    (fun i hi => p.site_parent q hs (hp i hi) (ht i hi)) hl
  intro i hi j hj h
  have h₁ := hp i hi
  have h₂ := hp j hj
  have h₃ := p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
  exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size]))
theorem child_compare (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i)) :
    ∀ i ∈ U₀, ∀ j ∈ U₀, p.image (M i) ≤ p.image (M j) → i = j := by
  intro i hi j hj h
  exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
    (p.child_ind (hp j hj)) h)
theorem pressure (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ s) :
    Pressure rows z s b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) :=
  hF.pressure (L:=fun i => p.image (M i)) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    hs' hb (p.child_compare hn hp) (fun i hi => p.site_child q hs (hp i hi) (ht i hi))
    (fun i hi => (hp i hi).small) hl hr
end Pane
end Iris71.Geo
end
end

/- IrisDualRoot -/
section
namespace Iris71.Dual
structure Step where
  g : ℕ
  v : ℕ
  y : ℕ
def Step.large (a : Step) : Bool :=
  decide ((unit+timesUp 119700000 a.g)*unit ≤ a.v^2)
def Phase.recN (P : Phase) (g : ℕ) := reciprocalN (P.L₂*g)
def Phase.argument (P : Phase) (g h : ℕ) :=
  overUp (timesUp (timesUp g g) h) (P.recN g)
def Step.root (a : Step) (P : Phase) (h : ℕ) : Bool :=
  decide (P.recN a.g = 0 ∨ (P.argument a.g h)^3 * unit ≤ a.y^4)
def Step.top (a : Step) (P : Phase) (h : ℕ) : ℕ :=
  if P.recN a.g = 0 then 187*unit else
    min (187*unit) (timesUp 507000 (timesUp a.g h)+timesUp 138600 a.y)
variable {a : Step} {P : Phase} {z : Entry} {h t y : ℕ}
theorem Step.large_bound (hv : a.large = true) :
    1+val 119700000 * val a.g ≤ (val a.v)^2 := by
  apply le_trans (add_le_add le_rfl (le_timesUp _ _))
  rw [← val_unit, ← val_add]
  have h' := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true hv)
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  push_cast
  linarith only [h']
theorem root_bound (hv : t^3 * unit ≤ y^4) : (val t)^3 ≤ (val y)^4 := by
  have h' := Nat.cast_le (α := ℚ) |>.mpr hv
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  linarith only [h']
theorem Phase.recN_bound (P : Phase) (g : ℕ) :
    val (P.recN g) ≤ reciprocal (P.L₂*val g) :=
  reciprocalN_le (val_scale _ _).ge
theorem Phase.argument_bound (P : Phase) (g h : ℕ) (hu : 0 < P.recN g) :
    val g ^2 * val h / reciprocal (P.L₂*val g) ≤ val (P.argument g h) := by
  have hn := P.recN_bound g
  apply (div_le_iff₀ ((val_pos hu).trans_le hn)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (val_nn _))
  apply le_trans _ (le_overUp _ hu)
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem Step.top_bound (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : z.N ≤ val (a.top P h) := by
  have hn : z.N ≤ val (187*unit) := by rw [val_whole]; norm_num; exact hz.limit
  unfold top
  split
  · exact hn
  rename_i he
  rw [val_min,val_add]
  refine le_min hn ?_
  have hp : 0 < P.recN a.g := Nat.pos_of_ne_zero he
  have hx := (val_pos hp).trans_le (P.recN_bound _)
  have hy := root_bound ((of_decide_eq_true hu).resolve_left he)
  have ht : (val a.g ^ 2 * val h / reciprocal (P.L₂ * val a.g)) ^ 3 ≤ val a.y ^ 4 :=
    (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
      (P.argument_bound _ _ hp) _).trans hy
  apply le_trans (hb _ hg _ hh hx _ (val_nn a.y) ht)
  rw [mul_assoc]
  exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
theorem Step.sleeping_price (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : Price z (val 0) (val 0) (val (a.top P h)) :=
  ⟨by simpa using hz.front, by simpa using hz.reverseHalf, top_bound hz hb hg hh hu⟩
end Iris71.Dual
end

/- IrisDualProjected -/
section
namespace Iris71.Dual
def Phase.projectN (P : Phase) (W : Window) (d c : ℕ) :=
  P.payoutN W.r (P.directN W.r (timesUp 101000000 d) c)
variable {P : Phase} {W : Window} {z : Entry} {a : Step} {c d g : ℕ} {D : ℚ → ℚ}
theorem Phase.Projected.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < c) (hh : z.H ≤ val c) (hq : P.Projected z D)
    (hd : Active z (val W.r) → 0 < D (val W.r) ∧ D (val W.r) ≤ val d) :
    val (P.projectN W d c) * z.N ≤ z.Q := by
  apply Phase.Paid.localBound hp (hq _ hh) hz hi
  intro ht
  obtain ⟨hl,hr⟩ := hd ht
  exact P.directN_le W.r (mul_pos (val_pos (by decide)) hl)
    ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc
theorem Phase.Projected.low (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.C) (hg : z.G ≤ val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x)) :
    val (P.projectN W (lowDegreeN g) W.C) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hi.front (fun _ => ⟨lowDegree_pos _,lowDegreeN_bound g⟩)
theorem Phase.Projected.high (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H)
    (hg : z.G ≤ val g) (hx : 0 < val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => jetDegree x)) :
    val (P.projectN W (jetDegreeN g) W.H) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hh (fun _ => ⟨jetDegree_pos hx,jetDegreeN_bound g⟩)
theorem Phase.LargePaid.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H) (hg : z.G ≤ val a.g) (hx : 0 < val a.g)
    (hv : a.large = true) (hq : P.LargePaid z) :
    val (P.projectN W (invDegreeN a.g W.r a.v) W.H) * z.N ≤ z.Q := by
  apply (hq _ hg _ (val_nn _) (Step.large_bound hv)).bound hp hi hz hc hh
  intro ht
  have hr : 0 < W.r := Nat.pos_of_ne_zero fun h =>
    ht.2.1.ne' (by rw [h,val_zero])
  exact ⟨lt_of_lt_of_le (jetDegree_pos hx) (le_max_left _ _),invDegreeN_bound _ _ hr⟩
theorem floor_half {l b : ℕ} {x u : ℚ} (hl : val l ≤ x)
    (hv : x/2 ≤ u) (hb : u ≤ val b) :
    l ≤ 2*b ∧ u-x/2 ≤ val (b-l/2) := by
  constructor
  · apply val_le.mp
    rw [val_scale]
    norm_num
    linarith only [hl,hv,hb]
  · rw [val_ramp]
    apply le_max_of_le_right
    linarith only [hl,hb,val_half l]
end Iris71.Dual
end

/- IrisDualLow -/
section
namespace Iris71.Dual
open Certificate
def Score.low (s : Score) (P : Phase) (W : Window) (l g : ℕ) : Bool :=
  let u := P.lowRateN g
  let q := P.projectN W (lowDegreeN g) W.C
  let back := fun n r => s.direct P .back l u W.C n r q
  s.direct P .base l u W.C 320000000 0 q &&
    (if l ≤ W.g then s.direct P .weak l u (min W.C W.h) (187*unit) 0 q else true) &&
    (if l ≤ 2*W.H then s.direct P .front l u W.H (187*unit) 0 q &&
      back (2*unit) 270000000 && back 1650000000 1190000000 &&
      back (124*unit) (35*unit) && back (187*unit) (97*unit) else true)
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {l g n ρ : ℕ}
theorem Score.low_sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hl : val l ≤ z.G) (hg : z.G ≤ val g) (hcase : LowCase z.family n ρ)
    (hb : ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val n))
    (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x))
    (hs : (w.atTime p W.t).low P W l g = true) :
    z.N ≤ w.charge p z := by
  have hq' := Phase.Projected.low hp hi hz.toBasic hc hg hq
  have hb' := (hb _ hg).round hz.samples (P.lowRateN_bound _) le_rfl
  unfold low at hs
  dsimp only at hs
  obtain ⟨h₀₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h₀₁
  have side := fun h : l ≤ 2*W.H => by
    rw [ite_eq_left h] at h₂
    simp only [Bool.and_eq_true] at h₂
    exact h₂
  have back := fun hf : z.family = .back =>
    side (floor_half hl hz.reverseHalf
      (show z.J ≤ val W.H by simpa [Entry.sJ,hf,Family.strongJ] using hi.J)).1
  generalize hf : z.family = f at hcase
  cases hcase with
  | medium =>
    have hG : z.G ≤ val W.g := by simpa [Entry.g,hf,Family.useG] using hi.g
    have hH : z.H ≤ val W.h := by simpa [Entry.h,hf,Family.useH] using hi.h
    rw [ite_eq_left (val_le.mp (hl.trans hG))] at h₁
    exact direct_sound hb' hz hf (by rw [val_min]; exact le_min hi.front hH) hl hq' hi.right h₁
  | front =>
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    exact direct_sound hb' hz hf hH hl hq' hi.right (side (floor_half hl hz.front hH).1).1.1.1.1
  | cheap => exact direct_sound hb' hz hf hi.front hl hq' hi.right h₀
  | first => exact direct_sound hb' hz hf hi.front hl hq' hi.right (back hf).1.1.1.2
  | second => exact direct_sound hb' hz hf hi.front hl hq' hi.right (back hf).1.1.2
  | third => exact direct_sound hb' hz hf hi.front hl hq' hi.right (back hf).1.2
  | last => exact direct_sound hb' hz hf hi.front hl hq' hi.right (back hf).2
end Iris71.Dual
end

/- IrisDualHigh -/
section
namespace Iris71.Dual
open Certificate
def Score.high (s : Score) (P : Phase) (W : Window) (l : ℕ) (a : Step) : Bool :=
  if l ≤ W.G ∧ l ≤ 2*W.H then
    let h := W.H-l/2
    let q := P.projectN W (invDegreeN a.g W.r a.v) W.H
    a.large && a.root P h &&
      s.direct P .full l (P.properRateN a.g) W.H (187*unit) 0
        (P.projectN W (jetDegreeN a.g) W.H) &&
      s.direct P .full l («over» unit (graphCostN a.g h)) W.H (187*unit) 0 q &&
      s.direct P .full l 0 W.H (a.top P h) 0 q
  else true
def Step.check (a : Step) (s : Score) (P : Phase) (W : Window) (l : ℕ) :=
  s.low P W l a.g && s.high P W l a
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {a : Step} {l : ℕ}
theorem Price.round_zero {x : ℚ} {u : ℕ} (h : Price z x 0 187)
    (hn : 0 ≤ z.N) (hu : val u ≤ x) : Price z (val u) (val 0) (val (187*unit)) := by
  have hr : Price z x 0 (val (187*unit)) := by rw [val_whole]; norm_num; exact h
  exact hr.round hn hu val_zero.le
theorem Step.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val l ≤ z.G)
    (hx : 0 < z.G) (hg : z.G ≤ val a.g) (hr : Linked P z)
    (hs : a.check (w.atTime p W.t) P W l = true) :
    z.N ≤ w.charge p z := by
  have hx' := hx.trans_le hg
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hs
  have high := fun hf : z.family = .full => by
    have hG : z.G ≤ val W.G := by simpa [Entry.sG,hf,Family.strongG] using hi.G
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    have hJ : z.J ≤ val W.H := by simpa [Entry.sJ,hf,Family.strongJ] using hi.J
    obtain ⟨hlt,hh⟩ := floor_half hl hz.front hH
    have hj := (floor_half hl hz.reverseHalf hJ).2
    have hlg := val_le.mp (hl.trans hG)
    rw [Score.high,ite_eq_left (And.intro hlg hlt)] at h₁
    simp only [Bool.and_eq_true] at h₁
    exact And.intro hH (And.intro hh (And.intro hj h₁))
  cases hr with
  | low hf hb hq => exact Score.low_sound hp hi hz hc hl hg hf hb hq h₀
  | proper hf hb hq =>
    obtain ⟨hH,_,_,⟨⟨⟨_,hs⟩,_⟩,_⟩⟩ := high hf
    have hq' := Phase.Projected.high hp hi hz.toBasic hd hH hg hx' hq
    have hb' := (hb _ hg).round_zero hz.samples (P.properRateN_bound _)
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | graph hf hb hq =>
    obtain ⟨hH,hh,_,⟨⟨⟨⟨hv,_⟩,_⟩,hs⟩,_⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := (hb _ hg _ hh).round_zero hz.samples (graphRateN_bound _ hx')
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | dormant hf hb hq =>
    obtain ⟨hH,_,hj,⟨⟨⟨⟨hv,hu⟩,_⟩,_⟩,hs⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := Step.sleeping_price hz hb hg hj hu
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
end Iris71.Dual
end

/- IrisDualPlan -/
section
namespace Iris71.Dual
open Certificate Finset
structure Strip where
  size : ℕ
  step : ℕ → Step
def Strip.left (S : Strip) (i : ℕ) := if i = 0 then 15000000 else (S.step (i-1)).g
def Strip.check (S : Strip) (s : Score) (P : Phase) (W : Window) : Bool :=
  decide (0 < S.size ∧ 2*W.C ≤ (S.step (S.size-1)).g) &&
    allN S.size fun i => (S.step i).check s P W (S.left i)
structure Plan where
  atlas : Atlas
  row : ℕ → ℕ
  strip : ℕ → Strip
  w : Weights
def Plan.check (A : Plan) (P : Phase) (p : Parameters) (D : Catalog) : Bool :=
  decide (0 < P.C) && A.w.free P &&
    allN A.atlas.size fun i =>
      let W := A.atlas.window i
      let s := A.w.atTime p W.t
      decide (0 < W.C ∧ 0 < W.H) && s.small P W && D.axes s P W && (A.strip i).check s P W
def Plan.fits (A : Plan) (b : Bin) (n : ℕ) : Bool :=
  A.atlas.covers b.table A.row && A.w.check b n
structure Bound (P : Phase) (p : Parameters) (D : Catalog) (b : Bin) (n : ℕ) : Prop where
  result : ∀ {ι : Type*} {I : Finset ι} {r : ι → Entry},
    b.table.Valid → Upper I r b.table → Totals p b r I →
    (∀ i ∈ I, (r i).Basic) → (∀ i ∈ I, Local P D (r i)) →
    (∑ i ∈ I, (r i).N) ≤ val n
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {S : Strip} {A : Plan} {D : Catalog} {b : Bin} {n : ℕ}
theorem Strip.cover (hs : 0 < S.size) (hl : val 15000000 ≤ z.G)
    (hu : z.G ≤ val (S.step (S.size-1)).g) :
    ∃ i < S.size, val (S.left i) ≤ z.G ∧ z.G ≤ val (S.step i).g := by
  by_contra! h
  have hh : ∀ i < S.size, val (S.step i).g < z.G := by
    intro i
    induction i with
    | zero => exact fun hi => h _ hi hl
    | succ i ih =>
      intro hi
      exact h _ hi (by simpa [left] using (ih (Nat.lt_of_succ_lt hi)).le)
  exact (hh (S.size-1) (Nat.sub_lt hs (by decide))).not_ge hu
theorem Strip.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val 15000000 ≤ z.G) (hr : Linked P z)
    (hs : S.check (w.atTime p W.t) P W = true) :
    z.N ≤ w.charge p z := by
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true hu
  have hh : z.G ≤ val (2*W.C) := by
    rw [val_scale]
    norm_num
    linarith only [hz.front,hi.front]
  obtain ⟨i,hh',hl',hg⟩ := cover h₀ hl (hh.trans (val_le.mpr h₁))
  exact Step.sound hp hi hz hc hd hl' ((val_pos (by decide)).trans_le hl) hg hr
    (allN_eq.mp hv i hh')
theorem Plan.local_bound (hd : D.valid = true) (ha : A.check P p D = true)
    {i : ℕ} (hi : i < A.atlas.size) (hw : (A.atlas.window i).Inside z)
    (hz : z.Basic) (hc : Local P D z) :
    z.N ≤ A.w.charge p z := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hP,hF⟩ := Bool.and_eq_true_iff.mp h₀
  have hp := of_decide_eq_true hP
  have hm := allN_eq.mp h₁ i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨hh,hj⟩,hs⟩,hx⟩,hl⟩ := hm
  cases hc with
  | free ht hf hq => exact Weights.free_sound hp hF ht hz hf hq
  | small hc hq => exact Score.small_sound hp hw hz hc hq hs
  | axis hc ha => exact Catalog.sound hp hd hw hc ha hx
  | linked hc hg ha => exact Strip.sound hp hw hc hh hj hg ha hl
theorem Plan.sound (hd : D.valid = true) (ha : A.check P p D = true)
    (hc : A.fits b n = true) : Bound P p D b n := by
  obtain ⟨hc',hn⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨?_⟩
  intro ι I r hv hu ht hz hl
  apply ht.bound (Weights.check.sound hn)
  intro z h
  obtain ⟨i,hi,hw⟩ := Atlas.exists_window hc' hv hu hz h
  exact local_bound hd ha hi hw (hz z h) (hl z h)
end Iris71.Dual
end

/- IrisDualSource -/
section
namespace Iris71.Dual
open Certificate Finset
structure Sources (κ : Type*) {ι : Type*} (p : Parameters) (P : Phase) (D : Catalog)
    (I : Finset ι) (r : ι → Entry) (L : Layers (val p.mass)) (Q : ℚ) : Prop where
  basic : ∀ i ∈ I, (r i).Basic
  localBound : ∀ i ∈ I, Local P D (r i)
  total : (∑ i ∈ I, (r i).Q) ≤ Q
  pressure : Pressure L (val 250000) (val p.gap) (val 205000) Q
  sG : Motion.Source κ p.G L I (fun i => (r i).sG) (fun i => (r i).t) (fun i => (r i).N)
  sH : Motion.Source κ p.H L I (fun i => (r i).sH) (fun i => (r i).t) (fun i => (r i).N)
  sJ : Motion.Source κ p.H L I (fun i => (r i).sJ) (fun i => (r i).t) (fun i => (r i).N)
  g : Motion.Source κ p.g L I (fun i => (r i).g) (fun i => (r i).t) (fun i => (r i).N)
  h : Motion.Source κ p.h L I (fun i => (r i).h) (fun i => (r i).t) (fun i => (r i).N)
  H : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).H) (fun i => (r i).t)
  J : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).J) (fun i => (r i).t)
universe u v
variable {κ : Type v} {ι : Type u} {p : Parameters} {P : Phase} {D : Catalog} {I : Finset ι}
variable {r : ι → Entry} {L : Layers (val p.mass)} {Q : ℚ} {b : Bin} {n : ℕ}
theorem Sources.mass (h : Sources κ p P D I r L Q) {f : ι → ℚ} (hf : ∀ i ∈ I, 0 ≤ f i) :
    Mass I f (fun i => (r i).t) (val 250000) (val 6200000) :=
  ⟨hf,fun i hi => (h.basic i hi).time,fun i hi => (h.basic i hi).endTime⟩
theorem Sources.sum_bound (h : Sources κ p P D I r L Q)
    (hs : b.Selected L Q) (hv : Bin.Valid.{u,v,u,v,u,v,u,v,u} b p) (hd : Bound.{u} P p D b n) :
    (∑ i ∈ I, (r i).N) ≤ val n := by
  have g := hv.weakG hs.2 h.g (h.mass h.g.nonneg)
  have h' := hv.weakH hs.2 h.h (h.mass h.h.nonneg)
  have H := hv.coarse hs.2 h.H (h.mass h.H.nonneg)
  have J := hv.coarse hs.2 h.J (h.mass h.J.nonneg)
  apply hd.result hv.grid _ _ h.basic h.localBound
  · exact ⟨hv.strongG hs.2 h.sG,hv.strongH hs.2 h.sH,hv.strongH hs.2 h.sJ,
      g.pref,h'.pref,H.pref,J.pref⟩
  · exact ⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
      ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual
end

/- IrisConfig -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def cfg880G : Motion :=
  ⟨3, (1207 / 66), (179983597752 / 1332089297027), (11003 / 2709), (36206700414444 / 14652982267297), 11,
    (2006432413726830048655425592549063 / 1619704772987686972675200000000000000), (164501967415636676439689 / 9665092800000000000000000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates880G : Rates := ⟨1000000000000000000000, 4061646363971945367294, 2470944122770917811522, 2613873405946097982916, 2228967857251052743192, 1057843996494303242770, 224631283888265255593, 1098025379976391950023⟩
theorem valid880G : rates880G.Valid cfg880G := by
  constructor <;> norm_num [rates880G, cfg880G, rat]
def cfg880H : Motion :=
  ⟨4, (1207 / 66), (179983597752 / 1332089297027), (11003 / 3612), (48275600552592 / 14652982267297), 11,
    (2006432413726830048655425592549063 / 1619704772987686972675200000000000000), (164501967415636676439689 / 5436614700000000000000000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates880H : Rates := ⟨1000000000000000000000, 3046234772978959025470, 2470944122770917811522, 2613873405946097982916, 1253794419703717168046, 1057843996494303242770, 299508378517687007458, 1464033839968522600031⟩
theorem valid880H : rates880H.Valid cfg880H := by
  constructor <;> norm_num [rates880H, cfg880H, rat]
def cfg880g : Motion :=
  ⟨3, (1207 / 66), (179983597752 / 1332089297027), (95307986 / 24914673), (36206700414444 / 14652982267297), 11,
    (2006432413726830048655425592549063 / 1619704772987686972675200000000000000), (164501967415636676439689 / 9665092800000000000000000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates880g : Rates := ⟨1000000000000000000000, 3825375753476676173915, 2470944122770917811522, 2613873405946097982916, 1977187206247680438441, 1057843996494303242770, 224631283888265255593, 1098025379976391950023⟩
theorem valid880g : rates880g.Valid cfg880g := by
  constructor <;> norm_num [rates880g, cfg880g, rat]
def cfg880h : Motion :=
  ⟨4, (1207 / 66), (179983597752 / 1332089297027), (2450346677159 / 822217428564), (48275600552592 / 14652982267297), 11,
    (2006432413726830048655425592549063 / 1619704772987686972675200000000000000), (164501967415636676439689 / 5436614700000000000000000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates880h : Rates := ⟨1000000000000000000000, 2980168738868163265542, 2470944122770917811522, 2613873405946097982916, 1200000147686339105753, 1057843996494303242770, 299508378517687007458, 1464033839968522600031⟩
theorem valid880h : rates880h.Valid cfg880h := by
  constructor <;> norm_num [rates880h, cfg880h, rat]
def cfg1080G : Motion :=
  ⟨3, (404 / 27), (179983597752 / 1332089297027), (11003 / 2709), (2693087907104 / 1332089297027), 11,
    (2444889136429181800960731428825683 / 1619704772987686972675200000000000000), (1072292389553321533339249 / 79257754800000000000000000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates1080G : Rates := ⟨1000000000000000000000, 4061646363971945367294, 2021702233562360076296, 2166492579202104697145, 2228967857251052743192, 1071618037135278514589, 183791112142032734209, 921941624820301018891⟩
theorem valid1080G : rates1080G.Valid cfg1080G := by
  constructor <;> norm_num [rates1080G, cfg1080G, rat]
def cfg1080H : Motion :=
  ⟨4, (404 / 27), (179983597752 / 1332089297027), (11003 / 3612), (10772351628416 / 3996267891081), 11,
    (2444889136429181800960731428825683 / 1619704772987686972675200000000000000), (1072292389553321533339249 / 44582487075000000000000000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates1080H : Rates := ⟨1000000000000000000000, 3046234772978959025470, 2021702233562360076296, 2166492579202104697145, 1253794419703717168046, 1071618037135278514589, 245054816189376978945, 1229255499760401358521⟩
theorem valid1080H : rates1080H.Valid cfg1080H := by
  constructor <;> norm_num [rates1080H, cfg1080H, rat]
def cfg1080g : Motion :=
  ⟨3, (404 / 27), (179983597752 / 1332089297027), (95307986 / 24914673), (2693087907104 / 1332089297027), 11,
    (2444889136429181800960731428825683 / 1619704772987686972675200000000000000), (1072292389553321533339249 / 79257754800000000000000000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates1080g : Rates := ⟨1000000000000000000000, 3825375753476676173915, 2021702233562360076296, 2166492579202104697145, 1977187206247680438441, 1071618037135278514589, 183791112142032734209, 921941624820301018891⟩
theorem valid1080g : rates1080g.Valid cfg1080g := by
  constructor <;> norm_num [rates1080g, cfg1080g, rat]
def cfg1080h : Motion :=
  ⟨4, (404 / 27), (179983597752 / 1332089297027), (2450346677159 / 822217428564), (10772351628416 / 3996267891081), 11,
    (2444889136429181800960731428825683 / 1619704772987686972675200000000000000), (1072292389553321533339249 / 44582487075000000000000000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
def rates1080h : Rates := ⟨1000000000000000000000, 2980168738868163265542, 2021702233562360076296, 2166492579202104697145, 1200000147686339105753, 1071618037135278514589, 245054816189376978945, 1229255499760401358521⟩
theorem valid1080h : rates1080h.Valid cfg1080h := by
  constructor <;> norm_num [rates1080h, cfg1080h, rat]
end Iris71.Certificate.Data
end
