import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.PressureCap
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false

namespace Iris71.Certificate
def shadowBase : ℕ := 5698460
def shadowHigh : ℕ := 6760000
def shadowSlope : ℕ := 256
def shadowGate : ℚ := rat 100000000 (shadowHigh+250100)
def shadowTop : ℕ := 8200000
def shadowEdge (s : ℚ) : ℚ :=
  if s = rat 100000000 shadowHigh then rat 100000000 (shadowTop+250100) else shadowGate
def shadowRate (s : ℚ) : ℚ :=
  if s = rat 100000000 shadowBase ∨ s = rat 100000000 shadowHigh then rat 100 shadowSlope else 0
theorem shadowLimit {S s p «X» : ℕ} {w x : ℚ}
    (hS : S = 100000000)
    (hc : (s = shadowBase ∧ 100*S + shadowSlope*(shadowHigh+250100) ≤
      100*p + shadowSlope*«X») ∨
      (s = shadowHigh ∧ 100*S + shadowSlope*(shadowTop+250100) ≤ 100*p + shadowSlope*«X»))
    (hh : x ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s))) (hx : rat S «X» < w) :
    x ≤ rat S p := by
  subst S
  rcases hc with ⟨rfl,r⟩|⟨rfl,r⟩
  · have h : (100:ℚ)*100000000 + shadowSlope*(shadowHigh+250100:ℕ) ≤
        (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
    norm_num [rat,shadowRate,shadowGate,shadowEdge,shadowHigh,shadowBase,shadowSlope] at hh hx h ⊢
    linarith only [hh,hx,h]
  · have h : (100:ℚ)*100000000 + shadowSlope*(shadowTop+250100:ℕ) ≤
        (100:ℚ)*p + shadowSlope*«X» := by exact_mod_cast r
    norm_num [rat,shadowRate,shadowEdge,shadowHigh,shadowBase,shadowSlope] at hh hx h ⊢
    linarith only [hh,hx,h]
end Iris71.Certificate
end

section
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

section
open Finset
namespace Iris71
namespace Motion
variable {ι κ : Type*}
def FixedLayer (κ : Type*) (P : Motion) (I : Finset ι) (weight t N : ι → ℚ) (R v r₁ r₂ : ℚ) : Prop :=
  Profile P.dim R r₁ r₂ ∧
  ∃ (K : Finset κ) (mult y : κ → ℚ) (order : κ → ι → ℚ),
    (∀ j ∈ K, 0 ≤ mult j ∧ P.Factor I weight N (order j) (y j)) ∧
    (∑ j ∈ K, mult j * y j) ≤ 1-r₁ ∧
    (∑ i ∈ I, weight i * (max 0 (v - t i - ∑ j ∈ K, mult j * order j i))^2)
      ≤ P.E*P.V*(r₁^2-r₂)
variable {P : Motion} {I : Finset ι} {weight t N : ι → ℚ} {W a T : ℚ}
theorem FixedLayer.layer {R v r₁ r₂ : ℚ} (h : FixedLayer κ P I weight t N R v r₁ r₂) :
    Layer κ P I weight t N R v := ⟨r₁,r₂,h⟩
theorem FixedLayer.moving {R v r₁ r₂ : ℚ} (F : FixedLayer κ P I weight t N R v r₁ r₂)
    (H : MotionRate P W a T)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hm : W ≤ ∑ i ∈ I, weight i)
    (hprice : ∀ i ∈ I, P.f*weight i ≤ N i) :
    (max 0 (v-mean I weight t-a*(1-r₁)))^2 ≤ T^2 * (r₁^2-r₂) := by
  obtain ⟨hp,K,mult,deg,ord,hfactor,hdegree,hbill⟩ := F
  let loss := fun i => ∑ j ∈ K, mult j * ord j i
  let z := mean I weight t + a*(1-r₁)
  have hM := H.weight.trans_le hm
  have hStatic := sum_order H hw hm hprice hfactor hdegree
  have hz : (∑ i ∈ I, weight i*(t i + loss i)) ≤ (∑ i ∈ I, weight i)*z := by
    unfold z
    simp only [mul_add, sum_add_distrib, mean_mul hM]
    exact add_le_add_right hStatic _
  have hJ := two_cut_jensen (v := v) (d := v) le_rfl hw hz
  simp only [← sq, ← sub_sub, loss] at hJ
  have hcost := hJ.trans hbill
  have hT := H.second.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hT' := mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hp.hodge)
  apply le_of_mul_le_mul_left _ hM
  unfold z at hcost
  rw [← sub_sub] at hcost
  apply (hcost.trans hT').trans_eq
  ring
end Motion
end Iris71
end

section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : Motion}
variable {w N t : ι → ℚ} {x y v R : ℚ}
theorem FixedLayer.inclusion {r₁ r₂ : ℚ} (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.FixedLayer κ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v r₁ r₂) :
    P.FixedLayer κ I w t N R v r₁ r₂ := by
  obtain ⟨hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨hp,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,Factor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
end Iris71.Motion
end
end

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
theorem layer_fixed_motion (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.Factor U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.FixedLayer ℕ U W «Z» count R v (ratio d 1) (ratio d 2) := by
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
  refine ⟨p.profile hh.size hr,range k,fun _ => 1/88024,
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

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
theorem Clocked.child_layer_fixed (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
      (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    p.four.pressureAt (a-«Z») s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.child_bound (ℓ:=ℓ) (k:=k) (q:=q) ht p.stage ha (sub_pos.mpr hu) hs hb hn
    (by simpa only [add_sub_cancel] using hh) hk hl hr
  rw [p.stream_terminal (sub_pos.mpr hu) hb] at hh'
  exact hh'
end Atlas71.Multi
end
end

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
theorem layer_fixed (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.FixedLayer ℕ U₀ w t count x (j₀ / unitC C) (ratio d₀ 1) (ratio d₀ 2) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_fixed_motion p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_factor q hs hm p hbox hp hl h.some hc)
structure FixedSource (l₀ : Lens τ ι ν) (N : Net Ω (Fin 5)) (C : ℕ) (Q : Motion)
    {μ : ℚ} (rows : Layers μ) {κ : Type} (U₀ : Finset κ) (w t count : κ → ℚ) : Prop where
  nonneg : ∀ i ∈ U₀, 0 ≤ w i
  time : ∀ i ∈ U₀, 0 ≤ t i
  price : ∀ i ∈ U₀, Q.f*w i ≤ count i
  layer : ∀ I ⊆ U₀, 0 < (∑ i ∈ I, w i) → ∀ i < rows.n, 0 < rows.R i →
    ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T → (j:ℚ)/unitC C = rows.level i →
      LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j)) (l₀.n+2) (rows.R i) d →
        Q.FixedLayer ℕ I w t count (rows.R i) (rows.level i) (ratio d 1) (ratio d 2)

theorem FixedSource.source {l₀ : Lens τ ι ν} (h : l₀.FixedSource N C Q rows U₀ w t count)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows) :
    Q.Source ℕ rows U₀ w t count := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hR
  exact (h.layer I hI hpos i hi hR j d hj he hd).layer
theorem source_fixed (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) : l₀.FixedSource N C Q rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_⟩
  intro I hI _ i hi hR
  intro j d hj he hd
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.FixedLayer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.layer_fixed (M:=fun k : J => M k) (ax:=fun k => ax k) q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (hc.lift hU) (fun k _ => (hp' k).2.2.2)
end Lens
end Iris71.Geo
end
end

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
def FixedPressure (p : Pane) (N : Net Ω (Fin 5)) (C : ℕ) {μ : ℚ}
    (rows : Layers μ) (z s b Q : ℚ) : Prop :=
  ∀ i < rows.n, 0 < rows.R i → ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T →
    (j:ℚ)/unitC C = rows.level i →
    ∀ hd : LayerData fourSlots (rest p.o limits) (liftSystem (Generic 1) p.π (N.V j)) 4 (rows.R i) d,
      z < rows.level i → hd.four.pressureAt (rows.level i - z) s b Q

theorem FixedPressure.pressure {p : Pane} {Q : ℚ} (q : p.FixedPressure N C rows z s b Q)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows) :
    Pressure rows z s b Q := by
  intro i hi hr ht
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hr
  exact ⟨hd.four,q i hi hr j d hj he hd ht⟩
theorem pressure_fixed (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ childCap s) :
    p.FixedPressure N C rows z s b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) := by
  intro i hi hR j d hj he hd hu
  refine hF.clock.child_layer_fixed (L:=fun i => p.image (M i))
    (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀) (ℓ:=t) hj hd he hu hs' hb
    (p.child_compare hn hp) ?_ (fun i hi => (hp i hi).small) hl hr
  intro i hi
  rw [hd.volume]
  exact p.site_child q hs (hp i hi) (ht i hi) _
end Pane
end Iris71.Geo
end
end
end

section
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Motion
open Finset

/-- The residual pair comes from one layer. The mode records the lens
used for the motion estimate, and the first pane supplies the pressure. -/
inductive Alignment {R : ℚ} (P : Residual4 R) : ℕ → Residual3 R → Prop
  | base (U : Residual3 R) (h : R ≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃) : Alignment P 3 U
  | left : Alignment P 4 P.toResidual3
  | right (U : Residual4 R) (h : R ≤ min 1 (1+4*P.r₁-4*U.r₁)*U.r₄) :
      Alignment P 5 U.toResidual3

structure Linked (κ : Type*) (F : Motion) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type*} (I : Finset ι) (weight t N : ι → ℚ) (t₀ s b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ weight i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*weight i ≤ N i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, weight i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (t₀ < L.level i → P.pressureAt (L.level i-t₀) s b Q) ∧
      P.r₁ ≤ 1 - Certificate.shadowRate s*(L.level i-Certificate.shadowEdge s) ∧
      Alignment P mode U ∧
      F.FixedLayer κ J weight t N (L.R i) (L.level i) U.r₁ U.r₂

variable {ι κ : Type*} {F : Motion} {mode : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
theorem Linked.source (h : F.Linked κ mode L I weight t N t₀ s b Q) :
    F.Source κ L I weight t N := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hp i hi hR
  obtain ⟨_,_,_,_,_,h⟩ := h.layer J hJ hp i hi hR
  exact h.layer

end Iris71.Motion

namespace Iris71.Dual
open Certificate Finset
structure LinkedSources (κ : Type*) {ι : Type*} (p : Parameters) (P : Phase) (D : Catalog)
    (I : Finset ι) (r : ι → Entry) (L : Layers (val p.mass)) (Q : ℚ) : Prop
    extends Sources κ p P D I r L Q where
  moveG : Motion.Linked κ p.G 3 L I (fun i => (r i).sG) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  moveH : Motion.Linked κ p.H 4 L I (fun i => (r i).sH) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  moveJ : Motion.Linked κ p.H 5 L I (fun i => (r i).sJ) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  weakG : Motion.Linked κ p.g 3 L I (fun i => (r i).g) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
  weakH : Motion.Linked κ p.h 4 L I (fun i => (r i).h) (fun i => (r i).t) (fun i => (r i).N)
    (val 250000) (val p.gap) (val 205000) Q
end Iris71.Dual

noncomputable section
namespace Iris71.Geo.Pane
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
local instance : Infinite (Generic 1) :=
  Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem focus_pressure (p : Pane) {N : Net Ω (Fin 5)} {C : ℕ} {μ : ℚ} {rows : Layers μ}
    {ι : Type} {U : Finset ι} {L : ι → Ideal (MvPolynomial (Fin 4) (Generic 1))}
    {q ℓ : ι → ℚ} {k : ι → ℕ} {«Z» s B₀ : ℚ}
    (hf : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, ∀ a, Site N p.π p.D (unitC C) p.W 4 (L i)
      (baseTime «Z» B₀ (k i)) (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ childCap s) :
    p.FixedPressure N C rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  intro i hi hR j d hj he hd hu
  refine hf.clock.child_layer_fixed (L:=L) (q:=q) (k:=k) (ℓ:=ℓ) hj hd he hu hs hb hn ?_ hk hl hr
  intro j hj
  rw [hd.volume]
  exact hh j hj _

end Iris71.Geo.Pane
end
end

section
-- Adapted from Sky002 and Sky034 with shared residual bounds in the row hypotheses.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Iris71.Certificate
open Finset
structure Bin.LinkedValid (b : Bin) (p : Parameters) (Q : ℚ) (ι κ : Type*) : Prop where
  grid : b.table.Valid
  strongG : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.G 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.G
  strongH : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.H 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.H
  strongJ : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.H 5 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Prefix I w t 100000000 b.table.size b.table.right b.table.H
  weakG : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.g 3 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.g p.U₀ p.U₁
      (b.table.moments 0) (b.table.moments 1)
  weakH : ∀ {I : Finset ι} {w t N : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    Motion.Linked κ p.h 4 L I w t N (rat 100000000 250000) (rat 100000000 p.gap)
      (rat 100000000 205000) Q →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.h p.forHeight.U₀ p.forHeight.U₁
      (b.table.moments 2) (b.table.moments 3)
  coarse : ∀ {I : Finset ι} {w t : ι → ℚ}
    {L : Layers (rat 100000000 p.mass)}, PayTable L 1024 100000000 b.X →
    CoarseSource L (rat 100000000 250000) (rat 100000000 p.gap) (p.G.E*p.G.V) I w t →
    Mass I w t (rat 100000000 250000) (rat 100000000 5310000) →
    Guard I w t 100000000 b.table.size b.table.right b.table.B p.forBoth.U₀ p.forBoth.U₁
      (b.table.moments 4) (b.table.moments 5)
end Iris71.Certificate

namespace Iris71.Dual
open Certificate Finset
universe u v
variable {κ : Type v} {ι : Type u} {p : Parameters} {P : Phase} {D : Catalog} {I : Finset ι}
variable {r : ι → Entry} {L : Layers (val p.mass)} {Q : ℚ} {b : Bin} {n : ℕ}

theorem LinkedSources.nonneg (h : LinkedSources κ p P D I r L Q) : rat 200 0 ≤ Q := by
  rw [rat,Nat.cast_zero,zero_div]
  exact (sum_nonneg fun i hi => (h.basic i hi).charge).trans h.total

theorem LinkedSources.sum_bound (h : LinkedSources κ p P D I r L Q)
    (hs : b.Selected L Q) (hv : b.LinkedValid p Q ι κ) (hd : Bound.{u} P p D b n) :
    (∑ i ∈ I, (r i).N) ≤ val n := by
  have g := hv.weakG hs.2 h.weakG (h.toSources.mass h.g.nonneg)
  have h' := hv.weakH hs.2 h.weakH (h.toSources.mass h.h.nonneg)
  have H := hv.coarse hs.2 h.H (h.toSources.mass h.H.nonneg)
  have J := hv.coarse hs.2 h.J (h.toSources.mass h.J.nonneg)
  apply hd.result hv.grid _ _ h.basic h.localBound
  · exact ⟨hv.strongG hs.2 h.moveG,hv.strongH hs.2 h.moveH,hv.strongJ hs.2 h.moveJ,
      g.pref,h'.pref,H.pref,J.pref⟩
  · exact ⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
      ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual

namespace Iris71.Certificate
universe u v
theorem Bin.Valid.link {p : Parameters} {b : Bin} {ι : Type u} {κ : Type v} {Q : ℚ}
    (h : Bin.Valid.{u,v,u,v,u,v,u,v,u} b p) : b.LinkedValid p Q ι κ :=
  ⟨h.grid,fun x g => h.strongG x g.source,
    fun x g => h.strongH x g.source,fun x g => h.strongH x g.source,
    fun x g => h.weakG x g.source,fun x g => h.weakH x g.source,h.coarse⟩
end Iris71.Certificate
end
end
