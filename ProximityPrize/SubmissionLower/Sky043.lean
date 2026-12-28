import ProximityPrize.SubmissionLower.PressureCap
import ProximityPrize.SubmissionLower.Sky034
import ProximityPrize.SubmissionLower.Sky039
import ProximityPrize.SubmissionLower.Sky037
import ProximityPrize.SubmissionLower.ShadowSeed
set_option linter.all false
set_option Elab.async false

section AgMerge_JointLayers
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
end AgMerge_JointLayers

section AgMerge_Sky040
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisMove1080Part0 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
open Finset
def rows1080_0G : MoveRows :=
  ⟨⟨79,
    entry 34 0x9305fc4ee3b5b71ea8a7782f761ec7e6ab86599476a09ddf2537ecc432e9ed4dfd2c78092b741d3a7168271f20ea59bc7c883d6c6e67871a775e013676a2cc69944a2d5d62d4c57d982bcd9065eb2726697ac9c3ec5ea05d0a9729b4abd5ac151ed163bab997572dcf46155f6d3bf53dd6ec45493088d550dc82cb93e58589d4e576c52d356b6cb64d20499ed2fc1beaf4ac7a58092696d11a488a650c51dd618854666e437d157944c6450770561116e74a5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0xc0155e601a9870161ff80e01ec07bd8604f9d3030a9981cc38c1099be09692f0542e982e8b2c19802e0dddbb077ddb840682c2271761257cb09b69184db48c26ee6e1497030adb9985b5f0c2ff176191a1b0d1df386d786c3e86be2796bf17f1e98da617c705536406b2f2452cd943679cb2105661306b34a95f9c5bcace844067985c740cb49a2686ad234e2699a6d350d081aa6567d63098eb96e7760a963b24c6cda216bed8dfbb705773b9250add0f1cef03dc37bfec3bfee0edff91e6ffc8fb8394d5c1ca6ce0edbef0f1eaf8b6541c79c5ce4c27172db0d79987d9ccc3eee6a92af3cdd23a23619d2fda8ea6f8e75afdafb13d2dda7ca2,
    entry 25 0x6d35f637663d9c2235ee35b24723ee939f77bdd6651eee7c2b78dda33d3c101f03718fb3d8a7f2b47c059be208de27076f308533cc43562462050b310285b88212cc4c94d22c02b718d7058dd336c79bf0642667323f0ff9342daca37d365671692d1fa496c8f24bfab86648753349c3a9b7a4bce532ee7749573dfc619f621ed014f8e85565745023ea3ac8c526bee6980c474e5c52a85925d4c2026aabb2157b2dbad03f85717326bd62d55fdb88b082e958d67fecb5be76801acb4035b5a01ae2d4811b6a408fb52a96db2a1caddf6ff714e51b9d0755d7cd2aef2e81779742bc22b75ea5d6af9d2157f3a82c0c5dfe0f73130c5b1d887e20,
    entry 27 0x56f83c4b0b91fd678fddad737675b67d5cb9d0c857997652ff032e6158400c59b1c191020132d89f7671fedcd119699a7ded6b5b089e6cc8efcdc5ed25be207db7c41036f949cae1f1545c96eb2b9dedfb751eff2ecff06ddf7da3bc9f6367a41628f55dcf5ec707a3dba2d17b89076f7eb499f187debe670087d39c2efb4a7a5f841cb3f3db197e9efa0fdcc22dfd41f5bfdd54a8024955011c86603decf40b074281c9e23046543a0a6ca44181bc1836b90b07a6e7210ec86c23770284a29c70a13c7e15c3e8c2ebefa85d8be10bb17c618ec1b431d838863e94b0d4a36a1c2dd043b8cfa87d79ed107ae66221549c442a9488a31cd12113a625b7d344e99258a382d3153a2062c073645b3334,
    entry 27 0xb07a2055ff473ebdaa20d784cb4aed8c455c89bfab6bb2bd68b3b3ac7bce957bd89aacfd10d54e9cda9f892152a26dea29c4ad3fd069a74a0df4d2df5e979ca852f394ca5e0b9f4a4e5a291a8db51d4dbea2e58d5443b2b68546a75040d199fe5a3f3f45a567d7ef64f949b49f1c6453db18a67a537e4f285949e0c3cd3b8efc67609d24e9e9019d25f2f39eefda72c6404e35a939c24c5737bbcf26e5adecda79a79b075dd357e63669dabacd16ea199e4a0d33362666544a8cc960b49906e45317881a61c4f6cc12ed29825369304a6ce5f72d94bee5b097da14d2f1bd7a5d05784b7a35396a70ed2cb293e5888494b11091960b1ab2b78fe655b5d7ca8efeb94ce14328fb6fe50b39ec9edd0a,
    entry 25 0xa634c9d2bf98a92d067485746a3e714d18c0b6891c4942e7f8a09ec1cfe3ad27bb6c93c23779d3366ce295066dbd673512f999a0f6cc5ad965f3fff2f9ffd97c79ccb6b4da578a6129d6f393f124c979bfa47c9a521db8990738f486e006450b292329a791a7ec4905b3e49b4f5259add932bfc49c473a4f90c1287bb1945b5eca4af0253b1212a822195943bcaf2e3a58d6d92d080d96d0bb4b8de925d95372f5a5797f36f4c1c0aa61ec8131380f98bc8ecc7e30e64ea5f32ee629977b24cbbd9a66c0a933605499b22eccf5c6e688d4134b2ea9a8dfb4d607166b8f8b35c7c69af22acd90e966d3f6336f87c9ba7014de81066fde6f383ae2,
    entry 29 0xc00941960049e0b0024d858012642c0093016004950b002490580123c2c0091896004894b002432580120d2c00900960047d8b0023d458011de2c008e99600471cb00237858011bc2c008de160046c0b00234a58011992c008c71600460cb0022ee580116c2c008b216004580b0022ba580115a2c008ad16004558b0022a6580114f2c008a616004524b00228a58011422c008a0960044fcb00227658011382c0089a960044c4b00225c580112b2c0089416004494b002242580111e2c0088d96004460b00222a58011132c0088916004438b00221658011082c0088416004420b00220a58011052c0088296004408b0021fe58010fc2c0087c960043d8b0021e858010f42c00879960043c0b0021da58010ea2c0087396004390b0021c458010df2⟩
def rows1080_0Gpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_0Gvalid : rows1080_0G.check 1024 100000000 14194000 250000 5310000 3
    rates1080G thirdR thirdP X1080_0 = true := by decide +kernel
theorem rows1080_0Gcap : rows1080_0G.toRows.prefixCheck table1080_0.size table1080_0.right table1080_0.G rows1080_0Gpick = true := by decide +kernel
theorem rows1080_0Gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0) (H : Motion.Source κ cfg1080G L I w t N) :
    Prefix I w t 100000000 table1080_0.size table1080_0.right table1080_0.G :=
  fun _ hi => (MoveRows.ready H HX thirdRoots valid1080G rows1080_0Gvalid).prefix (by decide) H.nonneg rows1080_0Gcap hi
def rows1080_0H : MoveRows :=
  ⟨⟨79,
    entry 33 0xf8fe97f6783f1cdcb9ed90611c4663d17df89f9336bf4db6cf431f54e79430f195c3d11af3def44bbf2e15abef366285e04ae1aa209d4b219a4693aef121415912e39ca27100cc64cd89a54fafba52a7d79e8951e996e48cf22192391706991624f4998802057bc2891b4ba09042586ff1955f67cf35fbbbd39ce429e02fa720ec53ed1b75baf2fd39bfbabb1c5612ce0de88c79e6d42b9d2b5a9317ada5c9f534cf4475b9670ad10332f06b62190b674e6c50fc08760ef0188afb13551d77863224b8d7c5f15b0980562ce546b656248cedeaec08d44563497c8aa877ed114fbd2eb4a6c3574052d55b2d28e082f4542c88dea9f5122d74fa6580727d32b9dd3ab4688c9d5a32ce4ea42add26d2674c132a9698697695efc4ac3acbb24eb9adf124cb05f69265819d48ef2cfc2405bac291cafd47a8ca11fca45792d142252d96210f5827ac861433e1,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 26 0x7f1b1b1fcb0737f3efd1fd2e587f51e3dfd93447f77c51fe2afe7f9dc11fec3247fc3d85ff5bb97fea0b5fff4be80105ae008e368036c7a012824805ca52017294805d52201c28a8083fb2025d6c80aac3202f8cb80d1aae0394ac80f8b36043110811fdd604bf0d81337f6051ca7815add205ba6581825ea0658b381aa04a06f79681c488207474181e5c4a07e70b820dcae0887738235f9609287f827e4da0c606983b1812112a0684e31da15ed54861329e197ba086aa9c61d06b387d85d221bab4886ff2621bfca88ff6e623fdbb89049e62668c48a2f66a2b10fa8b58bba2fb3748c555923155668c80a3a3450438da724a38e7828ecc4463d79478ff008a4205a8,
    entry 25 0x76ae2c3c6141dec1b62f908927d416ebfb9656066da307776985d41b43f27ae27ba8b17e2e28dedac47f1cfe474e2b277b6195a246cbc0c42652c87329645995ba6cd986ae74050b3d9a2ea09480512bd1a905a9d4ba358a788d9549e252abb083588ea2ac9877d720b72bf9c7763133bb3290b5a62bd2d97c116feb7ab87cb45cc4de2ec6c4d7953b1be361ddfdffa3051dbd85993dc44657e2d0de71bf41990b064c9b34265871a331a42d9a2cb5cdc3c5678f30741e385a3a687d1d631e8eb1974c8631a6431ad32d8a6a43d9b578701ae775ed895836cf79cf6b8e07b5c705db48d36e5128777eec3bea9e9e0ae1bf10393b8d8055c971cf,
    entry 26 0x7d1d089fdf3a48216c1a0f390384a8be61ccda389b742230d2ea8eac44e4478fc938b0e257cc1a98567966ad6e79d110ce7da2f8a1bd0869038c0a647cde991f3da65c6dea29ff8aaf1162b4dfa2af7cac2c6fe3eb400c3ed901c9b87ecf2eaeffabcf82fefb1bf9bf3387f05b8d1c3a85af17887cc81badf2954a0cc8eb773b21f9cf867f3440a94d33d4df55e286d7b4c2f67c75bdc3003f79bdbee05323f843acce1c9f5f8a13b6e33f9cb8fe80fe4b427b944458e56e07b989e91e6e10379e688de79bb3b9e6ed2e84ca13a13286e85307ba42ec2e9c421fa9f16eeb3460bafb0c5ec6dff3b1b7fdeca3d0fb56cfeee127fbbb2647ef80797c0dcdcf0edcbfc690eb,
    entry 27 0xb962775725724ee3b821dc624c7b8afc1570e171ae0c3a8dbf828cb7aee936ed95a6dca65e5b72d1bb6a0cbb6cb6142d85164dae6592b5841016a74d62d3c97cda792f7b4efbd16947fd2d15ca1da0499ab3ba16d66d395acc611ad962c10b27172764381e6c7153558bf009b16d22f6227086c2e197d82dde3affd7a15f3b24ebcefdbd76c4cbaeb71395ce6d4ab8316756d1ab2ad384eb59965feb16f99d5f52e9ab8956b56c6a42acf48f558b65caaf048b559335eaa8b045547a2daa7bbb154a9116a8b4a1d502cd4aa0544d540a892a77cfd54ef9f9a9ddde1536be56a6375dd4b2c5fa93d0f75228c2ea3de0ad47bc14a8eb8135184dcaa2649f5437d6ca845fe3503832e9fc7fa53e3d65,
    entry 25 0xea7857f4ee94fa4bfd9d17795e8817ff3e8e079c82cbccdca2e5ba92f282b9b913babc72de3e2dd82f1114a7859883c1503adfe8846f93a5f79ad19bcd68ade646beecfecf736637b822fbdb479eed3df3766b92bb1bd81d80d39eb9cd6f599033ab6af2d58c4cea592e74f58bfa5ef70d216e56899d3f4137b99ecb4fcf17a6673d60f3634a7993994cba98f6559b1b26e8bd917bb4c81dc6e455c3b24dee19384b1ca4b6b656977f2d639d973692cbdd53e6301af3386379ac2b9cd627066b1383376d2b9bb696cddfa3e72e3233b5e779ea2a0cfc97ee820147424c75a1263cd0b54de894783466c3ba41758d27ac669742fb4d51d9a77e18,
    entry 29 0xc0096c16004b38b00258658012bc2c0095c16004ab4b00254458012972c0094616004a04b0024ec580126b2c0093096004958b00249658012402c0091b160048acb00244258012212c0091016004858b00241658012012c008fb160047b0b0023c258011d72c008e69600470cb00237258011b02c008d716004690b00233458011902c008c3160045f4b0022e658011692c008b31600457cb0022ac580114c2c008a1960044e4b00226058011272c0088f96004470b00223258011162c0088996004444b00221c580110c2c0088596004420b00220a58011022c0088116004408b00220058011002c0087f960043f4b0021f458010f72c0087a160043c8b0021e058010f02c00877960043b0b0021d458010e72c0087216004388b0021be58010dc2⟩
def rows1080_0Hpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_0Hvalid : rows1080_0H.check 1024 100000000 14194000 250000 5310000 4
    rates1080H fourthR fourthP X1080_0 = true := by decide +kernel
theorem rows1080_0Hcap : rows1080_0H.toRows.prefixCheck table1080_0.size table1080_0.right table1080_0.H rows1080_0Hpick = true := by decide +kernel
theorem rows1080_0Hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0) (H : Motion.Source κ cfg1080H L I w t N) :
    Prefix I w t 100000000 table1080_0.size table1080_0.right table1080_0.H :=
  fun _ hi => (MoveRows.ready H HX fourthRoots valid1080H rows1080_0Hvalid).prefix (by decide) H.nonneg rows1080_0Hcap hi
def rows1080_0g : MoveRows :=
  ⟨⟨79,
    entry 34 0xa470b963a7bc8d2429943c21e656c776a193f88444a3c1a97278a659898a18375d4c81f8c4869f8822d7d7a80009c5dc4a1e3173d40792dc3033a256dd58fa0dac3d347b686b5902d979d0d7b6395e3b018e5780f36380d7ee584d842565f051a3cd73b124005aea1200563f43cca5723f39a95576440053a8cbf9148129108507026cb93ccdbe4e4eea786ed35cb211a4c08579352aa9d8de49587b7dd20473a4046d5dd265169089594540675c111f074e5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0xcb03dae591bcf2d1a3b96bbedcb69ac65c668f2ebffd97a66bcbf674660cddf30f43198c0cacc83c7e653997332a9d99dc4acd11ad669a9f3355e699aaf34cd58d9e6be3f73680b99b87cfcde7ac6705bd738bd519ca671ce7728e74d91f3afca99db8c1cee33ce783adb3cae179e9f79cf740067cc2873ef2b99fc232cfed3fe802c8f40cb49a2686ad234e2699a6d350d081aa6567d63098eb96e7760a963b24c6cda216bed8dfbb705773b9250add0f1cef03dc37bfec3bfee0edff91e6ffc8fb8394d5c1ca6ce0edbef0f1eaf8b6541c79c5ce4c27172db0d79987d9ccc3eee6a92af3cdd23a23619d2fda8ea6f8e75afdafb13d2dda7ca2,
    entry 25 0x6743ed348478dabdb26d876bf6cdc51375cfb9c24080e4be5574276e3af49d1de9362f2b51f7b0a9dbe5aa09f96ac4fff6498196cbc196eb212c9990964d084c06dc3275fa1f63c112be4a8ae1834630152376cef1ea5a890c712c91c0824e97a72997f79510b5cb3c4765f762d327f7e9a9f42cdfe142755a153d5cd49f2083d001f6285565745023ea3ac8c526bee6980c474e5c52a85925d4c2026aabb2157b2dbad03f85717326bd62d55fdb88b082e958d67fecb5be76801acb4035b5a01ae2d4811b6a408fb52a96db2a1caddf6ff714e51b9d0755d7cd2aef2e81779742bc22b75ea5d6af9d2157f3a82c0c5dfe0f73130c5b1d887e20,
    entry 27 0x4caf4f89c332a13e98d9a855f35512df4ca56241950c00e2ad570c5721fbcb12b185681726adb97455cdd176bc890bd7ea5753085e3f626bea6c793d65946705328ce186525e98cd001519f61adb4979516a8464ed7b06e1b4aaf1373e06a6fcc44ce236f29c9a71439bbf4c73b73c2ea07ef9d94035bbcdc8378e698ef46272dedee22be62cc17d33940fc1efe1fd41f5bfdd54a8024955011c86603decf40b074281c9e23046543a0a6ca44181bc1836b90b07a6e7210ec86c23770284a29c70a13c7e15c3e8c2ebefa85d8be10bb17c618ec1b431d838863e94b0d4a36a1c2dd043b8cfa87d79ed107ae66221549c442a9488a31cd12113a625b7d344e99258a382d3153a2062c073645b3334,
    entry 27 0xb3d929966d55aecbbb11d94da6eb27150163e48dec5c67bd877a6fb06b4895fcb082bd77d2d76a471ae4944b5b7814ab4b348564dc68ac082d556e544eab80e2d5701bfaadaddf54819aea691815482c24a8642694f806529c664cd338199a5c3faf4a29a62918a83d1e8011a3ad4bb45e96b288e30650bca8ea0b643d3fdeec67c930c4f2b02a9e102d93b0624272c6404e35a939c24c5737bbcf26e5adecda79a79b075dd357e63669dabacd16ea199e4a0d33362666544a8cc960b49906e45317881a61c4f6cc12ed29825369304a6ce5f72d94bee5b097da14d2f1bd7a5d05784b7a35396a70ed2cb293e5888494b11091960b1ab2b78fe655b5d7ca8efeb94ce14328fb6fe50b39ec9edd0a,
    entry 25 0xb5a3fb5a7c326d0e2eb67702db37781d95a58ec7c10362544eb0625a57cc686bb36035c00bdad3161d6303deae368d557195a9e1e6d48473aa0d5e3506aefa82dc253a833299c3154b1da1a4aa7751e1d3e8b694143dcbea0ffc050072fa7c68973ca4689e22ff4e9469670ae1b3656079a272bcc8ff1e60542b2e0d0696ab7dcafa14653b1212a822195943bcaf2e3a58d6d92d080d96d0bb4b8de925d95372f5a5797f36f4c1c0aa61ec8131380f98bc8ecc7e30e64ea5f32ee629977b24cbbd9a66c0a933605499b22eccf5c6e688d4134b2ea9a8dfb4d607166b8f8b35c7c69af22acd90e966d3f6336f87c9ba7014de81066fde6f383ae2,
    entry 29 0xc0096816004b18b00257658012b32c0095796004a90b002530580128d2c00941160049d8b0024d658012602c0092a96004924b00247c58012332c0091416004874b00242458012122c0090916004818b0023f658011f02c008f296004768b00239e58011c52c008dd160046bcb002348580119b2c008cc9600463cb00230858011792c008b796004590b0022b458011502c008a616004514b00227658011382c0089a960044c4b00225c580112b2c0089416004494b002242580111e2c0088d96004460b00222a58011132c0088916004438b00221658011082c0088416004420b00220a58011052c0088296004408b0021fe58010fc2c0087c960043d8b0021e858010f42c00879960043c0b0021da58010ea2c0087396004390b0021c458010df2⟩
def rows1080_0gpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_0gvalid : rows1080_0g.check 1024 100000000 14194000 250000 5310000 3
    rates1080g thirdR thirdP X1080_0 = true := by decide +kernel
theorem rows1080_0gcap : rows1080_0g.toRows.guardCheck 100000000 table1080_0.size table1080_0.right table1080_0.g rows1080_0gpick
    5931000 7831000 (table1080_0.moments 0) (table1080_0.moments 1) = true := by decide +kernel
theorem rows1080_0gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0) (H : Motion.Source κ cfg1080g L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_0.size table1080_0.right table1080_0.g 5931000 7831000 (table1080_0.moments 0) (table1080_0.moments 1) :=
  (MoveRows.ready H HX thirdRoots valid1080g rows1080_0gvalid).guard (by decide) HM rows1080_0gcap
def rows1080_0h : MoveRows :=
  ⟨⟨79,
    entry 34 0x8746f728a088bfd077cded9481e658e1ea780206011ce0484426f524d4f1adb458ed67ca21ad1918c2bea61323303d78cac5a25b602cfb562db2f735633254bd4f488be35191120153db5e3804d76eed3d35dbb3164d6525cbd2dd85da7499e8187d1f730d4a462f5c7291253d273430c4cca106511672402bd1ff8fb48044e3d85ef128f20a07093c46d0134ec4f86ed39ec75838e33f9e1d37bd9ef60dad43f8735b5b6574d2fc6508346ec1b44cf43166c32ea524b8c82d6b35313383304c189d19c2f97dc5ccbb4dbd8b2e14e4384b56fe2132ca86b698afe808912b5082f40aaaee5832a0b7221ca6f3dff8296f7dd30a3820bd1285911bd49f5122d727d32c0389f4cae7727568d1189d5a32ce2752156e89b499d3026552d30c97695efc2561d65d893ae6b7c249960bec9265819d2477967e09016eb0a2395fa8f48ca11fca22bc968a0894b658821eb04f58861433e1,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 26 0x830e1aa0c7c1f8331d160cf96c8344a0e0d5dd9836a5260df4d183901ca0e8c2c83b60060f23ef83dbfe20fbc1b84021621054b1842849610edb5844dec21137b0844e982118727847502e12210c849b8aa12bb6584c22fa13563484e8f2a13f17d850fd46147e70852350e14db55854a6221577db857193e1614e58598e7216b27685b331a17017285d4246179fd485fbcee183ec786239e218de4d864b92a197e6c8673ada1a1f27869bf061ac08386c45be1b39f186d8a161d06b387d85d221bab4886ff2621bfca88ff6e623fdbb89049e62668c48a2f66a2b10fa8b58bba2fb3748c555923155668c80a3a3450438da724a38e7828ecc4463d79478ff008a4205a8,
    entry 25 0x71da7fba0a4a1da02ecf02f4f78e13c3d9b5edf6078cff867581fb4a421544a1945ad10e0a98a87a5464bdb23a835d2146b5929f824a4acaa59d21b2ce9119685cf4c383726956a1386b5e9e10b84ff377686e205470b2ca54e59538975ea34dd55477baaa9013d62475eb7f8655f5f73b15deb5984636d2c19f6ca9cab6e0615bfb2cae653617660f5bcc9545f2fbc6ffcbf58307e5c3126e624f3f718a0df8f5f4ec934dfe55bf7730e39599f112cdb7d1678f30741e385a3a687d1d631e8eb1974c8631a6431ad32d8a6a43d9b578701ae775ed895836cf79cf6b8e07b5c705db48d36e5128777eec3bea9e9e0ae1bf10393b8d8055c971cf,
    entry 26 0x7388741d7cea17898425e957eb7b334e5f715bc804f4720b458e854c4a61f01cc8a2e51e3259348ef8c5245585993ae922580a3b98525026a78899cd1dea7347849ce644a7cabe7a16c7c68eac0ba5e6c92a07ffeaa56dbeb22e2aaebe3e6c3bc80b31e5ead388e3b54c20adde24eb9a3db2ef387abdf78670080d2c24850b11bfecc527ccb1a5d6dc8be9072b9700cd0d0af3cd246d15c78b4e137dd5ade9f5f5edfda026d370b8a4de5b10782250fe2b8e7f8f44d0e4ea1fb989e91e6e10379e688de79bb3b9e6ed2e84ca13a13286e85307ba42ec2e9c421fa9f16eeb3460bafb0c5ec6dff3b1b7fdeca3d0fb56cfeee127fbbb2647ef80797c0dcdcf0edcbfc690eb,
    entry 27 0xba33b5774016a6e71e4f5cd0912b98dce172a6c32e461285c6e422b8a00c370c5bbee093d55bf3271b7a6e456ecd662dc96d8db71f41b6a144f6cbb8d2d86f445b0de86b6196836ba8482d637d25aa36a1b4febc3696b4d6d1ae325a1033cb3d4301670dbe2cce1b1d97c04bb2e8d0b653005ec917ebd8f957db19e1776290516c3c363d84c0eeb07a375607bd76bf88dd57c27a0af261575d8b1c6b98d3f56ffa60ad997315a6369ab32000562e21aabee6b156fcc7eac3061d5690beaa9772754a9116a8b4a1d502cd4aa0544d540a892a77cfd54ef9f9a9ddde1536be56a6375dd4b2c5fa93d0f75228c2ea3de0ad47bc14a8eb8135184dcaa2649f5437d6ca845fe3503832e9fc7fa53e3d65,
    entry 25 0xf4a9037a08d1fcda319e5ef1cf2bec0f909c9bc59cd7e17348f00ad877ad66bbaa5f3dbedc2ed42f4f646d87af5c3dd63e11ea659874d55a7a3d3ddd1e9ece8ee57f4183cb9dc449cd6037e5ed8b7294ad3918df9c737dee2d2a3f103c8f84eabdc126c5e06bf26fcda737b22ebbbe854dd1d90ee2271b6da849b51a26da42e96cd6ea763312bafd0c9d702136b0ca3354b7afa87fe3d34f45e92de9f45961da0d895cf7007e73853335b83999d722cc6823e6301af3386379ac2b9cd627066b1383376d2b9bb696cddfa3e72e3233b5e779ea2a0cfc97ee820147424c75a1263cd0b54de894783466c3ba41758d27ac669742fb4d51d9a77e18,
    entry 29 0xc0098016004bd8b0025d658012e42c0097016004b58b00259658012c02c0095a96004aacb00254058012952c0094596004a00b0024ec580126b2c0093096004958b002498580124c2c0092616004904b00246e580122d2c0091116004860b00241c58012042c008fd160047c0b0023cc58011de2c008ee16004748b00239058011be2c008da160046a8b00234058011972c008ca16004634b002308580117a2c008b89600459cb0022bc58011552c008a596004508b00227258011302c0089396004478b00222c58011112c0088696004420b00220a58011022c0088116004408b00220058011002c0087f960043f4b0021f458010f72c0087a160043c8b0021e058010f02c00877960043b0b0021d458010e72c0087216004388b0021be58010dc2⟩
def rows1080_0hpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_0hvalid : rows1080_0h.check 1024 100000000 14194000 250000 5310000 4
    rates1080h fourthR fourthP X1080_0 = true := by decide +kernel
theorem rows1080_0hcap : rows1080_0h.toRows.guardCheck 100000000 table1080_0.size table1080_0.right table1080_0.h rows1080_0hpick
    5931000 7831000 (table1080_0.moments 2) (table1080_0.moments 3) = true := by decide +kernel
theorem rows1080_0hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0) (H : Motion.Source κ cfg1080h L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_0.size table1080_0.right table1080_0.h 5931000 7831000 (table1080_0.moments 2) (table1080_0.moments 3) :=
  (MoveRows.ready H HX fourthRoots valid1080h rows1080_0hvalid).guard (by decide) HM rows1080_0hcap
def rows1080_1G : MoveRows :=
  ⟨⟨79,
    entry 34 0x9305fc4ee3b5b71ea8a7782f761ec7e6ab86599476a09ddf2537ecc432e9ed4dfd2c78092b741d3a7168271f20ea59bc7c883d6c6e67871a775e013676a2cc69944a2d5d62d4c57d982bcd9065eb2726697ac9c3ec5ea05d0a9729b4abd5ac151ed163bab997572dcf46155f6d3bf53dd6ec45493088d550dc82cb93e58589d4e576c52d356b6cb64d20499ed2fc1beaf4ac7a58092696d11a488a650c51dd618854666e437d157944c6450770561116e74a5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0xc0155e601a9870161ff80e01ec07bd8604f9d3030a9981cc38c1099be09692f0542e982e8b2c19802e0dddbb077ddb840682c2271761257cb09b69184db48c26ee6e1497030adb9985b5f0c2ff176191a1b0d1df386d786c3e86be2796bf17f1e98da617c705536406b2f2452cd943679cb2105661306b34a95f9c5bcace844067985c740cb49a2686ad234e2699a6d350d081aa6567d63098eb96e7760a963b24c6cda216bed8dfbb705773b9250add0f1cef03dc37bfec3bfee0edff91e6ffc8fb8394d5c1ca6ce0edbef0f1eaf8b6541c79c5ce4c27172db0d79987d9ccc3eee6a92af3cdd23a23619d2fda8ea6f8e75afdafb13d2dda7ca2,
    entry 25 0x6d35f637663d9c2235ee35b24723ee939f77bdd6651eee7c2b78dda33d3c101f03718fb3d8a7f2b47c059be208de27076f308533cc43562462050b310285b88212cc4c94d22c02b718d7058dd336c79bf0642667323f0ff9342daca37d365671692d1fa496c8f24bfab86648753349c3a9b7a4bce532ee7749573dfc619f621ed014f8e85565745023ea3ac8c526bee6980c474e5c52a85925d4c2026aabb2157b2dbad03f85717326bd62d55fdb88b082e958d67fecb5be76801acb4035b5a01ae2d4811b6a408fb52a96db2a1caddf6ff714e51b9d0755d7cd2aef2e81779742bc22b75ea5d6af9d2157f3a82c0c5dfe0f73130c5b1d887e20,
    entry 27 0x56f83c4b0b91fd678fddad737675b67d5cb9d0c857997652ff032e6158400c59b1c191020132d89f7671fedcd119699a7ded6b5b089e6cc8efcdc5ed25be207db7c41036f949cae1f1545c96eb2b9dedfb751eff2ecff06ddf7da3bc9f6367a41628f55dcf5ec707a3dba2d17b89076f7eb499f187debe670087d39c2efb4a7a5f841cb3f3db197e9efa0fdcc22dfd41f5bfdd54a8024955011c86603decf40b074281c9e23046543a0a6ca44181bc1836b90b07a6e7210ec86c23770284a29c70a13c7e15c3e8c2ebefa85d8be10bb17c618ec1b431d838863e94b0d4a36a1c2dd043b8cfa87d79ed107ae66221549c442a9488a31cd12113a625b7d344e99258a382d3153a2062c073645b3334,
    entry 27 0xb07a2055ff473ebdaa20d784cb4aed8c455c89bfab6bb2bd68b3b3ac7bce957bd89aacfd10d54e9cda9f892152a26dea29c4ad3fd069a74a0df4d2df5e979ca852f394ca5e0b9f4a4e5a291a8db51d4dbea2e58d5443b2b68546a75040d199fe5a3f3f45a567d7ef64f949b49f1c6453db18a67a537e4f285949e0c3cd3b8efc67609d24e9e9019d25f2f39eefda72c6404e35a939c24c5737bbcf26e5adecda79a79b075dd357e63669dabacd16ea199e4a0d33362666544a8cc960b49906e45317881a61c4f6cc12ed29825369304a6ce5f72d94bee5b097da14d2f1bd7a5d05784b7a35396a70ed2cb293e5888494b11091960b1ab2b78fe655b5d7ca8efeb94ce14328fb6fe50b39ec9edd0a,
    entry 25 0xa634c9d2bf98a92d067485746a3e714d18c0b6891c4942e7f8a09ec1cfe3ad27bb6c93c23779d3366ce295066dbd673512f999a0f6cc5ad965f3fff2f9ffd97c79ccb6b4da578a6129d6f393f124c979bfa47c9a521db8990738f486e006450b292329a791a7ec4905b3e49b4f5259add932bfc49c473a4f90c1287bb1945b5eca4af0253b1212a822195943bcaf2e3a58d6d92d080d96d0bb4b8de925d95372f5a5797f36f4c1c0aa61ec8131380f98bc8ecc7e30e64ea5f32ee629977b24cbbd9a66c0a933605499b22eccf5c6e688d4134b2ea9a8dfb4d607166b8f8b35c7c69af22acd90e966d3f6336f87c9ba7014de81066fde6f383ae2,
    entry 29 0xc00941960049e0b0024d858012642c0093016004950b002490580123c2c0091896004894b002432580120d2c00900960047d8b0023d458011de2c008e99600471cb00237858011bc2c008de160046c0b00234a58011992c008c71600460cb0022ee580116c2c008b216004580b0022ba580115a2c008ad16004558b0022a6580114f2c008a616004524b00228a58011422c008a0960044fcb00227658011382c0089a960044c4b00225c580112b2c0089416004494b002242580111e2c0088d96004460b00222a58011132c0088916004438b00221658011082c0088416004420b00220a58011052c0088296004408b0021fe58010fc2c0087c960043d8b0021e858010f42c00879960043c0b0021da58010ea2c0087396004390b0021c458010df2⟩
def rows1080_1Gpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_1Gvalid : rows1080_1G.check 1024 100000000 14194000 250000 5310000 3
    rates1080G thirdR thirdP X1080_1 = true := by decide +kernel
theorem rows1080_1Gcap : rows1080_1G.toRows.prefixCheck table1080_1.size table1080_1.right table1080_1.G rows1080_1Gpick = true := by decide +kernel
theorem rows1080_1Gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1) (H : Motion.Source κ cfg1080G L I w t N) :
    Prefix I w t 100000000 table1080_1.size table1080_1.right table1080_1.G :=
  fun _ hi => (MoveRows.ready H HX thirdRoots valid1080G rows1080_1Gvalid).prefix (by decide) H.nonneg rows1080_1Gcap hi
def rows1080_1H : MoveRows :=
  ⟨⟨79,
    entry 33 0xf8fe97f6783f1cdcb9ed90611c4663d17df89f9336bf4db6cf431f54e79430f195c3d11af3def44bbf2e15abef366285e04ae1aa209d4b219a4693aef121415912e39ca27100cc64cd89a54fafba52a7d79e8951e996e48cf22192391706991624f4998802057bc2891b4ba09042586ff1955f67cf35fbbbd39ce429e02fa720ec53ed1b75baf2fd39bfbabb1c5612ce0de88c79e6d42b9d2b5a9317ada5c9f534cf4475b9670ad10332f06b62190b674e6c50fc08760ef0188afb13551d77863224b8d7c5f15b0980562ce546b656248cedeaec08d44563497c8aa877ed114fbd2eb4a6c3574052d55b2d28e082f4542c88dea9f5122d74fa6580727d32b9dd3ab4688c9d5a32ce4ea42add26d2674c132a9698697695efc4ac3acbb24eb9adf124cb05f69265819d48ef2cfc2405bac291cafd47a8ca11fca45792d142252d96210f5827ac861433e1,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 26 0x7f1b1b1fcb0737f3efd1fd2e587f51e3dfd93447f77c51fe2afe7f9dc11fec3247fc3d85ff5bb97fea0b5fff4be80105ae008e368036c7a012824805ca52017294805d52201c28a8083fb2025d6c80aac3202f8cb80d1aae0394ac80f8b36043110811fdd604bf0d81337f6051ca7815add205ba6581825ea0658b381aa04a06f79681c488207474181e5c4a07e70b820dcae0887738235f9609287f827e4da0c606983b1812112a0684e31da15ed54861329e197ba086aa9c61d06b387d85d221bab4886ff2621bfca88ff6e623fdbb89049e62668c48a2f66a2b10fa8b58bba2fb3748c555923155668c80a3a3450438da724a38e7828ecc4463d79478ff008a4205a8,
    entry 25 0x76ae2c3c6141dec1b62f908927d416ebfb9656066da307776985d41b43f27ae27ba8b17e2e28dedac47f1cfe474e2b277b6195a246cbc0c42652c87329645995ba6cd986ae74050b3d9a2ea09480512bd1a905a9d4ba358a788d9549e252abb083588ea2ac9877d720b72bf9c7763133bb3290b5a62bd2d97c116feb7ab87cb45cc4de2ec6c4d7953b1be361ddfdffa3051dbd85993dc44657e2d0de71bf41990b064c9b34265871a331a42d9a2cb5cdc3c5678f30741e385a3a687d1d631e8eb1974c8631a6431ad32d8a6a43d9b578701ae775ed895836cf79cf6b8e07b5c705db48d36e5128777eec3bea9e9e0ae1bf10393b8d8055c971cf,
    entry 26 0x7d1d089fdf3a48216c1a0f390384a8be61ccda389b742230d2ea8eac44e4478fc938b0e257cc1a98567966ad6e79d110ce7da2f8a1bd0869038c0a647cde991f3da65c6dea29ff8aaf1162b4dfa2af7cac2c6fe3eb400c3ed901c9b87ecf2eaeffabcf82fefb1bf9bf3387f05b8d1c3a85af17887cc81badf2954a0cc8eb773b21f9cf867f3440a94d33d4df55e286d7b4c2f67c75bdc3003f79bdbee05323f843acce1c9f5f8a13b6e33f9cb8fe80fe4b427b944458e56e07b989e91e6e10379e688de79bb3b9e6ed2e84ca13a13286e85307ba42ec2e9c421fa9f16eeb3460bafb0c5ec6dff3b1b7fdeca3d0fb56cfeee127fbbb2647ef80797c0dcdcf0edcbfc690eb,
    entry 27 0xb962775725724ee3b821dc624c7b8afc1570e171ae0c3a8dbf828cb7aee936ed95a6dca65e5b72d1bb6a0cbb6cb6142d85164dae6592b5841016a74d62d3c97cda792f7b4efbd16947fd2d15ca1da0499ab3ba16d66d395acc611ad962c10b27172764381e6c7153558bf009b16d22f6227086c2e197d82dde3affd7a15f3b24ebcefdbd76c4cbaeb71395ce6d4ab8316756d1ab2ad384eb59965feb16f99d5f52e9ab8956b56c6a42acf48f558b65caaf048b559335eaa8b045547a2daa7bbb154a9116a8b4a1d502cd4aa0544d540a892a77cfd54ef9f9a9ddde1536be56a6375dd4b2c5fa93d0f75228c2ea3de0ad47bc14a8eb8135184dcaa2649f5437d6ca845fe3503832e9fc7fa53e3d65,
    entry 25 0xea7857f4ee94fa4bfd9d17795e8817ff3e8e079c82cbccdca2e5ba92f282b9b913babc72de3e2dd82f1114a7859883c1503adfe8846f93a5f79ad19bcd68ade646beecfecf736637b822fbdb479eed3df3766b92bb1bd81d80d39eb9cd6f599033ab6af2d58c4cea592e74f58bfa5ef70d216e56899d3f4137b99ecb4fcf17a6673d60f3634a7993994cba98f6559b1b26e8bd917bb4c81dc6e455c3b24dee19384b1ca4b6b656977f2d639d973692cbdd53e6301af3386379ac2b9cd627066b1383376d2b9bb696cddfa3e72e3233b5e779ea2a0cfc97ee820147424c75a1263cd0b54de894783466c3ba41758d27ac669742fb4d51d9a77e18,
    entry 29 0xc0096c16004b38b00258658012bc2c0095c16004ab4b00254458012972c0094616004a04b0024ec580126b2c0093096004958b00249658012402c0091b160048acb00244258012212c0091016004858b00241658012012c008fb160047b0b0023c258011d72c008e69600470cb00237258011b02c008d716004690b00233458011902c008c3160045f4b0022e658011692c008b31600457cb0022ac580114c2c008a1960044e4b00226058011272c0088f96004470b00223258011162c0088996004444b00221c580110c2c0088596004420b00220a58011022c0088116004408b00220058011002c0087f960043f4b0021f458010f72c0087a160043c8b0021e058010f02c00877960043b0b0021d458010e72c0087216004388b0021be58010dc2⟩
def rows1080_1Hpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_1Hvalid : rows1080_1H.check 1024 100000000 14194000 250000 5310000 4
    rates1080H fourthR fourthP X1080_1 = true := by decide +kernel
theorem rows1080_1Hcap : rows1080_1H.toRows.prefixCheck table1080_1.size table1080_1.right table1080_1.H rows1080_1Hpick = true := by decide +kernel
theorem rows1080_1Hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1) (H : Motion.Source κ cfg1080H L I w t N) :
    Prefix I w t 100000000 table1080_1.size table1080_1.right table1080_1.H :=
  fun _ hi => (MoveRows.ready H HX fourthRoots valid1080H rows1080_1Hvalid).prefix (by decide) H.nonneg rows1080_1Hcap hi
def rows1080_1g : MoveRows :=
  ⟨⟨79,
    entry 34 0xa470b963a7bc8d2429943c21e656c776a193f88444a3c1a97278a659898a18375d4c81f8c4869f8822d7d7a80009c5dc4a1e3173d40792dc3033a256dd58fa0dac3d347b686b5902d979d0d7b6395e3b018e5780f36380d7ee584d842565f051a3cd73b124005aea1200563f43cca5723f39a95576440053a8cbf9148129108507026cb93ccdbe4e4eea786ed35cb211a4c08579352aa9d8de49587b7dd20473a4046d5dd265169089594540675c111f074e5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0xcb03dae591bcf2d1a3b96bbedcb69ac65c668f2ebffd97a66bcbf674660cddf30f43198c0cacc83c7e653997332a9d99dc4acd11ad669a9f3355e699aaf34cd58d9e6be3f73680b99b87cfcde7ac6705bd738bd519ca671ce7728e74d91f3afca99db8c1cee33ce783adb3cae179e9f79cf740067cc2873ef2b99fc232cfed3fe802c8f40cb49a2686ad234e2699a6d350d081aa6567d63098eb96e7760a963b24c6cda216bed8dfbb705773b9250add0f1cef03dc37bfec3bfee0edff91e6ffc8fb8394d5c1ca6ce0edbef0f1eaf8b6541c79c5ce4c27172db0d79987d9ccc3eee6a92af3cdd23a23619d2fda8ea6f8e75afdafb13d2dda7ca2,
    entry 25 0x6743ed348478dabdb26d876bf6cdc51375cfb9c24080e4be5574276e3af49d1de9362f2b51f7b0a9dbe5aa09f96ac4fff6498196cbc196eb212c9990964d084c06dc3275fa1f63c112be4a8ae1834630152376cef1ea5a890c712c91c0824e97a72997f79510b5cb3c4765f762d327f7e9a9f42cdfe142755a153d5cd49f2083d001f6285565745023ea3ac8c526bee6980c474e5c52a85925d4c2026aabb2157b2dbad03f85717326bd62d55fdb88b082e958d67fecb5be76801acb4035b5a01ae2d4811b6a408fb52a96db2a1caddf6ff714e51b9d0755d7cd2aef2e81779742bc22b75ea5d6af9d2157f3a82c0c5dfe0f73130c5b1d887e20,
    entry 27 0x4caf4f89c332a13e98d9a855f35512df4ca56241950c00e2ad570c5721fbcb12b185681726adb97455cdd176bc890bd7ea5753085e3f626bea6c793d65946705328ce186525e98cd001519f61adb4979516a8464ed7b06e1b4aaf1373e06a6fcc44ce236f29c9a71439bbf4c73b73c2ea07ef9d94035bbcdc8378e698ef46272dedee22be62cc17d33940fc1efe1fd41f5bfdd54a8024955011c86603decf40b074281c9e23046543a0a6ca44181bc1836b90b07a6e7210ec86c23770284a29c70a13c7e15c3e8c2ebefa85d8be10bb17c618ec1b431d838863e94b0d4a36a1c2dd043b8cfa87d79ed107ae66221549c442a9488a31cd12113a625b7d344e99258a382d3153a2062c073645b3334,
    entry 27 0xb3d929966d55aecbbb11d94da6eb27150163e48dec5c67bd877a6fb06b4895fcb082bd77d2d76a471ae4944b5b7814ab4b348564dc68ac082d556e544eab80e2d5701bfaadaddf54819aea691815482c24a8642694f806529c664cd338199a5c3faf4a29a62918a83d1e8011a3ad4bb45e96b288e30650bca8ea0b643d3fdeec67c930c4f2b02a9e102d93b0624272c6404e35a939c24c5737bbcf26e5adecda79a79b075dd357e63669dabacd16ea199e4a0d33362666544a8cc960b49906e45317881a61c4f6cc12ed29825369304a6ce5f72d94bee5b097da14d2f1bd7a5d05784b7a35396a70ed2cb293e5888494b11091960b1ab2b78fe655b5d7ca8efeb94ce14328fb6fe50b39ec9edd0a,
    entry 25 0xb5a3fb5a7c326d0e2eb67702db37781d95a58ec7c10362544eb0625a57cc686bb36035c00bdad3161d6303deae368d557195a9e1e6d48473aa0d5e3506aefa82dc253a833299c3154b1da1a4aa7751e1d3e8b694143dcbea0ffc050072fa7c68973ca4689e22ff4e9469670ae1b3656079a272bcc8ff1e60542b2e0d0696ab7dcafa14653b1212a822195943bcaf2e3a58d6d92d080d96d0bb4b8de925d95372f5a5797f36f4c1c0aa61ec8131380f98bc8ecc7e30e64ea5f32ee629977b24cbbd9a66c0a933605499b22eccf5c6e688d4134b2ea9a8dfb4d607166b8f8b35c7c69af22acd90e966d3f6336f87c9ba7014de81066fde6f383ae2,
    entry 29 0xc0096816004b18b00257658012b32c0095796004a90b002530580128d2c00941160049d8b0024d658012602c0092a96004924b00247c58012332c0091416004874b00242458012122c0090916004818b0023f658011f02c008f296004768b00239e58011c52c008dd160046bcb002348580119b2c008cc9600463cb00230858011792c008b796004590b0022b458011502c008a616004514b00227658011382c0089a960044c4b00225c580112b2c0089416004494b002242580111e2c0088d96004460b00222a58011132c0088916004438b00221658011082c0088416004420b00220a58011052c0088296004408b0021fe58010fc2c0087c960043d8b0021e858010f42c00879960043c0b0021da58010ea2c0087396004390b0021c458010df2⟩
def rows1080_1gpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_1gvalid : rows1080_1g.check 1024 100000000 14194000 250000 5310000 3
    rates1080g thirdR thirdP X1080_1 = true := by decide +kernel
theorem rows1080_1gcap : rows1080_1g.toRows.guardCheck 100000000 table1080_1.size table1080_1.right table1080_1.g rows1080_1gpick
    5931000 7831000 (table1080_1.moments 0) (table1080_1.moments 1) = true := by decide +kernel
theorem rows1080_1gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1) (H : Motion.Source κ cfg1080g L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_1.size table1080_1.right table1080_1.g 5931000 7831000 (table1080_1.moments 0) (table1080_1.moments 1) :=
  (MoveRows.ready H HX thirdRoots valid1080g rows1080_1gvalid).guard (by decide) HM rows1080_1gcap
def rows1080_1h : MoveRows :=
  ⟨⟨79,
    entry 34 0x8746f728a088bfd077cded9481e658e1ea780206011ce0484426f524d4f1adb458ed67ca21ad1918c2bea61323303d78cac5a25b602cfb562db2f735633254bd4f488be35191120153db5e3804d76eed3d35dbb3164d6525cbd2dd85da7499e8187d1f730d4a462f5c7291253d273430c4cca106511672402bd1ff8fb48044e3d85ef128f20a07093c46d0134ec4f86ed39ec75838e33f9e1d37bd9ef60dad43f8735b5b6574d2fc6508346ec1b44cf43166c32ea524b8c82d6b35313383304c189d19c2f97dc5ccbb4dbd8b2e14e4384b56fe2132ca86b698afe808912b5082f40aaaee5832a0b7221ca6f3dff8296f7dd30a3820bd1285911bd49f5122d727d32c0389f4cae7727568d1189d5a32ce2752156e89b499d3026552d30c97695efc2561d65d893ae6b7c249960bec9265819d2477967e09016eb0a2395fa8f48ca11fca22bc968a0894b658821eb04f58861433e1,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 26 0x830e1aa0c7c1f8331d160cf96c8344a0e0d5dd9836a5260df4d183901ca0e8c2c83b60060f23ef83dbfe20fbc1b84021621054b1842849610edb5844dec21137b0844e982118727847502e12210c849b8aa12bb6584c22fa13563484e8f2a13f17d850fd46147e70852350e14db55854a6221577db857193e1614e58598e7216b27685b331a17017285d4246179fd485fbcee183ec786239e218de4d864b92a197e6c8673ada1a1f27869bf061ac08386c45be1b39f186d8a161d06b387d85d221bab4886ff2621bfca88ff6e623fdbb89049e62668c48a2f66a2b10fa8b58bba2fb3748c555923155668c80a3a3450438da724a38e7828ecc4463d79478ff008a4205a8,
    entry 25 0x71da7fba0a4a1da02ecf02f4f78e13c3d9b5edf6078cff867581fb4a421544a1945ad10e0a98a87a5464bdb23a835d2146b5929f824a4acaa59d21b2ce9119685cf4c383726956a1386b5e9e10b84ff377686e205470b2ca54e59538975ea34dd55477baaa9013d62475eb7f8655f5f73b15deb5984636d2c19f6ca9cab6e0615bfb2cae653617660f5bcc9545f2fbc6ffcbf58307e5c3126e624f3f718a0df8f5f4ec934dfe55bf7730e39599f112cdb7d1678f30741e385a3a687d1d631e8eb1974c8631a6431ad32d8a6a43d9b578701ae775ed895836cf79cf6b8e07b5c705db48d36e5128777eec3bea9e9e0ae1bf10393b8d8055c971cf,
    entry 26 0x7388741d7cea17898425e957eb7b334e5f715bc804f4720b458e854c4a61f01cc8a2e51e3259348ef8c5245585993ae922580a3b98525026a78899cd1dea7347849ce644a7cabe7a16c7c68eac0ba5e6c92a07ffeaa56dbeb22e2aaebe3e6c3bc80b31e5ead388e3b54c20adde24eb9a3db2ef387abdf78670080d2c24850b11bfecc527ccb1a5d6dc8be9072b9700cd0d0af3cd246d15c78b4e137dd5ade9f5f5edfda026d370b8a4de5b10782250fe2b8e7f8f44d0e4ea1fb989e91e6e10379e688de79bb3b9e6ed2e84ca13a13286e85307ba42ec2e9c421fa9f16eeb3460bafb0c5ec6dff3b1b7fdeca3d0fb56cfeee127fbbb2647ef80797c0dcdcf0edcbfc690eb,
    entry 27 0xba33b5774016a6e71e4f5cd0912b98dce172a6c32e461285c6e422b8a00c370c5bbee093d55bf3271b7a6e456ecd662dc96d8db71f41b6a144f6cbb8d2d86f445b0de86b6196836ba8482d637d25aa36a1b4febc3696b4d6d1ae325a1033cb3d4301670dbe2cce1b1d97c04bb2e8d0b653005ec917ebd8f957db19e1776290516c3c363d84c0eeb07a375607bd76bf88dd57c27a0af261575d8b1c6b98d3f56ffa60ad997315a6369ab32000562e21aabee6b156fcc7eac3061d5690beaa9772754a9116a8b4a1d502cd4aa0544d540a892a77cfd54ef9f9a9ddde1536be56a6375dd4b2c5fa93d0f75228c2ea3de0ad47bc14a8eb8135184dcaa2649f5437d6ca845fe3503832e9fc7fa53e3d65,
    entry 25 0xf4a9037a08d1fcda319e5ef1cf2bec0f909c9bc59cd7e17348f00ad877ad66bbaa5f3dbedc2ed42f4f646d87af5c3dd63e11ea659874d55a7a3d3ddd1e9ece8ee57f4183cb9dc449cd6037e5ed8b7294ad3918df9c737dee2d2a3f103c8f84eabdc126c5e06bf26fcda737b22ebbbe854dd1d90ee2271b6da849b51a26da42e96cd6ea763312bafd0c9d702136b0ca3354b7afa87fe3d34f45e92de9f45961da0d895cf7007e73853335b83999d722cc6823e6301af3386379ac2b9cd627066b1383376d2b9bb696cddfa3e72e3233b5e779ea2a0cfc97ee820147424c75a1263cd0b54de894783466c3ba41758d27ac669742fb4d51d9a77e18,
    entry 41 0x800b789801c005bc4bd8e002de65d870016f32e43800b799709c005bd4b58e002dea59670016f72c03800b7c95b1c005becaace002df654070016fd2963800b7f9459c005c04a04e002e0a4ec700170726c3800b849309c005c2c95ce002e1e49a700170f24d3800b879261c005c44908e002e2a470700171722d3800b8d9119c005c74864e002e4241e70017252043800b948fd1c005ca47c0e002e5a3cc700172f1de3800b988ee1c005cd4748e002e7639070017411bf3800ba28da9c005d2c6ace002ea234270017571983800bac8ca1c005d6c638e002ec2308700176717b3800bb68b89c005dd45a0e002ef62be70017811553800bc38a61c005e3450ce002f4e27470017cd1313800bee8941c005f9c47ce002fda22c70017f11123800bf988718006004420800300220a40018011022000c0088110006004408800300220040018011002000c0087f900060043f480030021f440018010f72000c0087a100060043c880030021e040018010f02000c00877900060043b080030021d440018010e72000c008721000600438880030021be40018010dc2⟩
def rows1080_1hpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_1hvalid : rows1080_1h.check 1024 100000000 14194000 250000 5310000 4
    rates1080h fourthR fourthP X1080_1 = true := by decide +kernel
theorem rows1080_1hcap : rows1080_1h.toRows.guardCheck 100000000 table1080_1.size table1080_1.right table1080_1.h rows1080_1hpick
    5931000 7831000 (table1080_1.moments 2) (table1080_1.moments 3) = true := by decide +kernel
theorem rows1080_1hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1) (H : Motion.Source κ cfg1080h L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_1.size table1080_1.right table1080_1.h 5931000 7831000 (table1080_1.moments 2) (table1080_1.moments 3) :=
  (MoveRows.ready H HX fourthRoots valid1080h rows1080_1hvalid).guard (by decide) HM rows1080_1hcap
def rows1080_2G : MoveRows :=
  ⟨⟨79,
    entry 34 0x9305fc4ee3b5b71ea8a7782f761ec7e6ab86599476a09ddf2537ecc432e9ed4dfd2c78092b741d3a7168271f20ea59bc7c883d6c6e67871a775e013676a2cc69944a2d5d62d4c57d982bcd9065eb2726697ac9c3ec5ea05d0a9729b4abd5ac151ed163bab997572dcf46155f6d3bf53dd6ec45493088d550dc82cb93e58589d4e576c52d356b6cb64d20499ed2fc1beaf4ac7a58092696d11a488a650c51dd618854666e437d157944c6450770561116e74a5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0xc0155e601a9870161ff80e01ec07bd8604f9d3030a9981cc38c1099be09692f0542e982e8b2c19802e0dddbb077ddb840682c2271761257cb09b69184db48c26ee6e1497030adb9985b5f0c2ff176191a1b0d1df386d786c3e86be2796bf17f1e98da617c705536406b2f2452cd943679cb2105661306b34a95f9c5bcace844067985c740cb49a2686ad234e2699a6d350d081aa6567d63098eb96e7760a963b24c6cda216bed8dfbb705773b9250add0f1cef03dc37bfec3bfee0edff91e6ffc8fb8394d5c1ca6ce0edbef0f1eaf8b6541c79c5ce4c27172db0d79987d9ccc3eee6a92af3cdd23a23619d2fda8ea6f8e75afdafb13d2dda7ca2,
    entry 25 0x6d35f637663d9c2235ee35b24723ee939f77bdd6651eee7c2b78dda33d3c101f03718fb3d8a7f2b47c059be208de27076f308533cc43562462050b310285b88212cc4c94d22c02b718d7058dd336c79bf0642667323f0ff9342daca37d365671692d1fa496c8f24bfab86648753349c3a9b7a4bce532ee7749573dfc619f621ed014f8e85565745023ea3ac8c526bee6980c474e5c52a85925d4c2026aabb2157b2dbad03f85717326bd62d55fdb88b082e958d67fecb5be76801acb4035b5a01ae2d4811b6a408fb52a96db2a1caddf6ff714e51b9d0755d7cd2aef2e81779742bc22b75ea5d6af9d2157f3a82c0c5dfe0f73130c5b1d887e20,
    entry 27 0x56f83c4b0b91fd678fddad737675b67d5cb9d0c857997652ff032e6158400c59b1c191020132d89f7671fedcd119699a7ded6b5b089e6cc8efcdc5ed25be207db7c41036f949cae1f1545c96eb2b9dedfb751eff2ecff06ddf7da3bc9f6367a41628f55dcf5ec707a3dba2d17b89076f7eb499f187debe670087d39c2efb4a7a5f841cb3f3db197e9efa0fdcc22dfd41f5bfdd54a8024955011c86603decf40b074281c9e23046543a0a6ca44181bc1836b90b07a6e7210ec86c23770284a29c70a13c7e15c3e8c2ebefa85d8be10bb17c618ec1b431d838863e94b0d4a36a1c2dd043b8cfa87d79ed107ae66221549c442a9488a31cd12113a625b7d344e99258a382d3153a2062c073645b3334,
    entry 27 0xb07a2055ff473ebdaa20d784cb4aed8c455c89bfab6bb2bd68b3b3ac7bce957bd89aacfd10d54e9cda9f892152a26dea29c4ad3fd069a74a0df4d2df5e979ca852f394ca5e0b9f4a4e5a291a8db51d4dbea2e58d5443b2b68546a75040d199fe5a3f3f45a567d7ef64f949b49f1c6453db18a67a537e4f285949e0c3cd3b8efc67609d24e9e9019d25f2f39eefda72c6404e35a939c24c5737bbcf26e5adecda79a79b075dd357e63669dabacd16ea199e4a0d33362666544a8cc960b49906e45317881a61c4f6cc12ed29825369304a6ce5f72d94bee5b097da14d2f1bd7a5d05784b7a35396a70ed2cb293e5888494b11091960b1ab2b78fe655b5d7ca8efeb94ce14328fb6fe50b39ec9edd0a,
    entry 25 0xa634c9d2bf98a92d067485746a3e714d18c0b6891c4942e7f8a09ec1cfe3ad27bb6c93c23779d3366ce295066dbd673512f999a0f6cc5ad965f3fff2f9ffd97c79ccb6b4da578a6129d6f393f124c979bfa47c9a521db8990738f486e006450b292329a791a7ec4905b3e49b4f5259add932bfc49c473a4f90c1287bb1945b5eca4af0253b1212a822195943bcaf2e3a58d6d92d080d96d0bb4b8de925d95372f5a5797f36f4c1c0aa61ec8131380f98bc8ecc7e30e64ea5f32ee629977b24cbbd9a66c0a933605499b22eccf5c6e688d4134b2ea9a8dfb4d607166b8f8b35c7c69af22acd90e966d3f6336f87c9ba7014de81066fde6f383ae2,
    entry 29 0xc00941960049e0b0024d858012642c0093016004950b002490580123c2c0091896004894b002432580120d2c00900960047d8b0023d458011de2c008e99600471cb00237858011bc2c008de160046c0b00234a58011992c008c71600460cb0022ee580116c2c008b216004580b0022ba580115a2c008ad16004558b0022a6580114f2c008a616004524b00228a58011422c008a0960044fcb00227658011382c0089a960044c4b00225c580112b2c0089416004494b002242580111e2c0088d96004460b00222a58011132c0088916004438b00221658011082c0088416004420b00220a58011052c0088296004408b0021fe58010fc2c0087c960043d8b0021e858010f42c00879960043c0b0021da58010ea2c0087396004390b0021c458010df2⟩
def rows1080_2Gpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_2Gvalid : rows1080_2G.check 1024 100000000 14194000 250000 5310000 3
    rates1080G thirdR thirdP X1080_2 = true := by decide +kernel
theorem rows1080_2Gcap : rows1080_2G.toRows.prefixCheck table1080_2.size table1080_2.right table1080_2.G rows1080_2Gpick = true := by decide +kernel
theorem rows1080_2Gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2) (H : Motion.Source κ cfg1080G L I w t N) :
    Prefix I w t 100000000 table1080_2.size table1080_2.right table1080_2.G :=
  fun _ hi => (MoveRows.ready H HX thirdRoots valid1080G rows1080_2Gvalid).prefix (by decide) H.nonneg rows1080_2Gcap hi
def rows1080_2H : MoveRows :=
  ⟨⟨79,
    entry 33 0xf8fe97f6783f1cdcb9ed90611c4663d17df89f9336bf4db6cf431f54e79430f195c3d11af3def44bbf2e15abef366285e04ae1aa209d4b219a4693aef121415912e39ca27100cc64cd89a54fafba52a7d79e8951e996e48cf22192391706991624f4998802057bc2891b4ba09042586ff1955f67cf35fbbbd39ce429e02fa720ec53ed1b75baf2fd39bfbabb1c5612ce0de88c79e6d42b9d2b5a9317ada5c9f534cf4475b9670ad10332f06b62190b674e6c50fc08760ef0188afb13551d77863224b8d7c5f15b0980562ce546b656248cedeaec08d44563497c8aa877ed114fbd2eb4a6c3574052d55b2d28e082f4542c88dea9f5122d74fa6580727d32b9dd3ab4688c9d5a32ce4ea42add26d2674c132a9698697695efc4ac3acbb24eb9adf124cb05f69265819d48ef2cfc2405bac291cafd47a8ca11fca45792d142252d96210f5827ac861433e1,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 26 0x7f1b1b1fcb0737f3efd1fd2e587f51e3dfd93447f77c51fe2afe7f9dc11fec3247fc3d85ff5bb97fea0b5fff4be80105ae008e368036c7a012824805ca52017294805d52201c28a8083fb2025d6c80aac3202f8cb80d1aae0394ac80f8b36043110811fdd604bf0d81337f6051ca7815add205ba6581825ea0658b381aa04a06f79681c488207474181e5c4a07e70b820dcae0887738235f9609287f827e4da0c606983b1812112a0684e31da15ed54861329e197ba086aa9c61d06b387d85d221bab4886ff2621bfca88ff6e623fdbb89049e62668c48a2f66a2b10fa8b58bba2fb3748c555923155668c80a3a3450438da724a38e7828ecc4463d79478ff008a4205a8,
    entry 25 0x76ae2c3c6141dec1b62f908927d416ebfb9656066da307776985d41b43f27ae27ba8b17e2e28dedac47f1cfe474e2b277b6195a246cbc0c42652c87329645995ba6cd986ae74050b3d9a2ea09480512bd1a905a9d4ba358a788d9549e252abb083588ea2ac9877d720b72bf9c7763133bb3290b5a62bd2d97c116feb7ab87cb45cc4de2ec6c4d7953b1be361ddfdffa3051dbd85993dc44657e2d0de71bf41990b064c9b34265871a331a42d9a2cb5cdc3c5678f30741e385a3a687d1d631e8eb1974c8631a6431ad32d8a6a43d9b578701ae775ed895836cf79cf6b8e07b5c705db48d36e5128777eec3bea9e9e0ae1bf10393b8d8055c971cf,
    entry 26 0x7d1d089fdf3a48216c1a0f390384a8be61ccda389b742230d2ea8eac44e4478fc938b0e257cc1a98567966ad6e79d110ce7da2f8a1bd0869038c0a647cde991f3da65c6dea29ff8aaf1162b4dfa2af7cac2c6fe3eb400c3ed901c9b87ecf2eaeffabcf82fefb1bf9bf3387f05b8d1c3a85af17887cc81badf2954a0cc8eb773b21f9cf867f3440a94d33d4df55e286d7b4c2f67c75bdc3003f79bdbee05323f843acce1c9f5f8a13b6e33f9cb8fe80fe4b427b944458e56e07b989e91e6e10379e688de79bb3b9e6ed2e84ca13a13286e85307ba42ec2e9c421fa9f16eeb3460bafb0c5ec6dff3b1b7fdeca3d0fb56cfeee127fbbb2647ef80797c0dcdcf0edcbfc690eb,
    entry 27 0xb962775725724ee3b821dc624c7b8afc1570e171ae0c3a8dbf828cb7aee936ed95a6dca65e5b72d1bb6a0cbb6cb6142d85164dae6592b5841016a74d62d3c97cda792f7b4efbd16947fd2d15ca1da0499ab3ba16d66d395acc611ad962c10b27172764381e6c7153558bf009b16d22f6227086c2e197d82dde3affd7a15f3b24ebcefdbd76c4cbaeb71395ce6d4ab8316756d1ab2ad384eb59965feb16f99d5f52e9ab8956b56c6a42acf48f558b65caaf048b559335eaa8b045547a2daa7bbb154a9116a8b4a1d502cd4aa0544d540a892a77cfd54ef9f9a9ddde1536be56a6375dd4b2c5fa93d0f75228c2ea3de0ad47bc14a8eb8135184dcaa2649f5437d6ca845fe3503832e9fc7fa53e3d65,
    entry 25 0xea7857f4ee94fa4bfd9d17795e8817ff3e8e079c82cbccdca2e5ba92f282b9b913babc72de3e2dd82f1114a7859883c1503adfe8846f93a5f79ad19bcd68ade646beecfecf736637b822fbdb479eed3df3766b92bb1bd81d80d39eb9cd6f599033ab6af2d58c4cea592e74f58bfa5ef70d216e56899d3f4137b99ecb4fcf17a6673d60f3634a7993994cba98f6559b1b26e8bd917bb4c81dc6e455c3b24dee19384b1ca4b6b656977f2d639d973692cbdd53e6301af3386379ac2b9cd627066b1383376d2b9bb696cddfa3e72e3233b5e779ea2a0cfc97ee820147424c75a1263cd0b54de894783466c3ba41758d27ac669742fb4d51d9a77e18,
    entry 29 0xc0096c16004b38b00258658012bc2c0095c16004ab4b00254458012972c0094616004a04b0024ec580126b2c0093096004958b00249658012402c0091b160048acb00244258012212c0091016004858b00241658012012c008fb160047b0b0023c258011d72c008e69600470cb00237258011b02c008d716004690b00233458011902c008c3160045f4b0022e658011692c008b31600457cb0022ac580114c2c008a1960044e4b00226058011272c0088f96004470b00223258011162c0088996004444b00221c580110c2c0088596004420b00220a58011022c0088116004408b00220058011002c0087f960043f4b0021f458010f72c0087a160043c8b0021e058010f02c00877960043b0b0021d458010e72c0087216004388b0021be58010dc2⟩
def rows1080_2Hpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_2Hvalid : rows1080_2H.check 1024 100000000 14194000 250000 5310000 4
    rates1080H fourthR fourthP X1080_2 = true := by decide +kernel
theorem rows1080_2Hcap : rows1080_2H.toRows.prefixCheck table1080_2.size table1080_2.right table1080_2.H rows1080_2Hpick = true := by decide +kernel
theorem rows1080_2Hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2) (H : Motion.Source κ cfg1080H L I w t N) :
    Prefix I w t 100000000 table1080_2.size table1080_2.right table1080_2.H :=
  fun _ hi => (MoveRows.ready H HX fourthRoots valid1080H rows1080_2Hvalid).prefix (by decide) H.nonneg rows1080_2Hcap hi
def rows1080_2g : MoveRows :=
  ⟨⟨79,
    entry 34 0xa470b963a7bc8d2429943c21e656c776a193f88444a3c1a97278a659898a18375d4c81f8c4869f8822d7d7a80009c5dc4a1e3173d40792dc3033a256dd58fa0dac3d347b686b5902d979d0d7b6395e3b018e5780f36380d7ee584d842565f051a3cd73b124005aea1200563f43cca5723f39a95576440053a8cbf9148129108507026cb93ccdbe4e4eea786ed35cb211a4c08579352aa9d8de49587b7dd20473a4046d5dd265169089594540675c111f074e5435e9e181099c9ca2417510c650220ccda3fa067660faf627ae3ddf75404f41823693c31221e4ed828acc3a94699a8e7316bfe390858a58e29f7341384846fb4de302eb136d38bf80d87abd3f361d2b7c8d874aba6357372004d5cdc5bc356d5c668d2fdf3193414f87b8cdb6e90132c9ac270c8a2e5ca31b8cce0cc6e33147318acef44c3bf60543057c3224bf09f32f2f2ff4260ba805d582e12d6754b62082b4,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0xcb03dae591bcf2d1a3b96bbedcb69ac65c668f2ebffd97a66bcbf674660cddf30f43198c0cacc83c7e653997332a9d99dc4acd11ad669a9f3355e699aaf34cd58d9e6be3f73680b99b87cfcde7ac6705bd738bd519ca671ce7728e74d91f3afca99db8c1cee33ce783adb3cae179e9f79cf740067cc2873ef2b99fc232cfed3fe802c8f40cb49a2686ad234e2699a6d350d081aa6567d63098eb96e7760a963b24c6cda216bed8dfbb705773b9250add0f1cef03dc37bfec3bfee0edff91e6ffc8fb8394d5c1ca6ce0edbef0f1eaf8b6541c79c5ce4c27172db0d79987d9ccc3eee6a92af3cdd23a23619d2fda8ea6f8e75afdafb13d2dda7ca2,
    entry 25 0x6743ed348478dabdb26d876bf6cdc51375cfb9c24080e4be5574276e3af49d1de9362f2b51f7b0a9dbe5aa09f96ac4fff6498196cbc196eb212c9990964d084c06dc3275fa1f63c112be4a8ae1834630152376cef1ea5a890c712c91c0824e97a72997f79510b5cb3c4765f762d327f7e9a9f42cdfe142755a153d5cd49f2083d001f6285565745023ea3ac8c526bee6980c474e5c52a85925d4c2026aabb2157b2dbad03f85717326bd62d55fdb88b082e958d67fecb5be76801acb4035b5a01ae2d4811b6a408fb52a96db2a1caddf6ff714e51b9d0755d7cd2aef2e81779742bc22b75ea5d6af9d2157f3a82c0c5dfe0f73130c5b1d887e20,
    entry 27 0x4caf4f89c332a13e98d9a855f35512df4ca56241950c00e2ad570c5721fbcb12b185681726adb97455cdd176bc890bd7ea5753085e3f626bea6c793d65946705328ce186525e98cd001519f61adb4979516a8464ed7b06e1b4aaf1373e06a6fcc44ce236f29c9a71439bbf4c73b73c2ea07ef9d94035bbcdc8378e698ef46272dedee22be62cc17d33940fc1efe1fd41f5bfdd54a8024955011c86603decf40b074281c9e23046543a0a6ca44181bc1836b90b07a6e7210ec86c23770284a29c70a13c7e15c3e8c2ebefa85d8be10bb17c618ec1b431d838863e94b0d4a36a1c2dd043b8cfa87d79ed107ae66221549c442a9488a31cd12113a625b7d344e99258a382d3153a2062c073645b3334,
    entry 27 0xb3d929966d55aecbbb11d94da6eb27150163e48dec5c67bd877a6fb06b4895fcb082bd77d2d76a471ae4944b5b7814ab4b348564dc68ac082d556e544eab80e2d5701bfaadaddf54819aea691815482c24a8642694f806529c664cd338199a5c3faf4a29a62918a83d1e8011a3ad4bb45e96b288e30650bca8ea0b643d3fdeec67c930c4f2b02a9e102d93b0624272c6404e35a939c24c5737bbcf26e5adecda79a79b075dd357e63669dabacd16ea199e4a0d33362666544a8cc960b49906e45317881a61c4f6cc12ed29825369304a6ce5f72d94bee5b097da14d2f1bd7a5d05784b7a35396a70ed2cb293e5888494b11091960b1ab2b78fe655b5d7ca8efeb94ce14328fb6fe50b39ec9edd0a,
    entry 25 0xb5a3fb5a7c326d0e2eb67702db37781d95a58ec7c10362544eb0625a57cc686bb36035c00bdad3161d6303deae368d557195a9e1e6d48473aa0d5e3506aefa82dc253a833299c3154b1da1a4aa7751e1d3e8b694143dcbea0ffc050072fa7c68973ca4689e22ff4e9469670ae1b3656079a272bcc8ff1e60542b2e0d0696ab7dcafa14653b1212a822195943bcaf2e3a58d6d92d080d96d0bb4b8de925d95372f5a5797f36f4c1c0aa61ec8131380f98bc8ecc7e30e64ea5f32ee629977b24cbbd9a66c0a933605499b22eccf5c6e688d4134b2ea9a8dfb4d607166b8f8b35c7c69af22acd90e966d3f6336f87c9ba7014de81066fde6f383ae2,
    entry 29 0xc0096816004b18b00257658012b32c0095796004a90b002530580128d2c00941160049d8b0024d658012602c0092a96004924b00247c58012332c0091416004874b00242458012122c0090916004818b0023f658011f02c008f296004768b00239e58011c52c008dd160046bcb002348580119b2c008cc9600463cb00230858011792c008b796004590b0022b458011502c008a616004514b00227658011382c0089a960044c4b00225c580112b2c0089416004494b002242580111e2c0088d96004460b00222a58011132c0088916004438b00221658011082c0088416004420b00220a58011052c0088296004408b0021fe58010fc2c0087c960043d8b0021e858010f42c00879960043c0b0021da58010ea2c0087396004390b0021c458010df2⟩
def rows1080_2gpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_2gvalid : rows1080_2g.check 1024 100000000 14194000 250000 5310000 3
    rates1080g thirdR thirdP X1080_2 = true := by decide +kernel
theorem rows1080_2gcap : rows1080_2g.toRows.guardCheck 100000000 table1080_2.size table1080_2.right table1080_2.g rows1080_2gpick
    5931000 7831000 (table1080_2.moments 0) (table1080_2.moments 1) = true := by decide +kernel
theorem rows1080_2gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2) (H : Motion.Source κ cfg1080g L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_2.size table1080_2.right table1080_2.g 5931000 7831000 (table1080_2.moments 0) (table1080_2.moments 1) :=
  (MoveRows.ready H HX thirdRoots valid1080g rows1080_2gvalid).guard (by decide) HM rows1080_2gcap
def rows1080_2h : MoveRows :=
  ⟨⟨79,
    entry 34 0x8746f728a088bfd077cded9481e658e1ea780206011ce0484426f524d4f1adb458ed67ca21ad1918c2bea61323303d78cac5a25b602cfb562db2f735633254bd4f488be35191120153db5e3804d76eed3d35dbb3164d6525cbd2dd85da7499e8187d1f730d4a462f5c7291253d273430c4cca106511672402bd1ff8fb48044e3d85ef128f20a07093c46d0134ec4f86ed39ec75838e33f9e1d37bd9ef60dad43f8735b5b6574d2fc6508346ec1b44cf43166c32ea524b8c82d6b35313383304c189d19c2f97dc5ccbb4dbd8b2e14e4384b56fe2132ca86b698afe808912b5082f40aaaee5832a0b7221ca6f3dff8296f7dd30a3820bd1285911bd49f5122d727d32c0389f4cae7727568d1189d5a32ce2752156e89b499d3026552d30c97695efc2561d65d893ae6b7c249960bec9265819d2477967e09016eb0a2395fa8f48ca11fca22bc968a0894b658821eb04f58861433e1,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 26 0x830e1aa0c7c1f8331d160cf96c8344a0e0d5dd9836a5260df4d183901ca0e8c2c83b60060f23ef83dbfe20fbc1b84021621054b1842849610edb5844dec21137b0844e982118727847502e12210c849b8aa12bb6584c22fa13563484e8f2a13f17d850fd46147e70852350e14db55854a6221577db857193e1614e58598e7216b27685b331a17017285d4246179fd485fbcee183ec786239e218de4d864b92a197e6c8673ada1a1f27869bf061ac08386c45be1b39f186d8a161d06b387d85d221bab4886ff2621bfca88ff6e623fdbb89049e62668c48a2f66a2b10fa8b58bba2fb3748c555923155668c80a3a3450438da724a38e7828ecc4463d79478ff008a4205a8,
    entry 25 0x71da7fba0a4a1da02ecf02f4f78e13c3d9b5edf6078cff867581fb4a421544a1945ad10e0a98a87a5464bdb23a835d2146b5929f824a4acaa59d21b2ce9119685cf4c383726956a1386b5e9e10b84ff377686e205470b2ca54e59538975ea34dd55477baaa9013d62475eb7f8655f5f73b15deb5984636d2c19f6ca9cab6e0615bfb2cae653617660f5bcc9545f2fbc6ffcbf58307e5c3126e624f3f718a0df8f5f4ec934dfe55bf7730e39599f112cdb7d1678f30741e385a3a687d1d631e8eb1974c8631a6431ad32d8a6a43d9b578701ae775ed895836cf79cf6b8e07b5c705db48d36e5128777eec3bea9e9e0ae1bf10393b8d8055c971cf,
    entry 26 0x7388741d7cea17898425e957eb7b334e5f715bc804f4720b458e854c4a61f01cc8a2e51e3259348ef8c5245585993ae922580a3b98525026a78899cd1dea7347849ce644a7cabe7a16c7c68eac0ba5e6c92a07ffeaa56dbeb22e2aaebe3e6c3bc80b31e5ead388e3b54c20adde24eb9a3db2ef387abdf78670080d2c24850b11bfecc527ccb1a5d6dc8be9072b9700cd0d0af3cd246d15c78b4e137dd5ade9f5f5edfda026d370b8a4de5b10782250fe2b8e7f8f44d0e4ea1fb989e91e6e10379e688de79bb3b9e6ed2e84ca13a13286e85307ba42ec2e9c421fa9f16eeb3460bafb0c5ec6dff3b1b7fdeca3d0fb56cfeee127fbbb2647ef80797c0dcdcf0edcbfc690eb,
    entry 27 0xba33b5774016a6e71e4f5cd0912b98dce172a6c32e461285c6e422b8a00c370c5bbee093d55bf3271b7a6e456ecd662dc96d8db71f41b6a144f6cbb8d2d86f445b0de86b6196836ba8482d637d25aa36a1b4febc3696b4d6d1ae325a1033cb3d4301670dbe2cce1b1d97c04bb2e8d0b653005ec917ebd8f957db19e1776290516c3c363d84c0eeb07a375607bd76bf88dd57c27a0af261575d8b1c6b98d3f56ffa60ad997315a6369ab32000562e21aabee6b156fcc7eac3061d5690beaa9772754a9116a8b4a1d502cd4aa0544d540a892a77cfd54ef9f9a9ddde1536be56a6375dd4b2c5fa93d0f75228c2ea3de0ad47bc14a8eb8135184dcaa2649f5437d6ca845fe3503832e9fc7fa53e3d65,
    entry 25 0xf4a9037a08d1fcda319e5ef1cf2bec0f909c9bc59cd7e17348f00ad877ad66bbaa5f3dbedc2ed42f4f646d87af5c3dd63e11ea659874d55a7a3d3ddd1e9ece8ee57f4183cb9dc449cd6037e5ed8b7294ad3918df9c737dee2d2a3f103c8f84eabdc126c5e06bf26fcda737b22ebbbe854dd1d90ee2271b6da849b51a26da42e96cd6ea763312bafd0c9d702136b0ca3354b7afa87fe3d34f45e92de9f45961da0d895cf7007e73853335b83999d722cc6823e6301af3386379ac2b9cd627066b1383376d2b9bb696cddfa3e72e3233b5e779ea2a0cfc97ee820147424c75a1263cd0b54de894783466c3ba41758d27ac669742fb4d51d9a77e18,
    entry 41 0x40096890002004b40800100259c40008012cd200040096610002004b2c8001002592500158f2c03800ac595b1c005624aace002b0a54070015832963800abf9459c0055f4a04e002af64ec700157726c3800aba9309c0055cc95ce002ae249a700157124d3800ab89261c0055bc908e002ade470700156d22d3800ab59119c0055ac864e002ad241e70015692043800ab38fd1c00559c7c0e002ace3cc70015651de3800ab28ee1c005594748e002aca39070015651bf3800ab28da9c00559c6ace002ace34270015671983800ab38ca1c0055a4638e002ad2308700156b17b3800ab68b89c0055b45a0e002ade2be70015711553800ab98a61c0055dc50ce002af2274700157b1313800abf8941c00560c47ce002b0e22c70015891123800ac588718006004420800300220a40018011022000c0088110006004408800300220040018011002000c0087f900060043f480030021f440018010f72000c0087a100060043c880030021e040018010f02000c00877900060043b080030021d440018010e72000c008721000600438880030021be40018010dc2⟩
def rows1080_2hpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_2hvalid : rows1080_2h.check 1024 100000000 14194000 250000 5310000 4
    rates1080h fourthR fourthP X1080_2 = true := by decide +kernel
theorem rows1080_2hcap : rows1080_2h.toRows.guardCheck 100000000 table1080_2.size table1080_2.right table1080_2.h rows1080_2hpick
    5931000 7831000 (table1080_2.moments 2) (table1080_2.moments 3) = true := by decide +kernel
theorem rows1080_2hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2) (H : Motion.Source κ cfg1080h L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_2.size table1080_2.right table1080_2.h 5931000 7831000 (table1080_2.moments 2) (table1080_2.moments 3) :=
  (MoveRows.ready H HX fourthRoots valid1080h rows1080_2hvalid).guard (by decide) HM rows1080_2hcap
end Iris71.Certificate.Data
end
end AgMerge_Sky040

section AgMerge_SkyBin0
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Iris71.Certificate.Data
def rows880_0G : MoveRows :=
  ⟨⟨19, entry 35 0xfb7e6f8e7a3847002e90b30bd34a076415986ce97a0aeda884519a23f1d152e82538b7551232be09cb90d5ed227b96b8a1d38cea83f4fa0e14749d27434d8164af01927ba9852d96b51b4521f22e949d7fd27692a942b4a, entry 23 0x5106319d72992b878247b15470a748851c7036649eb7f33a8e556f5988d32ccd8f4d12f081156614a9d64e11c0e61dbeaa2e0b5a5090708265803d090⟩, entry 25 0xbd14915ea9df6f6f5d17be4cebe276bdf3b89afb4b1b7e631cbf81c1dfe9117008ac980e6e5c0c466609853b0675318414b2c2aebfe1b7f570f0cc7886575, entry 25 0x3cadeaa1389dd2c686e9e2b0f52e1382c23581786cd0c78cb16854c2365a5e5c3af0ee9fcb678f048bf02c020bb2810f55c68e85254b161aa656a993b075e, entry 27 0x2ed489c66d636ce990069ed0e6a40be93e8a6bee5286217a77494652d50cead49da5697438af007fd6193c7ccc828a9ab68d5b7b1973761b7f4fbc1a2604cea6c2d1df2, entry 27 0xbad28ef73fed56e251d25beceeab71bb296beee46d2730e59951bab1e655d612f446bcf58dd6eb66bac62fed54b9f36a0ec3a52fd16ca256c0d3b425ee6db814cc260e3, entry 25 0xb58dc0da210eec8382761ddeeafcc66d708e02b02ab153cddda80e08d3157aa90f46f4487aba03e6bcebc21a6a63e52f3c3492ebadc68501a2974750d4206, entry 29 0xc009c496004dc4b00269458013362c0099116004c14b0025c658012c02c0095196004a14b0024d0580124b2c0091796004820b0023c658011bd2c008c31600451cb002258580110a2⟩
def rows880_0Gpick : ℕ → ℕ := entry 5 0x9ca307b9ac5a928398a418820
theorem rows880_0Gvalid : rows880_0G.check 1024 100000000 12238600 250000 5310000 3
    rates880G thirdR thirdP X880_0 = true := by decide +kernel
theorem rows880_0Gcap : rows880_0G.toRows.prefixCheck table880_0.size table880_0.right table880_0.G rows880_0Gpick = true := by decide +kernel
theorem rows880_0Gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 X880_0)
    (H : Motion.Source κ cfg880G L I w t N) :
    Prefix I w t 100000000 table880_0.size table880_0.right table880_0.G :=
  fun _ hi => (MoveRows.ready H HX thirdRoots valid880G rows880_0Gvalid).prefix (by decide) H.nonneg rows880_0Gcap hi
def rows880_0H : MoveRows :=
  ⟨⟨19, entry 36 0xc3925543987fe8cdf75a0df5f684d032442e43412799c387e3a4bf2fb2e1a8b29151dee924c3810012141d0d441e5a656231be89790a19d280f7617794338a158235cc513d70fdaa11c2cb7a40fcfd3e450f18da5870e3c2746d, entry 23 0x5106319d72992b878247b15470a748851c7036649eb7f33a8e556f5988d32ccd8f4d12f081156614a9d64e11c0e61dbeaa2e0b5a5090708265803d090⟩, entry 26 0x7d8694df6a07d7de04a5f7f1cb7e18a89f90c467e73efdfa99f87ed14f1fbf1037f27545fd4a277f7de2dfedf9d7ff22e600b2e9808513e03b3ff8119d52055799, entry 25 0x30a7f29d2c9a11ecfce9b130352f8b52d43d458a1738d451fa7038fa3afecd9ee062b019a6085e755c638a9e4adf3331869da17501558f416bc7df768b22f, entry 26 0x31b4e58ef142249c98ed3fe8dd55c8e6d77bdfb66a88c5bc6bb975e57c9f1be2a82c3f8223ada68eecece5af7b29e61506978241b0ed006f67cc7c30717f28e52d, entry 27 0xbdeb87d7b1b4cef3b3665e4d3d4bc46bd9778cf16ecbbf9dd46f74ba01e3972e3d1ae3771edc22a2cb7a82276d9de5ad7b15f5a7fc36b3872a9635761ac34953d7d126c, entry 25 0xf7dfe67b5d337d32337e798c0f2cd74f8a51ffbe181bdb562bec12fbf53a057a337dfce40e3e56b22718ba7b82d02fbc809dda713beae3b1f4eccdba1b136, entry 29 0xc009e696004edcb002724580137f2c009b696004d44b00266458013112c0097b16004b6cb00258058012a62c00945960049a0b00248a58012232c008f8160046d8b00233a580117d2⟩
def rows880_0Hpick : ℕ → ℕ := entry 5 0x9ca307b9ac5a928398a418820
theorem rows880_0Hvalid : rows880_0H.check 1024 100000000 12238600 250000 5310000 4
    rates880H fourthR fourthP X880_0 = true := by decide +kernel
theorem rows880_0Hcap : rows880_0H.toRows.prefixCheck table880_0.size table880_0.right table880_0.H rows880_0Hpick = true := by decide +kernel
theorem rows880_0Hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 X880_0)
    (H : Motion.Source κ cfg880H L I w t N) :
    Prefix I w t 100000000 table880_0.size table880_0.right table880_0.H :=
  fun _ hi => (MoveRows.ready H HX fourthRoots valid880H rows880_0Hvalid).prefix (by decide) H.nonneg rows880_0Hcap hi
def rows880_0g : MoveRows :=
  ⟨⟨70, entry 36 0xeda0aaf52deff49b15aa01bbfe7895650437732e0e7136329f4e0d570be809d5207c96a4498bfd77f42a5748a63e684b6d73a69c70df35f65c16d32232b0c3306b711112ed099b902d4fe045e2be6dc0422a936ba702953ada932825f6de72708cb11025fad79b824faeb9942407f604a2321001b122452bbe42173b072e20abd4bda1fecf3bd51f3675a0c1e87ce3101de0813b01d401739e1ca6273b81c124d0161b842f44a1afb77a241a77daaa219f90f04d197ed1dab1908e5f7d18971055d18291c93717bed737f175811c4816f4a11c416945b1b816371a03915dcb96ee158517cf81530152bb14dd93d0a148d77100143fa4f4913f4040e113aa7c7cf1362f865e131d62d2e12d9a6d101297b27a61257731821218d7f8211dbd183111a04f781116642a66112d9ef2310f65636910c05c0b3108ba40001058232ca, entry 23 0xa20c6342940a75ca64ccd9695c3c123d8aa3853a4614998851c708f4b606cc93f5b9c7adfccee10c1d472ab9987a71453edeb311b5b74b5c10e699666cf556196fbeb1e9a261e78ebff7b178408ae12365a38b6b09a0159852aa3ac95289dca13c4d3ac9c26635d4adb0491de9d1c0e6228bf1432c2c8280ecfd5301eb4853b7d5473233cde97a1add1933ce7c63c58cbfdc41705ad2c1fa45467dca120e132e412470cc450a2c826580f56d51cc1f435ac7c63aa20b7f6915131c264ecc44eec07a7fd0d644416f11c2633603d090⟩, entry 25 0x6407ab32066e1909c91c882e7e45bca723b141924236c93b8664b833f26956593975ac9f4e16514fdb297c9994f383ca9461e5578332b26bd95c8b9caff0ee58ce2b2cd201969e7fcb6a0465c266f2e7e6f9774ddcbd546e5f811f302c17984bd9cc40d9662de5731db0799237cccacbfe663e3b338b4f99fbcccd18fee69a0e7353d039ad4d5cd859a66d068736f0339bae9ecdf2986706f3f38a4f79c8935ce5ffe673db433a5b679d64a4cecdd1e774ac33c139b9e40f8cf3c19e7abdf73dcdaf9f1e41cfaadde7e351b3f89c59ffc8fd01a27681b077414801a0dbf5, entry 25 0x1612094b6437c685f643a0fff9fb36d111522a91dcd54b20c9a7abe214d65a0ac444f590791ae50709806320c392aa6372cc328ac519ac782d0903869d883b5b1ad5b3a374dcd2876fe4c4b8adc89cb3766e8779075a5853b859dde1b436f3963b7b258f3e3e3ddf7401afe408f806d5cc0dbada0bf9830884fd8583ce43613261ff94d126f618a6e8bc5d17ca3354251c09948f324e482ed16461b5d255bf193d3154a7b1ca585dc92e6d969854504cb80726a28373744b29cb8fe4ee701a7b85d33fe6b5a103bbd10952a8c8087485865a536e453201ee9d2123509e16, entry 27 0x3fb64dc83977d12e0d102a18a1a5c21498c7027c9a9bdd536e168c742c814f49f6c1fa6871418b56e88b2e4d1c49e6a433f1e49b8f00960bc29313bc6a6ca2c24ed6484a029e4d454208a94490153bef44a9e4445588b362ba88a9587d16ab34de4d6b3b062dfa4ee5d18a20bc75c257d6ddb303d3a26197f1ac567fcd8f3acc32740e266004e2ce2eb55a0b53ab4a11ed6a56338d6d2829b1edd5b6c66dd6e9d83adf5af2dc2f32bb8e5c1a72d9b00e7ceb99d3d2573b00b2f770dd90f033f89e4975e3d18bb47b3ce6cf8905f9f54d7cbf2f3ee7f6993b00e95fa05ff7b414591e83968cd094449616b7d9435d059, entry 27 0x179e3a36f34c2a5e1aea5bb9612575e75e2e93a535cd3565b951a3f714ab32dfd80c5bba9fcb6e90df6c633ced5daf45a8bfbab4b849168af5a6cfd87ed9c9cdeb3301cf65973bac9986658ffc59b197ed5625e74ec315b2582d3f2afee69f5f02502bc4accd751825ae3214d5b7fbceb53161566bbe3ac6141b57d343aadc248557b061aa7a06153f8ec6a5f551547e4a7a87a2f74fec2fe9dc10d5374538a65f3694ba7cb6951a9c525bb70a4262c34725a5e8bf54cd132ceaa1cba0b425e9628242314ff7a889f4b8433d4a25e77ef984ea7f3e9ca102337de32a6ce845cd40e9f99c6413320e75261127ccbbf26d, entry 25 0x622d9cb109aad863653c20ceee07df32ff9ff17da23abe448ade9488af029a7767223ba56415c979c2e012996edc00b6d66d5b1ef46d691bf6a13fab46e8d59e90daccd28b652c3fb1f68d58aaf3ac2d09d602292af6d48d7640f2b887155af470acd170d613b52adf071559f05aa2193d4b9266a30687501f1ea75c0c535387e97c2514a711da47ef7d1e1e368c1bbf4490d8a18830d06319a80099d3e79889e753c4ed5e1e73813938259d9b4336cd38bb666760d318e9497eebacb89e2e58d95b2aacb89473c5c9c73d24a99872376d990cd8047ee40a3ba15b1be1ca, entry 29 0x6004f20b00278858013b22c009cf96004e34b0026f458013672c009af16004d2cb002672580132b2c0098e96004c28b0025f058012ef2c0097296004b70b0025a658012ca2c0096016004adcb00255c58012a52c0094e16004a4cb00251258012802c0093b960049b8b0024ca580125c2c0092996004928b00248258012382c0091796004894b00243858012142c0090596004808b0023f258011f02c008f396004778b0023aa58011cc2c008e2160046ecb00236458011a92c008d096004660b00231e58011872c008bf160045d4b0022da58011642c008ae16004550b00229658011432c0089d960044c8b00225458011222c0088d16004448b00221458011022⟩
def rows880_0gpick : ℕ → ℕ := entry 7 0x8d1214180f9e3a70d592f58a1220344c80c
theorem rows880_0gvalid : rows880_0g.check 1024 100000000 12238600 250000 5310000 3
    rates880g thirdR thirdP X880_0 = true := by decide +kernel
theorem rows880_0gcap : rows880_0g.toRows.guardCheck 100000000 table880_0.size table880_0.right table880_0.g rows880_0gpick
    5620472 5620472 (table880_0.moments 0) (table880_0.moments 1) = true := by decide +kernel
theorem rows880_0gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 X880_0)
    (H : Motion.Source κ cfg880g L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table880_0.size table880_0.right table880_0.g 5620472 5620472 (table880_0.moments 0) (table880_0.moments 1) :=
  (MoveRows.ready H HX thirdRoots valid880g rows880_0gvalid).guard (by decide) HM rows880_0gcap
def rows880_0h : MoveRows :=
  ⟨⟨74, entry 38 0x203eaf62c580fabd8b15af446107f4c2d9ef594eb89ac2432ffb838b6ca1ed4964c23014945407b527458e1b8b07b9a4638c7168a16b25a5344536fd3d4b134bb3b8f847cbeb83510c6ff10403efe3b6920ed6614ba4381a18be80db0da1de0353050c7f0ca3e55d18302dabff00b808b12342c061bc660a8ce994d82885e480309be29af602588625cc090c815a6822f2ec1a6087232e03820b1a1d4007eaebbef81eb5665cd07735a8c441cf2846390708e84dd01b5fc99bc06a9885f1419f5e1a44065395aa5018aee0e500605bb0d081785f4bbe05bee0389c16772383c057e1db484157f1ef090542b1d060149b22194050bfa08f413c8d6e1204d96c706413063f57e04aa932e941251a87dd047f09876011a99bbd70456785730110cd308b043093d6e8107a36551040d1a67bc0fdae21a103dbf05fc00f3220dbb03bd948e700e83d78d203934188f40de3e6b4d036018ba800d220988403321d6f440c734b70c, entry 23 0xa20c634418c6852814faf279d7299370dc6666cb4bd7bb95c3c127b01647b1548004f8e14e918526628f5f4428e386661108f4b60a3a940d99280a2eefd6e71f32e0bd6fe678f416ee10c1d472ab9987a71453edeb311b5b74b5c10e699666cf556196fbeb1e9a261e78ebff7b178408ae12365a38b6b09a0159852aa3ac95289dca13c4d3ac9c26635d4adb0491de9d1c0e6228bf1432c2c8280ecfd5301eb4853b7d5473233cde97a1add1933ce7c63c58cbfdc41705ad2b7cd4509070997209238662099603d5b546b58f8b7f691327661e9ff42de2383d090⟩, entry 26 0x205f6a5817da96060cb3819121e067c6781ad14a06ec4981c9132075c5b81e51da07cc9e8201346083d11821d57608adb6823986e091e8d8255c32098f97826a36609c83082803560a3988829c9220aab1582b8fc20b1cd882d573a0b8ed182f1f8e0c0102830e8c20c736b832b2d60ce60d8347dce0d58e983649b60dcbff83816860e3f52839e44a0eb2e183bb3020f26ae83d82b60f9aba83f5362100f068412516108394842f7ce10f863844cb8e116d75846a06211e2cd848764a12586984a4d4e12ce4e84c256e13447b84dfeb613ce96850c6d2146d32852a30e1520218556fba15d3c58592fba16c46c85cf50217b66d, entry 25 0xefa81877d40c4187ed26faf0162b0bcc476406af1e73980e79ea2f25034e7888656a4769c7253f00935ce3ea09bb7530fac2addb41614c24b5b09d5bf2d42ea65a17ec624c40fe16450edb346b3da2f8b2d5c7e66cff68b7888f1c46686e632de7510f93b8055de3a394f594037ca4543f3c15201172d041af683cf76c2c5fce1d0cf311eadd8aa2c54625b5237be2d1f1e9b912adb49612ba5157912bcb459771b0cc7d16a69fccd3801c39d7f4ccf7d48281cb0543cfeda35a49d264e6698da434f4152a9082c557167ab4bf3b5d1b38afe91fd94cc7ecfba5f6d2502b92e91dde193af9425781ae69, entry 26 0x76052a1d814a881238526730b8af1e54308d204d3a9ab38f78c0f31266405cfed0f2498470f82128d4744d3e07940b64e5306741572c00587d2256c7a3b5c462ad76c2d86034df18ab09165178219ddf6869cdf4db06a116e5e329c2663172cd1d5d3e57b771ec11e4f6bc7b56851f5a67a7f774de05ff7d83839aa160b11877d97e25d14a8b672da3559618f4209e44a9b4930fb0a53c7f096d17aa62b9449a88a4a71825e9e364aa80277ca1db72e8eaca1a5791529d1564a9100ceab6529aca12eab99f42b02d43ec7c67fb3b500ad831b9b8fa006eae8fcbc79e46ffdf06c1b620b14c84ec8ad7f330a3d9cfa504f4c8902, entry 27 0x17ce5de2f9cbbc5f323a3be3fa2f7c3516af7d4b25ee7c30bda99697b06b9ef5735fde9b035bd0ee8379cef6af2fefade4bd87bc6f515788d3c6f0765a5dfa1c7bbe1a5b7795086ee81da5dbb078bb4b4c3764058aebd2b85d64680ba9c90574dfdb6e90b98dd0abc2b9e7a277372c4ee62adc5cadcf0b92c15971f8376e32eb9dc4d65cb869717706f3b2e015365be93fdb79f3116ed6bf6dcdc235b81151b6ccc0f6d2d94ed981105b14957b5f17c56b7269ed60147daa367cb50cab569a3c2ed259bada2d27bb41d7f967bff6ace86fd59b163db3230f3659a182c97ce3590e293b1d8953629cfeec42070583c450afe51435e9b0e2bac6b15708a38, entry 26 0x203a50880e942203462a80955ba0163a2801c309ff7ccc7fa1ee9fd918c7f268f5fba1cb7eaa0c1f9ad6c7e2c5e5f7b4537dad7e5f5b6647d2d64df3b3807ccff8df2b02a7c6ae21f0a59a7be7971ee95c77b62f61ec808c7adcf69ea65c37a558f9e8454879ccb75e61ef47942631e3f29f78b6895e1c01b78291eddf873d779a17ddd47d9770968ddb01b9767704dd8b4ac75e2df5d6607d754ce99d404f274b5161d1a1d1741b555cf36db737f975ccc3cd72e1ca5ca48667241de1c7c45a719fbf9c5375970fb599c2a11a7054995bf91126f55dc9bbfeb06ea8d3db7e4716da0361b3b1156c355ddaded7e6abe299a7f657, entry 29 0x6004fb8b0027dc58013eb2c009f116004f64b0027a058013c72c009df16004ed4b00275858013a32c009cd16004e44b002710580137f2c009bb16004db4b0026c8580135b2c009ab96004d48b00269258013402c0099c16004cbcb00264c580131d2c0098a16004c2cb00260658012fa2c0097896004ba0b0025c058012d72c0096716004b18b00257a58012b42c0095616004a8cb00253658012922c0094496004a04b0024f058012702c009339600497cb0024ae580124e2c00923160048f4b00246a580122d2c0091216004870b002428580120c2c00901960047ecb0023e658011eb2c008f196004760b00239658011c32c008dd960046acb00234658011932c008c2160045d4b0022ca58011562⟩
def rows880_0hpick : ℕ → ℕ := entry 7 0x951a1407cedbb360b55274880e18242c486
theorem rows880_0hvalid : rows880_0h.check 1024 100000000 12238600 250000 5310000 4
    rates880h fourthR fourthP X880_0 = true := by decide +kernel
theorem rows880_0hcap : rows880_0h.toRows.guardCheck 100000000 table880_0.size table880_0.right table880_0.h rows880_0hpick
    5496910 5496910 (table880_0.moments 2) (table880_0.moments 3) = true := by decide +kernel
theorem rows880_0hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 X880_0)
    (H : Motion.Source κ cfg880h L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table880_0.size table880_0.right table880_0.h 5496910 5496910 (table880_0.moments 2) (table880_0.moments 3) :=
  (MoveRows.ready H HX fourthRoots valid880h rows880_0hvalid).guard (by decide) HM rows880_0hcap
def rows880_0B : CoarseRows :=
  ⟨⟨49, entry 36 0xb5c1f14b8a36722e1c8aeaaa0da80de0081e77f5d2b466c5eb03c168e7a07fc6127f36625cb3c217b576fa5f6352a272f435064a26ab4e3d996804c2f6e2294a36fa4294853061a346826239444c41964943158794a41789dd083feb4dc053e6cd69f33cfc2cc0b3b98b74ee3a4333c0238f847a2a37b8c1bc43684104913559b51b2343937b0c3323618b032154e558310fd21b53013b95352f1e502d72e306b2062d4ae2f2d2c6b1beb82b93169b02ac04693a29f393f21292dd5f2a286ca187c26fc42e6c259edf77524540becd22842c42f204f6ff191fcb21daa1d63258a0, entry 23 0x14418c675ca64ae1e091ec551c29d221471c3330881b324fd6e71eb7f33b8430751caae661e9c514fb7acc46d6dd2d70439a6599b3d55865befac7a689879e3affdec5e1022b848d968e2dac268056614aa8eb254a277284f134eb270998d752b6c12477a74703988a2fc50cb0b20a03b3f54c07ad214edf551cc8cf35ba3263c58cb82d694241c2099603d5b54544c703d090⟩, entry 24 0x64f13e6a75f973768277e1687c405782ba1f84de568a10bc8d57d891898b95b4b497c74d99da269be9e69df851a0056ea21155a41bf1a62756a83019aa37aeac3e0aae439eb04851b24a0bb44cf5b64f0ab85060ba50f7bc50d7be4db8c04c27c249f5c444c3c6414fc83d51ca3637cc3119ce28d0d022b1d21c15d41236d60aa8d9f4b9dddfcee1c93be7a306ef69f0f15a13fb09cc, entry 26 0x623395991569367e3665a6a79f6b70a5db867126efd8e1c4a09372891f5d13e157616449dbe2a777ddc75e3012679a2de5ea15ed7b68311f12b337d305f9f84eb47ef6d9dff671c80bd0f20681f88280f6e0d921e84482c614afe7860fe361bcfba87d4ce222e3ec899d4ba29f97a8b62e0a311e398d28c9e3836b08eeeffa3f509990b9696466bce92806ba5110b7960c10a5f51159a7f3c67835989ef01ee8d8e17, entry 678 0x7977120010b37ca0024bc1e000503e13000b591cb001a50920003a6731c007d41700010c4a990023e4f62004d2054800a695200016b44460032bb554c00dbf6d4b637ae0d51e88b33d95ac8be36313b864c1ae043ded62f400440ac8800956cd5001460acc002e0c3bc006aaaff800ecb325001fb439a0043de33c009148d280138041e002a1843e005beb30400cdd7c9b0036ebb45d876b5352fa18ccae54b2238d3c4ce18b06980ff7d32fd00114239a0025ec9ec0052be33000baf51f001b12432003c1387c0080c74d00113c5930024ea128004f553c800ab69a580176dee80034946f2c00db46ce7605ac8d46683b31b94bc85e33b12b85fc19603bdf897c0004581bc00098a9c60014d35ee002f0de40006cfe8c000f1d12200206672000456df140094b8078013faf08002b2cf1e005e6cc7000d42d44b0036c5b33d7eeb0f50fa0acc565272138ccc4a617b06580ef7f27310011843a00026728c00053e18c000bda0ca001b75918003cef88c0082a44100117d54300257884e005090dd400ae2af70017d033f003582202c00dae6cb75efabed41681730d945c83632b12585dc18e03be1ebb08004dbf77000a9ae7f0017044ea0031bc174006f186d800f6ad45002110c020046d235c0097bc2a0014648c6002c1762400606f9e000d8cea3b0036a9aefd5b69eb47b9fecc064ff2038c6c47e16f06180ef8823c400137d7fc002a8b958005c5b3b800c79a68001be0312003deb00c0084d6038011c9ecf00261b0da0051ee7c800b147b800184653f0036a88f6c00da8ebb7569a78d1de7f32fd93dc7fe31311d85ac17e037e0875200047b9f48009d847b00157a272003086fcc00707476800f9bb5700217daa00047c5e800099ca9f8014b0af7002ccc1a4006218f6800dce803b003697b1cd736ab74e59f7cbd64eb1f98c2c46616305d80df82e02c0012096ac00279cea800566d79000c354fb001c49b72003ed1bfc0086c6d080120d2d90026ad7d600533106000b415688018a97e60037968ecc00da3ec635c5aa9d3767cf2ef937c7d6303117858c176037e0f6ae40048afdf800a7125f001890a760036df6740075d84e800fce6010021e96680048b7a4c009bec028014fb50d002d70d6600637f0c000e036513003685b13d6ee9ab3e19b2cba64d71f18bec44e15b05b80df84bcce001247546002a078c8005ef714800cd3ea8001ca9f84003fabbd4008899ba80124bf4800273bcdc005477da800b6eab500190d22d00388498cc00d9eec3f5b3a66d1567b32e3932c7b62f7111856c16e037e150d6400497748000a1402f0015fb7780031aa3d400731624000ffb93a00224cb0a004988b08009da530001535b18002df76040064e7dbc00e40a7ab003677b0cd6b6a7b4c79eacb7e4c31e98bbc43e15705980cf8d294e0014302ae002c0bad800638c93800de772e001dde1c000401f6680089a59680127300f0027911d600553786c00b8a00300195109c00393f514c00d9c6b5753ba62cf4e6af2dd92fc79e2eb10d854c166033e3660600051022c000b0c1fe0018f92840037d22940077eebe001016434002285bf6004a0e93c009ee22c801565e55002e6597a0065c566c00e5ebe6b00366dad3d4de9833cf9a9cb664bb1e58b9c42e14f05780cf8e0917001451276002c55bfc00604197000d00519001d0c90e004089c04008a88d20012914bf0027d239e0055d4da400ba29e00019880c50039b6a12c00d9a6b47533a5ed1167972d792dc78e2e710b853c15e033e3a7fa40051a95c800b22f62001929c560038335940078b9fb00103370f0022c3dbc004a88290009fe782801588ad4002eaf4c800667ae8000e7c90fb003665aced4b696f3c79a6cb4e4af1e18b8c42614f05780cf8f155b00147b720002ca9a8c0064e064800e15e87001e439e60040fef70008b82410012b2da5002821b84005670c5000bb50680019b5656003a2de86c00d986b33529a5acf166972d192ac77e2df107853c15e033e20406c004b01c2800a4a95f0016705f00032ae5e000757575801050ed5002308038004b2711800a1423c8015b9610002f1e8f8006791c5c00ead675300365daffd64ea474af9dfcb364a31db8b5c41614705580bf88a8df0012cc21a00293d15c0059ef46800cb30e3001d71a9e004176438008c95ed0012d7dd300286af8000572459400bd11298019fbb40003af2f6cc00d95ebf7591a90d2b677b2cb927c7662d7105851c15602fe429b140052c168800b47c4e00197d4e40038fad20007a6b2300106c773002342a74004ba3c2400a24d890015dcd5b002f695a000684a53000ecbd9ab003653ac6d4769533b999fcb1e49b1d78b4c40e14705580bf9124be0014c25d2002d46e20006248c2000d46a9b001da73920041e4108008d7f998012fa10b0028bbf300057d651c00bea489801a34001003b6bc28c00d93eb13519a52d0b676b2c5925c7562cf101850c14e02fe28430c004bf4e6000a6a4870016b783c00334f9a80076edf300108596f00237d338004c2ceb000a3738f801604fa3002fce2bc00692b65c00ee9ff9b00364baf7d616a2b4a19d9cb0e4931d38b2c40614305380bf8a8cfd00130e10e0029ce02c005b2f40800cdfc1b001dd900800425d000008e801a80131c7db002905c2e005877ac800bfff03801a61bb6003be4568c00d91ebd7581a88d27675f2bf922c7462c70ff84fc14e02fe2c2d58004c7c96000a7cd4f0016e050a0033aed680077c7cc8010a3faa0023bda5c004caa28c00a47f0e00162d624003024e840069e276800f082dab003643af3d5f6a1b4999d5caf64871cf8b1c3fe13f05380bf8b659c0013303be002a188e4005bd2e9000cf7967001e0f6e20042cbfa8008f6b6b80133ba1b00294841c00590409400c124d4001a8f02b003c5be94c00d906bc7579a84d25674f2b9920c7362c30fd84fc14e02fe2f9fbc004d0715000b0cd770018f62140035f248c007890ea0010bfd560023f8b28004d3456c00a5c66180165a42400308a7b0006ac3fdc00f26122b00363daefd5d692741d9d2cade47f1cb8afc3ee13b05180bf8c46e000134a9e2002c4a7f000641299800d84fab001e391e4004332e2400905a9c80135e9c30029930c20059a70a400c2bee9001ac7ed7003cd4a90c00d8e6bbb573a48d06e7472b591ec7262bb0fb84ec14602fe333480004d7254000b1ccee001a228bc003a69d2c007d87f20010d9a9c002434bc6004dc0ddc00a6f2ef00167debd0030d4f7e006b7b71400f4444a3003635aecd5be91b3a1994cace4771c78adc3e613b05180bf8d555600136ec48002c9c5c80068ed15800ea8d8a001f823180043af7ec00916223001381e650029e6a2a005a7384c00c49299001b11d63003da850ac00d8c6bab56ba44ce7664b2af91bc7162b30f784cc13e02be377e00004e04b2800ab2760001751fd60034a85d0007a19a58010f8f3b002476e62004e40d6c00a8037a8016ac79900314a222006ca3dec00f795ff300362dae8d59e9ef4859cccab646b1c38acc3de13304f80af8e44be0013938d6002af16b0005d9de6800d342b1001e9b51a0044174cc009253440013a1b4c002a2a5be005b01e2c00c5bad3801b3f933003e216acc00d8aeb9b563a79d20672f2ab919c7062af0f584cc13e02be3ab2d4004e755a000ac2100001774af60034fa8b8007ad56300111044f0024a79e2004eb35a000a912778016d00fe00319421a006d5abe000f97a69b003627ae5d5869e347f9c9caa64671c18abc3d613304f80af8f3c510013b05b2002b31174005e2b3d800d4b56e001ed48c800448b51c009348820013c58cd002a76d76005b921a000c6e630001b6dcc2003e9bd1ec00d88eb8f55da76d1ee71f2a5917c6f62a70f384cc13e02be3e9a84004f0d53800ad67020017a0cd200355681c007ba72b00112fdcc0024f0636004f5d14c00aa838c0016fe4320031fc9d6006e428c000fb5efb3003621ae1d5669d34779c6ca8e45b1bb8a8c3c612f04d80af9013a90013cda4a002b71830005eb9b7000d5dfc1001eff93a0044f4d30009424890013e279b002abb4c0005c37a4000c888bd001ba7d28003f14fd6c00d876b83557a73d1d67172a1915c6ee2a30f184bc13602be42a234004f8507800b663c8001accca8003be93e40080c39b80114a9b40025282f2004fd280c00ab99728017284a5003255f6a006efc0f800fd491cb003619aded54e8e7389989ca7e4531b98a7c3be12b04d80af9117b50013f4ce0002bc5260005f6e2e800d77c21001f398a200457514000954bd5001409e42002b10e5c005cf28c800c9ea8d001bd5a47003f8e322c00d85eb7354fa6fd1b670729b912c6d629b0ed84ac13602be462688004ffe82000af77400017e9950003601364007d3eb9801167f7a00256609e005054a0c00acadba0017522e90032c0316006fe67ac00ff2e12b003613adbd5369bb46b9c0ca6644b1b58a6c3b612704b80af91fbda001413890002e0aab40067f6f5800e0b08c001f656b60045d50100096134c8014272ae002b4d4aa005d85ebc00cb9400801c104ec0040076d8c00d846b67549a34cfd66ff297911c6ce2970ed849c12e02be49c38400507ab9000b085a300180ea9800364e3f8007def01001182e090025a46180050e678c00ade42d00177668e00330acea00709e5540101133db00360dad8d51e9af4659beca564431b18a4c3ae12704b80af930e090014333b0002e52e58006ce217800f34d020020b03860046423940096f65e001444edd002b93a88005e18a7000ccc266801c3edb8004082366c00d826b5b543a31cdee60f29390fc6c62930eb849c12e02be4d78780050f998800b9b6b3001b4997c003cfc4f000831e7480119dfcc0025e335a00516a77800aefb9c0017a0bfc0033645820071561780102f88fb003607ad5d5068c3379982ca4643b1ad8a3c3a612304b80af93fe610014534d0002c893ec00610bc2000db240f001fc3a340046af1400097f254001465f5a002bd9908005ec22f400ce28c9801c6ccaf0040fb948c00d80eb4f53da67d1766eb28f90dc6b628f0e9848c12e02be734e8400599e5c000c34817001b909b4003da162c00847aad0011ccaa900264855c005248a3c00b0e6080017e038e0033f5c680072edef80107921cb0035ffa9bd3268af36f97dca2642b1a78a0c39611f049809f9db08d00168234600310d7b0006a70ab000e60be20020227c000477e2fc0099b9bd0014a8a08002c6e55c005ffdf0000d1030d001ce9dac00425fb72c00d7e6a674c5a29cf7e6d728790ac69e2830e5847c126027e7ae510005a9a3e800c57136001ac750a0039e23e000816af50012013e00026bbff8005347e6000b31fcb001836b4b0034bf12000749a568010b6bccb0035f3a96d2fe89b3d99b2ca0641f1a189ec386117047809fa028250016d942e0031cab0800707279800fb885e0021ce75c0048ad204009c59bd801503306002d32db40061ad5f000d4bead001d6c0a800439320ec00d7aea4b4b7a22cd7e5d727b904c6762730df845c11e027e67f2d800548eaf000b925fb001936b2a0038e972000840961801263ef800279283e00550f5ac00b70be60018c309c0035fbb960077b8dcc011441e030035e1ac1d4669574399aac9ce40319789ac36e10f045808f9a872500153a77e003097a60006da510800ecfc9c00211ef540049bbe08009e961100154f00e002ddd35600634a64c00d8844f801e055b600454e4fcc00d77eaff515a1bcf166a3271900c65e26b0db843c116023e735a0000562170800bc7fe90019aa7a80039f37a400866d720012b7199002844ffc0056a179c00ba9dd7801941ac5003716858007a28754011a1655b0035d3ab9d4269374299a2c99e3ef18f896c356107043808f⟩
def rows880_0Bpick : ℕ → ℕ := entry 6 0xc70beeb6caa89a381d69648e2040c2
theorem rows880_0Bvalid : rows880_0B.check 1024 100000000 12238600 250000 5310000 6760000
    rates880G fourthR fourthP X880_0 cumU cumV = true := by decide +kernel
theorem rows880_0Bcap : rows880_0B.toRows.guardCheck 100000000 table880_0.size table880_0.right table880_0.B rows880_0Bpick
    5728394 5796565 (table880_0.moments 4) (table880_0.moments 5) = true := by decide +kernel
theorem rows880_0Bbound {ι : Type*} {I : Finset ι} {w t : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 X880_0)
    (H : CoarseSource L (rat 100000000 250000) (rat 100000000 6760000) (cfg880G.E*cfg880G.V) I w t)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table880_0.size table880_0.right table880_0.B 5728394 5796565 (table880_0.moments 4) (table880_0.moments 5) :=
  (CoarseRows.ready H HX commonQuad valid880G rows880_0Bvalid).guard (by decide) HM rows880_0Bcap
def rowsBase_0G : MoveRows :=
  ⟨⟨24, entry 35 0x7dbf37c73ee2f0c22d5e972db9e6b426e8649217f2ea8a994c767076376b69f5c337a7bbdffd7536dc7437fecaa7d9cf1784c84392be3fe3fc5244b3e169acc6ec5d1c4d5a97a0d8c686d3ba6a8e286f93ef914d18bd24a98376a77f2c3ccede24f44ac3d898e45d729246a8c0d, entry 23 0x288318d060b798016b2742d245c5a47a0b38d116515c2ca22c58c228b07ff15ef722b9dcc56b968ac6e7156cfc2a585453ac48a552014696e2890ac501be09d2932e44822607604b03d090⟩, entry 25 0x17a2922bd264fdecf4c6f76b737bf20ebe1736df1ab62f94e9d7ce3d0beae7bdf75936fc9fa97ec98dbfa1bcdfef66f00ea69812d4ec111cb60b73c7072dc3848fc2c2e440e1daf6710013f88bfa5, entry 25 0x795bd53e5a0c2457241355b1a9f22e851bcf929ed40157ac52afdf465bd7d2afcc4e58cda08cd6a756a17e7b6b0961c8912eed735c7c97f7c06ac2613ced7148b4690ae254c6d0226e97153e54bf, entry 27 0x176a44e302863670dcb7cf0d59d9f038bd3fce50e8317e790d032a2276c3e483116496b5aad39b8c7a8b7017545cb0eae788c16dcc94afc886364eea1ed1c35d9b31ed3b8f56087845505015890a0e8a20c3b73e9, entry 27 0x5d69477ba97ae971ff66ae0b4e95be1257b75630f6dd1cded9e9975b05534b52752f687d612cd4204592e40cb16269160c3d5abb51dcd69b569aaf32f152536ba9d2aa65253605a115ca737935f266f717cb7b644, entry 25 0x16b1b81b531045959f66c5bbeb6195afb0259057bf906bb5e0d5c5d63acd95c55bf76ea87ccb5173e6a74ef352eef9e8ea27b42c8669e44eb4dec64a65655b2bc7a0915563c565e92215c150a213f, entry 29 0x18013892c009c116004d54b00267e58013332c0099416004c74b00262458013072c0097816004b68b00258658012ad2c0094b96004a04b0024c0580123f2c00909960047ccb0023a658011a82c008ba160044c4b00223258010fc2⟩
def rowsBase_0Gpick : ℕ → ℕ := entry 5 0x18bdab49ca307b9ac5a928398a418820
theorem rowsBase_0Gvalid : rowsBase_0G.check 1024 100000000 12238600 250000 5310000 3
    rates880G thirdR thirdP XBase_0 = true := by decide +kernel
theorem rowsBase_0Gcap : rowsBase_0G.toRows.prefixCheck tableBase_0.size tableBase_0.right tableBase_0.G rowsBase_0Gpick = true := by decide +kernel
theorem rowsBase_0Gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 XBase_0)
    (H : Motion.Source κ cfg880G L I w t N) :
    Prefix I w t 100000000 tableBase_0.size tableBase_0.right tableBase_0.G :=
  fun _ hi => (MoveRows.ready H HX thirdRoots valid880G rowsBase_0Gvalid).prefix (by decide) H.nonneg rowsBase_0Gcap hi
def rowsBase_0H : MoveRows :=
  ⟨⟨24, entry 36 0xc39255439ae263c71c63e928d1e525030c614ba43f07e45f7036c441137bee63cd26246e3915fba5132d4d90e82dcd6c1a629abb5fe026373e4e12348a764e20c3aabc31d960ae4b1af621c60181946bcb16505e66314c50b8a51301f14d7112cbcead0f34e55a60e9cb9a090de9e7259, entry 23 0x288318d060b798016b2742d245c5a47a0b38d116515c2ca22c58c228b07ff15ef722b9dcc56b968ac6e7156cfc2a585453ac48a552014696e2890ac501be09d2932e44822607604b03d090⟩, entry 26 0x1f61a537d8fffdf73f8d7defed9f7ffe37e10089f880717e30349f901447e60971fa03bc7ea1591fb07557ee2645fc0c197f341e1fd958b7fa75bdff643a800af2e01372280a1d9e044ac0813abea05b8c2, entry 25 0x614fe5338fd7a2098492bfede9c79165159382a2ca595cfee4b41e075f7040b245509a5a1eadc23c0728d44bb6ff35f463050616ac8a9bffc805e7a553863382516a4306b573edcac804f36cd639, entry 26 0xc6d39634b70e117d5dd4d4766d42e3c9540bc455d0db85a62e7975b2d963476f1a385296e44afdcde7157887121f5c7a8849b1e62e333b94894ba6c7169a1923d2a82d48b477f0f08ac85c6f9e0b347d65, entry 27 0x5ef5c3ebdd153f7a3891af2fd055e480b3bc607997860d16efff875de7712bb6b71f760c0a6ea7a21dd1a739b9c90c172b5bfae2c43cdc00bc7b70db696c9e39ad62549da3ac00b30743561eaffec0b692d79173f, entry 25 0x1efbfccf78dc1faad767d0f37fe7594cf31b9df944e0fc7dc45e2c70cf039d9778650fb76f0dd94e41eb6e9c75190afa13df7ccc639e3c27bf0de97b7eb0d5b9af14d92bff6a0460b4895f59f563c, entry 29 0x18013cd2c009e396004e74b002710580137d2c009b996004da0b0026bc58013532c0099f16004ca4b00262a58013002c0097596004b5cb002570580129a2c0093916004950b00246c580120f2c008ef96004684b00231658011702⟩
def rowsBase_0Hpick : ℕ → ℕ := entry 5 0x18bdab49ca307b9ac5a928398a418820
theorem rowsBase_0Hvalid : rowsBase_0H.check 1024 100000000 12238600 250000 5310000 4
    rates880H fourthR fourthP XBase_0 = true := by decide +kernel
theorem rowsBase_0Hcap : rowsBase_0H.toRows.prefixCheck tableBase_0.size tableBase_0.right tableBase_0.H rowsBase_0Hpick = true := by decide +kernel
theorem rowsBase_0Hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 XBase_0)
    (H : Motion.Source κ cfg880H L I w t N) :
    Prefix I w t 100000000 tableBase_0.size tableBase_0.right tableBase_0.H :=
  fun _ hi => (MoveRows.ready H HX fourthRoots valid880H rowsBase_0Hvalid).prefix (by decide) H.nonneg rowsBase_0Hcap hi
def rowsBase_0g : MoveRows :=
  ⟨⟨64, entry 36 0xeda0aaf52d5bf7aedb9f7924c637f261c9bd69b2ba23c61780209a5a6c9036254534c3a54efe89c434a4b52bba4262f6de03bfe1b74136b72ae2a3249372463053e292a2e83d36992cd5032eb2b440012c29cdc9f7c286fc96512727b42a625f38b94a24d18daa023c02816022bdf961421c9c2d6320e26b3612006f27ac1f3675a0c1e70248011db34598f1cff304531c53491bd1baf05b971b11e49191a7b7182619eb41ad61960f257d18dc2796d185c8fad917e1ddcaf176bc954d16fa11b0e168c7884d1622c61e415bcc4fb3155a44c5714fb17072149f1110a14648179214460b49e13efe047f139c6d2ff134b90c5412fd2c7de12b123da612675ae21121fb8b5311da24a651196886f71154ce8d21114e33ab10d6b1c81109a29aec105f38839, entry 23 0x288318d060b79c616d3002d64e85a48b8b48f41671a22ca2b8594458b1845160ffe2bdee4573b98ad750158e5a2b1c2855b738ab6c4154d422a99f854b2d8a8638150c2a29d7c853ae78a65ac14cb1229559852aa18a45201469fa28d3685125b8a24941428e2285138502158a040813e7ca278f084f1cf89d37c13a6b2270cd84e18989b2f013659a268aa84c9499722871324c82609044c10f0971fb12e3b02586d44b0c909516f1282982504a4498830930e31241802482744883d090⟩, entry 25 0x1901eacc82104642e72b22636391a9bdc8f2e8e4887c324bc31929a4ac96b4364d3c73278fb99440c7ca5ceee53d9e32a663f956fd1cad647e57a5632c4c5b96630fcb4ffe65b73d72e33f797570ecbca16e5f4567301d27984bd9cc4496e631a3f3207ff99417cccbf84666f28b33f4979a3803cd3ae566ace8335e30d9b2f7bcdb6c0e6eae5f37d37b9c27f4ce331ee72925b39c6059d217fcea534e75803f3b3d639ddd66cf0e17e796c2f3d33f79ed8ffcf8c0c67d5d1b3f2d159fd5e4d00aa9e81536b4128f1a0d42e, entry 25 0x5848252e8a941af0ee0f1602a845e7144ebfea3c733d286510991dd04ef15729c18d95f6636b7fa385ff46630f09398f12f2cb3f5e677273b49ebd9ac049cd97baf6e73e0b811c75c734bce6e205750f4cbb54225e0f092f3963b7b55643e6d919f97214ffb36b8152d7c16409a10e61f0b4eac87119d443c3f22770431678dd8c99b546f9fca3d2d55213fb991f1a749a063252353f2baeac96ade2cb8f75a619081334e099ae7abce1311a7589e33d397b9fd4fe5085a4e88fead46e461a4a2e352e8eb69bfc3d50553c, entry 27 0xfed937219ca324e031f0af27d798126ed32325c6685bfc8d8670c1bfba8939c816e7a8fd2902841ba1ecb6246f5d0690f574927e7f725b9feb4ce90c69cb2f993f16512896cc25291c62a7e4aa1553df6ab54b7958005bcb2a8d816a972c2dfa4ee5d410babd166a17f4ce8b08c9ea625d586c73f57993813db30faed675cef4d1323f9a75007b586d5d6c4634edafb601bad0d0b7f4e90711e9e8e4a5545ce18213a5c65a7581276ebd6065dc73063c270ac797f124f55f8ddef81063e884a97e40cf4fee20320284e3c0e8c318301f5d08653d6158e21c34a649, entry 27 0x5e78e8dbcbd5b178136caed4af0dd4c269ba39bfd73b490ee5e78b5c8c458b8b63b96fdd466dc8bc8db297efb57e98d6a25596d2964b5a1ba1cb3c7b9566add86cb93575938b70b1fcadb630d1aec43c10d84b053b01b9635f3f3f6bc88735751825ae224bf5b3fd26b46f47d64afcbac0e55f5709b2aabe5e25536131a9dcd4b5296e86a2dfdf5411282a78a6c54de0786994eb3d2da56ca5132a148de1e68f211e518f5e3a2ae4c944e4af6870c02d0884f6a05b15d3f449427b987ccf133a09d63291393833e6f448ecd810f39a2ee2f32ae80a61ec36cbcd0a4, entry 25 0x188b672c401ace168303066e0f80c5f3bfc54adf9352afa1c137bccccbd44c45dff32eeacf1972c980b8112a5bb2cd6dae3636c15b7b55ba05a558eecfe53f668c5db291b458edecec4926160d7d1afb1c1577b0e6b8e3c75af470acb9e6d5fbfaaacd16d54de17a9a801546f966a0521b4e9006a67996d2d4996935b374804b3a32bc9512987285e05f4135b19fbb404f6c9ea77d2fd3a1b629c7523ce120166cde753490dc99565ccc30a8e5da4d92cdbdd956f60ca36b724d9fed24bdcc91520fc820a6a3cb1ff1c26f0, entry 29 0x18013c82c009e116004eb4b00272e58013822c009bc16004db4b0026c458013582c009a696004ce0b002646580130e2c0097c96004bb8b0025c858012d92c0096796004b10b00257458012af2c0095296004a68b00252058012852c0093d960049c4b0024cc580125c2c009289600491cb00247a58012332c0091416004878b002428580120a2c008ff960047d4b0023d658011e12c008eb96004734b00238658011b92c008d796004694b00233658011912c008c59600461cb0022fc58011742c008b516004580b0022ae580114d2c008a2160044e8b00226258011282c0088f16004454b00221858011032⟩
def rowsBase_0gpick : ℕ → ℕ := entry 7 0x407ef5e3b74e5c376cd5a3362bd6294a88f9b2c3c609
theorem rowsBase_0gvalid : rowsBase_0g.check 1024 100000000 12238600 250000 5310000 3
    rates880g thirdR thirdP XBase_0 = true := by decide +kernel
theorem rowsBase_0gcap : rowsBase_0g.toRows.guardCheck 100000000 tableBase_0.size tableBase_0.right tableBase_0.g rowsBase_0gpick
    5600000 5600000 (tableBase_0.moments 0) (tableBase_0.moments 1) = true := by decide +kernel
theorem rowsBase_0gbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 XBase_0)
    (H : Motion.Source κ cfg880g L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 tableBase_0.size tableBase_0.right tableBase_0.g 5600000 5600000 (tableBase_0.moments 0) (tableBase_0.moments 1) :=
  (MoveRows.ready H HX thirdRoots valid880g rowsBase_0gvalid).guard (by decide) HM rowsBase_0gcap
def rowsBase_0h : MoveRows :=
  ⟨⟨65, entry 38 0x80fb361a3203ecd868c60aafa811d0f7f92d8234492c6a98aa0d6801d23d01696607bbb69fc31b386fda8461344c7e715f1f55b9c50040349312607296d043f8f1b7d0fcd59d26c3b109aa000ddb5d62203435882aa0c55d5aa8c2ec4f54f20b1ccdfb3c2a590e56a0a1bbfe74c26aee04f30944e12ff82398964f9088e97f78c20f5bf93b07f1ff4df01eaec3c4b076a0362cc1cb2121fa06f2d1b9101af24d33006897bf81819651ccb6062bb8394018026168005d7b7226416c3a2eb4058c0564b015a3a77cc0547757364149e2ceff0509104bb013afb1c7204d00979b412d54c023049bb66f38120c8a12f046b877fd411535bd04043f03554810a800c8f0415c207e01008f8da603e37526f00f2ec211303bab939540ea943fe4039a70aa040e2c479d0036dc06fb00d48bf6e1033838af040c7edf991, entry 23 0x14418c688318d060b79e916f38c2da68c5b4c00b595d16b2742d245c5a47a0b38d116515c2ca22c58c340b18451610442c1ffc57bee0af7b915cf2c2b5dcc56ba80ac72d158e142adb9c55b620aa6a1154cfc2a596c5431c0a861514ebe429d73c532d60a658914aacc29550c522900a34fd1469b42892dc5124a0a147114289c2810ac5020409f3e513c784278e7c4e9be09d35913866c270c4c4d97809b2cd1345265c89904c12089821e12e3f625c7604b0c909514c12820c24c3004903d090⟩, entry 26 0x817da9605f6a581870d2065bcd81a6dda06db2e81c6bd6075acc81e6ace07daa98206abe085ac68226bb208db238246daa095bc282670aa09dca382874b60a5dc882a79d60adf3382c800a0b60e382e875a0be2da8308fca0c651b832995a0ce7a5834a41a0d6a7a836b0060ded9c838bd2a0e710c83acb860ef4cb83cdb260f78db83eec0a0ffd3e840fe3e1081f484311c211070184526a2118c658473ce6121223849549212983c84b6db2131eb384d884a13a588850555a147081852d16e14f84f854f172158084858248a16922d85c6e9e17a593, entry 25 0x77d3d43be9ea229a7794a5dd8bc3418685bcf38d9ee1e95f1104d6b48a07f748a02f2608b553d7514a510795595f5ac44be96d956abc577c60de79b1bf961983cf0d11fbf6b023236b393dbefe80e418bc744e1bbb42ba1e2cc04f5ae8f7cf2bebf82efa04442d06294c851109438344623d5bb15bc0e8cc091474ea5e41d1d5248c809412e64aed49a5e75e332b7819b1594ce658de79f1eb4053ada1d35051bc82a946c574d733ea854bcd4f6442b220395d41f6b02c72d8da85ecceb7b697bf4b7bc5fdd58662f66f1580fb8f, entry 26 0x1d813cc7604f3221b128a301be2e7cedcce79ae384f800f2a95140c064112782d484c6e52f4a024f35b3549e99455a421162d77c5bb21457a6b8961720d990e4a966f1959a671f46c3af61bb37b77156405cf52ac7649e55e2da1d7b1b295f5e1357fce69e0877de84675761aabb588e912e2c88768d565863e184491b18824f63fa95fcb5e6073889a39c16714e079e6a58681f9cca28fffa927ca3a6ac186a2dbe2aabfeeeb31c77aeccab6c342edb2d36eed35398b823dcaeb4c8cbcd0e32fb37f8c0ca9730b1b08c6be4d72ad5eacead20f4a9854, entry 27 0x2f9cbbd5f3977abe5a4137c606e2f817455eed878bdafee57b08db6f5622ede96235bcff9cd79a518ef2944fde3b98bbc48e3578344eeefabf05dddaf6bb8b4e376b58faeca7265d7c28cbac65d17527d46e983d95d16bfab9f98217389f96e63fafdcad26ab9241e771dab76e2d80b5c3f082b8458137018a3edf49fedbcc033b75ce316e42242db923c5b53ab7b66964b6c5569ed7ad0cdad5857b56a0796a50692d396345a5105bb45daad6830cc2cf48dd59c58c3b34303b65f3e5ac9fb6dd90c4a3b1cb4f562f9d62c4b57cd86e523b0377df5f1a5e6bb75a5d713eb5, entry 26 0x80e942203a50880c0d9a01f0d08037359ffc7767fac299fd98677f1fac5fb63807e91b3df928997e0235df6e7867d71281f4a01e7cde7f1f252327c4a2f1effd927bb42c1eda20f7b1c699eb3f727a82da5e8d58779e7705e66413794a1c5e3ead878aacfde1699b780979ddee01977660a5dc4e0b76c06e5d9b3277618931d70f20756e655d461a574c1cfdd1aa5b7412bbdcee8ec736111dcc1cf472acb95c9460c71f596dc663c5713b8f5c375af707e835c07b476f7ec39bbeb746e97dc5b8cff26dcf375b5a6266c9b59daf25036af30d9a8622c, entry 29 0x30027dc58013ee2c009f416004f78b0027a858013c92c009df96004ed4b00275658013a02c009cb16004e30b00270458013782c009b696004d8cb0026b2580134f2c009a296004cecb00266258013272c0098e96004c4cb00261258012ff2c0097a96004bacb0025c258012d72c0096696004b0cb00257258012af2c0095316004a70b00252458012882c0093f960049d4b0024d658012622c0092c16004938b00248a580123b2c00919160048a0b00243e58012152c009061600480cb0023f258011f02c008f396004778b00239e58011c22c008dc960046c0b00234e580119e2c008c6960045ecb0022d458011582⟩
def rowsBase_0hpick : ℕ → ℕ := entry 7 0x417eedcb86ed9ab464c172c54a12a23c6cc141e24384
theorem rowsBase_0hvalid : rowsBase_0h.check 1024 100000000 12238600 250000 5310000 4
    rates880h fourthR fourthP XBase_0 = true := by decide +kernel
theorem rowsBase_0hcap : rowsBase_0h.toRows.guardCheck 100000000 tableBase_0.size tableBase_0.right tableBase_0.h rowsBase_0hpick
    5486947 5486947 (tableBase_0.moments 2) (tableBase_0.moments 3) = true := by decide +kernel
theorem rowsBase_0hbound {ι κ : Type*} {I : Finset ι} {w t N : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 XBase_0)
    (H : Motion.Source κ cfg880h L I w t N)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 tableBase_0.size tableBase_0.right tableBase_0.h 5486947 5486947 (tableBase_0.moments 2) (tableBase_0.moments 3) :=
  (MoveRows.ready H HX fourthRoots valid880h rowsBase_0hvalid).guard (by decide) HM rowsBase_0hcap
def rowsBase_0B : CoarseRows :=
  ⟨⟨44, entry 37 0x1d0939b72ad883e5848c92f8e7535f422af77ee8ab4a4566ca71cb6732e903f4e17ed28ee44b469c0d6850b5a4512a64b7303352341a98008ab2c406642270b5929f99b94774f1dcb34ac73d79d821378de40cf9aac2c6cc0cd1db47b462af8afef2f8682af496e879cd3cb0d60066255616e6a2294173b4c93f300bf709a7632cf84acad5d6a243dad9c51191f7e9b08861bf42242321da5620261ed420f9f0635087980ff1103983ecf7f1b4584a818cf411842c603840d8e2dde8ebd314a08a64b09cceef11c499b7e0922354ece8b, entry 23 0x288318d060b798016b2742d245c5a47a0b38d116515c2ca22c58c228b0822160ffe2bdf7057bdc8ae79615aee62b5d40563968ac70a156dce2adb10553508aa67e152cb62a18e05430a8a75f214eb9e2996b0532c48a556614aa8629148051a7e8a34da14496e2891c450a158a03e513c6f8274cd84e1499722411303b02586484a83d090⟩, entry 24 0x3f23564165bc4f89cf560ed45937b25c514b5f5d57625d2c65515a6b1cef6df4d270c557738dc4765010790b3c7bc0687e70c5811b1b83c08786614d88fdbd8b96008e2a7190ba1a93475d95d14f98582e9adacb9d5bde9fd8e2a254bda4ccbaa743cba9b72dac2901ae9920b3718db84497bd0f2cc4339ec8efb0d3e0b9d95a4ee052b7e4f2bc, entry 26 0x199319a66ec045ac82ef6d39cc5b91c9b6f53a05c17fb3716c461c9ddc874900bdd66c4c76a7665dec92178beb2de726977ad498def84627cec149f7dc637f021f60034da81183ca088d9d832c9ae10df5a85431261939d98757a4e218ca2896c5ca29e03f8b816563234c68d96a163a84688fac35246fd2d93d59c257a50f990732a6c6e319ff2ae2898825a57fa629e48d6, entry 678 0x18805fc003791fb8007d814b0011873700028c833800613a62000db72e2001db2c0000403c994008acd448012cc4c40028fb77c005a7830800cd64d230037a1ba4db5ecb75d5a5dce4e5fb2698edc5661bb075811f633399000e219aa001fd75900046fb17000a4b3b000187fa0a0037450400077a438801029d150022e7f60004ba7b0400a5052b8016c550a0033b1d04c00de6ee6f6c5b24d71695b387978c97e3a715386bc1c6043d9501d40039a04400081c550001213dfe0029f95cc0063e1e2800e15991001e7e4ec0041e6f84008e66f300134e237002a1e520005cf074c00d320033003777b8ada8ec535a5a47cdbe5b724d8e2c51e19f06d810f665c92000e939ae0020d148000491558800a9860d00193573e0038df1fc007b19f58010a015b0023eb77e004de731800aa13040017828df0035880bac00dd9ee07691b0bd656903363968c91637f143866c1ae03fd9c163c003a995a00083eddf00125d1da002a935f000654b4c800e4a3db001ef1e3a0042e734400908d39801399240002acc640005e92ebc00d7381eb00375db7dda26c1f58da3dcd7659723f8dcc4fe19306980ff6790ee000eb9ace002126b4c0049d571800ab360800197028e00395a82c007c2ed58010c9a3800244a096004eb517400abd6978017bec04003613a28c00dd56de7681b03d6168e7359964c8f636f13d864c1a603fda0880c003b368d0008d30920014740ba002cdde6800663889800e695a0001f3302a00436fe300091c38f8013c56bf002b288e6005f62d7400d96483b00374db75d9e6aff4f9a36cd4e5872398dac4ee18f06980ff68b8c2000ee2392002180864004a8e1f800acb81a0019ac7a60039f11e0007d7d8e0010f63ce0024a9d6c004f8533400ad9db6001806cde0036da184c00dd16dc7671afbd5de8cf34d95ec8ce35f137862c19e03bda43114003bbbe5000867c5f0012b58d0002b5ba1800671bf6000e88ef7001f799660044190a4009343ec0013f99f3002b9a78e006082dec00dc7ecf300373fb6ed9aebe3571a30cd265772318d6c4d618706780ef6a547d000f16cec0021ef440004b8add000af0340001a0146e003aad710007f17fc80112e90900252636600509ab8000b00e2b80185d9600037aba6ac00dcbed9b65daf1d58e8ab33f958c8a634f131860c19603bdaadba0003c94a08008842740012f5fcc002be8bc000686368800eb854b001fe0af00044fb53c0095378b80143f537002c438a0006201bf000dfc4523003729b63d95ebbb55da28ccee55f2278d2c4be17f06380ef6b67c7000f3c9a20022432b8004c4641000b0a359001a3cb5a003b305fc00803b6500115753300257c21200516106800b1de9d00189a8f1003836f62c00dc86d7f64faead556893335954c88634312d85ec18e03bdaf4e38003d2fe080089786a00131dcba002c4a97400695345000edb8a500202e92a00459f1d0009690b700146cc33002ca0c320062d1b7400e1f105b00371bb5cd926ba3551a22ccc654b21f8cfc4ae17b06380ef6c68ee000f5be5c002282420004cc95c000b1f2e5001a713fc003bacdf000814f1280117b1a00025ccb5e005217afc00b388770018e507400390640cc00dc4ed67643ae5d52e87f32d950c86e33b12985dc186037db40c08003dd36a8008addd800134f182002cb6dec006a4851000efd1950020790340046454680097edde80149f0e2002d165fa0063fc35400e530b1300370db55d8eeb87543a1ccc9e53b2178ccc49e17306180df6d7c23000f85ae20022dd2b8004d914d000b3a8a1001aaef04003c33bd8008265990011a20b90026241f40052e155400b560fb001922bf20039920e6c00dc1ed4b635aded4f686732394cc85632f12585bc17e037db87bcc003e5c300008c0f90001375fae002d0e894006b210f800f1d0100020bf6920046d6e8c009935140014cd4eb002d820060064f423000e761fab0036ffb4fd8beb6f539a17cc7e52b2118cac48e16f05f80df6ea084000fa8c8800232b37c004e2fb6800b4eb5e001ae1a2e003caae2400836d420011c69ca0026764b200539b48400b6db318019570f4003a1e51ac00dbe6d33629ad8d4ce85731b949c83e32712185ac17e037dbc9888003eebda0008d4d5a0013a23d0002d7004c006bfd29000f3ae8c00210190c0047759a0009a98870015007cc002df9c400065ec8e400e9907a30036f3b49d88eb5752da12cc5e51f20b8c7c47e16705d80df6fafb7000fcd94200237c3c4004ee39f000b69770001b1d39e003d2ce2400848b178011ee7950026cf99e00545606c00b88cf6801995332003aa9e38c00dbb6d1b61dad2d49e83f313945c82631b11d859c176037dc0f4d8003f827f8008e979f0013cfed8002dd3f8c006cdd56000f5ba90002149908004809ed4009be51680152f6c3002e67006006721a9000ecf795b0036e7b43d85eb3f521a0dcc3e50f2058c5c46e16305b80cf70ce7e000ff41640023c7c7c004f7c51800b7eae4001b51a7e003da715800859873001213b700027231ea005525f3800ba72df0019e2a33003b84556c00db86d03611acdd47682f30b942c80e313119857c16e033dc58e4400401fe18008fcbb00013f6c24002e32668006dc18a000f7a71100218d6700048ac66c009d506a00155ebf4002ec658a0067f36b800ef2b2cb0036dbb3dd82eb2b517a08cc1e5031ff8c2c45e15f05b80cf71d5f900101c25600241e87800503a7e000b98731001b8af42003e2c6180086bc8d80123c5c400277e09c0055e369c00bc2b13801a21a23003c10772c00db5eceb605ac7d44681b30393ec7f6307115856c166033dc9c9000040c357800912c83001426fa8002e9ab70006ea8dc000f9c04c0021d6faa004943644009ea25580158e42b002f348220068ef97c00f15b8d30036d1b37d7feb1350ba03cbfe4f31f98c0c44e15b05980cf72eb9c00103cf8a0024674e40050dd35800bb0e2e001bc57ec003eb44400087fc7b801268b760027da7920056a36ec00bdabac001a56230003c9d472c00db2ecd75fbac2d41e8072fb93ac7d62fb111855c166033dce3b68004149af00092551600145049e002efda84006f9530000fbbb30002216e400049d09a8009fd9800015b9de8002f94ad20069c17f400f38ecab0036c5b32d7d6aff5019fecbde4e71f58bec44615705980cf740eb60010681e80026e112c0059da77000c4dc29001c00ca6003f334f80088fc94001288c5f00282105a005751c0400bf69db801a95a53003d293d0c00db06cbf5efa7ed1f67f32f3937c7c62f710f854c15e033dd247cc0041d53680093869e00147a964002f598d000707324000fde400002268150004a8456400a14ed28015ea1f20030045ba006abfc5400f5be9530036bbb2dd7aeaeb4f79facbbe4d71ed8bbc43615305780cf75181700108bb6a002732f68005f07bc000d84d00001d5ffa0003fb4118008a16958012b2e0e00287ed8200582972400c161f2801ae67bb003e10e74c00dadecab5e5a79cfc66db2eb934c7ae2eb10b852c15602fdd6863c0042663c00094c1f90014a1ad8002faf17400714160000ff99090022a3ba8004b13e4c00a2aad1001620445003082a2c006c03f9000f9608930036b1b28d786ad74ef9f6cba64cf1e98b9c42614b05580bf762dcb0010b0a9e0025616480052efea000bf8a68001c6caf600402c938008b34188012da1ab0028d64b60058d7cfc00c2b068001b1b1c5003e9e6b8c00dab6c975dbab2d3a67d32e5931c7962e3107852c15602fddaf4e80042fc928009606e00014ce2ae00300eba00072262b80101d0760022f108e004bb188c00a3e8a00016471d00030d62a8006cd65a400fb968730036a7b23d75eac34e59f2cb864bf1e38b7c41e14b05580bf77283d0010cdc660025a23b000538197000c0eb3d001ca16880040a6874008c3ce60012fe8600029261c2005989ed000c47986001b5c19b003f2be74c00da8ec875d3aaed3867c32df92ec7862db105851c14e02fddf8fa0004397b400097543f0014fb9dc00307908400730c07001038eb000232db2e004c4355800a549fb80167e273003156666006dd9ae800fdca31b00369db1ed736aaf4db9edcb6e4b71df8b5c40e14305380bf7855130010f54160025f6de0005439dc000c29964001ce06a800412c48c008d611000132692400297f3c2005a6857c00c6810d801bb04a7004022c48c00da66c735c9aa9d35e7af2d792bc76e2d310184fc14602bde4f74c0044523c80098ee0400153491c0030f85ac0074476180106a23400239b80e004d2ddac00a73f738016c12ff0031f3d30006f941300102c3ed3003691b18d706a974cf9e8cb464a31d78b2c3fe13f05180af7a801600113e6b400269473400559294000c57971001d48ece0042272a0008f7fb100136d436002a1989a005bbac4c00c95bf6801c1a2a60041405b2c00da1ec4f5b7aa0d3167932cb925c74e2c70fd84ec14602bdedf3b400457fb68009b741f00158c9000031bcd90007601920010a6be100241e8e8004e4b19c00a9d1eb8017217db0032cc48c00717242001073a63b00367fb0fd6bea734bd9e0cb1648f1cf8afc3e613704f80af7d316400119d7ae00275f860005739c1800c9363c001dd7a04004367c28009241a38013cf409002af5472005db14fc00cdf377801cba05e0042a3f5ec00d9cec235a1a95d2c676b2bb91ec71e2b30f584bc13602bdf914a8004706260009eb2cc0015f87500032a65a4007830938010f7ba50024d0aa2004fd6d8400ad23a38017945270033d13d00073bbe98010cc8f9b00366bb04d666a474a99d7cad64731c38aac3ce12f04d80af80cebf00121615a00286100800596984000ce2cb6001e92dc60045095500095cd4b80144f2ef002c0edc000600c31400d32c6a801d8f9c3004500b7ec00d966bef587a88d25e73b2a7916c6e629b0ed849c12e027e07ec480048f521000a2d3950016882260033ece80007b3556001166e830025c9b6c0051fa7ec00b1e28d0018453ac003565f060077772780116a4c43003651af7d5fea1348f9cbca8644f1b38a4c3a611f049809f8c429400149070a002d85c5000642037000db0a52001f2009e00465089000989b310014b27fa002cebd520061fd58000d79475001e2daab004680a8ec00d91eaeb4ffa42d02671b299910c6be28b0e7847c126027e1305b8004a63b5000aee9cc001a61a08003bfe340008260228011b082500266a10c005359b1000b4e4b98018af49c003661ecc0079cd864011c3efeb00363faeed5b68ff389986ca5643b1ab8a1c39611b047809f⟩
def rowsBase_0Bpick : ℕ → ℕ := entry 6 0x2caeaa689e69648e17dd6d95933cc247143081
theorem rowsBase_0Bvalid : rowsBase_0B.check 1024 100000000 12238600 250000 5310000 5698460
    rates880G fourthR fourthP XBase_0 cumU cumV = true := by decide +kernel
theorem rowsBase_0Bcap : rowsBase_0B.toRows.guardCheck 100000000 tableBase_0.size tableBase_0.right tableBase_0.B rowsBase_0Bpick
    5332300 5356757 (tableBase_0.moments 4) (tableBase_0.moments 5) = true := by decide +kernel
theorem rowsBase_0Bbound {ι : Type*} {I : Finset ι} {w t : ι → ℚ} {L : Layers (rat 100000000 12238600)}
    (HX : PayTable L 1024 100000000 XBase_0)
    (H : CoarseSource L (rat 100000000 250000) (rat 100000000 5698460) (cfg880G.E*cfg880G.V) I w t)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 tableBase_0.size tableBase_0.right tableBase_0.B 5332300 5356757 (tableBase_0.moments 4) (tableBase_0.moments 5) :=
  (CoarseRows.ready H HX commonQuad valid880G rowsBase_0Bvalid).guard (by decide) HM rowsBase_0Bcap
end Iris71.Certificate.Data
end AgMerge_SkyBin0

section AgMerge_JointMotion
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
end AgMerge_JointMotion

section AgMerge_JointBounds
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
end AgMerge_JointBounds

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisCoarse1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def rows1080_0B : CoarseRows :=
  ⟨⟨79,
    entry 35 0xd4fb286d9994744933100634da5f4b57af7bbf924ee568f242082b5d4f271d36f70f55a0b244a5b35c742d8a55ad1ba7c8224808b8b64201bb0d8e865ca09a22797bf22fc7c07a566b15eed3150249ccaa4234b99546f1c730ba20b6df4ed8669b1b7a40bb4abe6dd16667612b6c72fe127d83961fee2f294787a5bdb0fc86b2fadc25d5cd940bf2ab8ead8f55084bec6a5e0139a143b1ecf0a77e3aa304d1ee2d4a96a5dd9f9265e60e4a3f6143a647623553a8c9f63d7d130d52cea1a1706fb41cf618b080d0a5918fc342df39edf574b63c7981d0e767d2cd6ce83c73159c73bd0f737c8eae866d68f84e8d69b5b241a918c16c34a29e0a06749285f4cabcebcb98dfc85ef31bd96e98637b2c458c37f7bda986fef1d930d8019fc5feb20bd4bc6af5b797224abed2d7583bb85957fec20b081ca8e96103900b2be69482a564f2a3a8a9b64be914db93717290690f4a50b4db5209eca7fb71386eb6aa,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0x40294ba0ba5d90b872087a6d6444bcba2d9b211c628c90f8cd49dd87259e5fd3268909bea574f4f472853e5547fb96a6a7a354a83d2afdb615d0338ae819e574c882c4eb4167b10eb6761c5c87d92ee9ddd7c7ed4c0d38361b2f9b17db4d9110beca989f658b193368aa5a05b5ad2b7626a9ff5b5f1cadb49aaedcd24e6ed3a337d5955c3acdce4584a736ca3ba5651dd7b0faee53ba786892bcd3799eb8d20f841cc7d5e21bf4caadff57b100e807811069c1262c20e18f109832484c43542621b217c0210be01285fad0439ad5221b93f1351478ae0c7c60c53e33d60119eb028d5248c744d723f033721f39492307f49b381e52751b2bab0e,
    entry 26 0x7b622f9f190507d83055f905177ea0515fef6f880dafce07eadb83184ae10d7ed8553aae19bcb9878d37a22ac8389c94e62b93978c0353e3487918e33f2238cfca8e3db0a3d722490787ae465ea992b3bd64f405294efa9e583038972893261152099657a26928239a825726e7d989cbc70677666a9ef700e8051a7a1320ee893ec9a2ac52a8db698a48782e969618a6c3c929f8858a900a62a86b95ab3991eb16245ad72feeba48ffafb18bec3311ab1ebf0ec9eed6b306ce6d09abcb541e2ad98815b66460ad99186b773abeddceb3b77d4f6e27798b9b9516eb689ebbf5da2f44683bddbc8af76f26be32e7afd3b9cc06ae7b063254c2a8db70f1529c4e1b43181002,
    entry 534 0xa18ee3001a86224003f9cd1000920f49001473333002d13a1a0062468e800d4b6cc801ca9c9e003e0a9e0008faf73d801b7bd58e81b2f3907c56e1ab07581bc04e00728827ac006a56de800ff116100249fe9600520a34c00b4cead0018a56af00355d5a40073187e800f939f980241b1316006de355fa05cbc641b15b86ac1d606f013801ca2f23b001ab73f4004009b5c00930c99001496a51002d6752e00630247000d695da001cf3a9e003e9a18000913eb35801b74d55e80b2ed905c5661a707581ac04e00728cdf90006b090c00100b0380024dabce00528b11000b5fba48018d52900035d863e0074225ec00fb303f8024727b36006dcb555a01cbae413159869c1ce06b013801ca36e55001acc27400403ce340093855e0014aaa61002d923c8006371bd000d7a7dd001d13099003ee501a00920f74d801b71d54e8032eb904c55e1a707381ac04e00728fb81c006b7338801019e590024ffaa80052ed95400b6f90d0018f784900361eb9e0074c997800fcbfaa8024b815d6006dbb54f9ffcba640f157868c1ce06b013801ca497b5001af67a20040a51e400948c740014cf813002de945a00643550c00d94d6a801d51b18003f7ab4a0093b10b9801b6bd5267f72e5902c5561a307381ac04e007295ab1c006c42e900103681a0025421280053821c000b834758019236bd003688a340075c57c000ff19960025210ed6006d9f5439fbcb8e407155868c1ce06b013801ca5f570001b26c8c004118920009597a78014f4c7b002e4128a0064fa60000daf4d5801d90a7700401136200955544d801b64d4fe7e72df900c54e19f07381ac04e00729a0e04006cf47b8010536d8002584cc600542477c00b9b1c100195ac460037026a00076bfb0c010170140025899ac6006d8753b9f7cb763ff151867c1c606b013801ca73c38001b5811e00418333400968f2b80151a08c002e8fc580065c245800dcdc03801dcf2830040a6c6e0096f7901801b5ed4d67d72db8fec54619f07181ac04e00729e0d78006d969480106bcd80025bcc620054ac7a800bb0f2100198b9d600376ae080077b7fb40103c29c8025f1a246006d735339f4cb663fb14f866c1c606b013801ca81b37001b780800041dc1ec0097700100153c19c002ee72b8006685b4400de7db0001e0d39500413b72e009898081801b59d4be7cf2d78fdc53e19b07181ac04e0072a37858006e4f37801087328002600a2a005542a4000bc4aa68019b72ec0037d3db40078b19900106189900265a59b6006d5b5299f1cb4e3f314d866c1c606b013801ca97c7e001bab76e004253bd000988093801561b5f002f3f6c000676580800e0bdc9801e5b6290041d0e7e009a3b0a1801b53d4967bf2d18fbc53619706f819c04e0072a7dbfc006ef91e8010a036400263965a0055cba0800bdaa140019eed9e0038636000079e8fd401086a808026c285c6006d475219eecb3e3ef14b865c1be067013801caa9b82001bd67180042b87bc0099647d001584034002f8de2e006812a0c00e26049001eaf5870042ba15a009bdbfad801b4ed4767b32cd8fac52e19706f819c0460072ad0c64006fbb7b0010bc1f8002678faa0056635e800bf0d97001a2055d0038ccbca007b3b5c4010c169500272b8036006d2f5199eacb2e3e7149864c1be067011801cabc717001c022b600431d938009a5f510015a94ba002fe4fbe0068d42f000e3fb0e001eecc9c00434d90c009d76329801b49d4567a72c98f8c52619306f819c0460072af1c5c007008ad8010c764e002697d440056a52e800bf93ef801a350bc0038fec38007bb3274010d364380275d8cb6006d275159e9cb263e3149864c1be067011801cabc618001c0258400431e6dc009a61fd0015a9c09002fe62800068d715800e40213001eedd7300435018e009d7d42d801b49d4567a72c98f8c52619306f819c0460072b1ce4c00706d0f8010d5c7e0026b89f20056faea800c048ae801a4b904003935212007c354b4010e6eb9002793e436006d1b5119e7cb1e3df147864c1be067011801cacfc00001c2f290004385960009b48df0015cc53b00303ed480069b876400e5edfc001f2c4a60043e61ac009f1ef81801b44d43679b2c58f7c51e18f06d819c0460072b6bd0400710e500010ed4810026f292c005785b7800c1ac3d001a83fa20039b037a007d2f1740110c6f18027fc6756006d075099e5cb0e3db145863c1b6067011801cae3cf7001c5ce120043edf4c009c4a230015f275a00308dc9a006a659c000e78fd3801f6ab4800447c20c00a0c125d801b3fd41678f2c18f5c51618f06d819c0460072ba8ea40071b2f40011074e100272c5a000580fca400c2e5c4001aaed3e003a17b5c007e269e801131a550028643cb6006cf75039e2cafe3d7143863c1b6067011801caf5f02001c86d32004457948009d343b80161559b0030e72b0006b2ba1c00e93167001fa91e80045123ea00a263fd9801b3ad3fe7832bd8f4c50e18b06d819c0460072bfd0e400726ed9001121d5400276d5c20058a99c000c44beb801ae050b003a7ffdc007f201700115728f8028ccf5e6006ce34fb9dfcaee3cf141862c1b6067011801cb08be4001cb0ca60044b7534009e1d7300163808b003135b98006bd6d2000eace6c801fe6eb90045a70bc00a403d21801b36d3de77b2b98f3c50618b06d819c0460072c3eef800730543001139e4d0027a7e46005924dc800c561c9801b12a6d003afb18a0080174ac0117c5f1802934ff36006cd34f59ddcade3cb141862c1ae067011801cb1c174001cdc482004523368009f246480165ec6500318fce6006cbbff400ed2288002037c0000463d3a600a5a7a45801b31d3c676f2b58f1c4fe18706b818c0460072c8372800739993001150fa80027df1b00059a67b000c6ade8001b40154003b720260081421000119e2b78029938d46006cc34ef9dbcace3c713f861c1ae063011801cb26044001cf1ec8004553f88009f8d4180166c6b20031b28f6006d11ba400edf1fd802056c59004687a7200a677f71801b2fd3b676b2b38f1c4fe18706b818c0460072cb5ae000740bc38011613f000280430a005a071a800c77af4001b59db6003bb05c00081d733c011b48760029d21ee6006cb74eb9d9cac63c313d861c1ae063011801cb379f9001d18ebc0045b631c00a094b500169317800320c5de006dd7a6800ef90a0002094cd000471c88c00a818fb5801b2bd39e7632af8efc4f618306b818c0460072d07e000074bc54801179e9000283f996005a9392c00c8e2eb001b8b54f003c17ee40082cf308011d9bdc802a3a66d6006ca74e39d7cab63bf13b860c1ae063011801cb49c29001d45dbc00461856800a16af48016b648800325b894006e82ff800f12edc8020d2ced0047b173600a9ba771801b27d3867572ad8eec4ee18306b818c0460072d51804007571860011928f300287541a005b0fcc400c9f922001bbe2ee003c94b4a0083c72f4011fef9f002aa2d576006c974dd9d4caae3bb13b860c1a6063011801cb5c6a3001d6e2ac00467c66000a25aa28016d99ce0032aad44006f4e7fc00f32263002110cc90048466a200ab5c705801b23d36e74f2a98edc4e6183069818c0460072d9d2b4007614130011abb060028b82cc005bac59000cb6394801beffa7003cfc6de0084bf1bc0122438d002b0b6266006c874d79d2ca9e3b313985fc1a6063011801cb67595001d874e60046b767400a2fa5d0016ef6680032e3e84006fdb2ac00f433bf002139aa90048a8b6a00ac70a65801b21d35e74b2a78ecc4e617f069818c0460072dbe4dc00765c630011b85930028d2f04005be327000cbeed4801c05716003d304c000853b22401236dc9802b3fbcb6006c7f4d59d1ca963b313985fc1a6063011801cb7547f001da8dec00470745800a39b3900170a65800332794e0070696a800f58ba700216d15c00492467e00adcc455801b1ed34e7432a58ecc4de17f069818c0460072e021dc007700c90011ce900002908968005c6fc4400cd2964001c2fc44003d96b020086303840125bbb0002ba76f86006c734cf9cfca8e3af13785fc1a6063011801cb89269001dd2ad800476d7d400a4aa1980172d885003378c9c0071315dc00f729ec8021ab0b20049b980000af6f769801b1ad33673b2a18eac4de17b069818c0460072e529680077a94e0011e83bb0029457f0005cfe8e800ce974b801c61c6e003dfe3b40087281040128103e802c104e56006c634c99cdca7e3ab13585ec1a6063011801cb9d7f6001dfd1600047d4a3800a59ea78017514d50033c8a9e0071ff42000f922cf8021e9025004a4eb0800b1133ed801b16d31e73329d8e9c4d617b067818c0460072e8ee0c00783e0e0011feccf00297b9fc005d7a68c00cfa9f6801c94bac003e7b50a00881d0c8012a5e8b002c783cf6006c574c59cbca763a713585ec19e063011801cbaf904001e279e400482f41400a677ce001774cc4003417b3e0072a8ba000fabcab8022263ad004ae23e800b2b315d801b13d30672b29b8e8c4ce17b067818c0460072ee2f100078eb1b801218e560029b92fc005e0a2b400d11a96801cc718b003ee3102008914eac012cb3c9002ce162c6006c474bf9c9ca663a313385dc19e063011801cbbf3ee001e4d93000488a83c00a751ce001793e0200346879400736ffb800fcca8e002279156004b75dea00b4536e1801b10d2f67232998e7c4ce177067817c0460072f2277c007983e880122fce60029efc90005e98d4000d25803001cf17bb003f66b4c008a60f18012f026f002d498936006c3b4bb9c7ca5e39f13185dc19e05f011801cbd4e88001e79adc0048f422800a84a280017b80c60034b8daa00741bcac00fe6af00022b75fb004c0b55200b5f8e65801b0cd2de71b2958e6c4c6177067817c0460072f6ecd8007a3365001246dd7002a26926005f1568800d36a91001d1bcdd003fcd614008b56ec001315122002db1c5b6006c2f4b59c5ca5639b13185dc19e05f011801cbe55f7001ea0a1a004950c6800a9261d8017dbef4003514efe0074e3ed0010005aa0022f4e37004c9f16e00b79a369801b09d2ce7132938e5c4be173067817c0460072faea74007ac02800125de5b002a5aaa0005f8b44400d49989801d43b7c00401b672008c11cf0013311db002e00ee76006c234b19c3ca4639712f85cc19e05f011801cbec567001eb406800498506800a991468017e93ef003536c6a0075376300100d0038023133a2004ce808a00b868899801b08d2c670f2918e5c4be173067817c0460072fe4308007b353580126b804002a80b54005fecd7000d566ac001d6c9b8004080a92008cc98500134cb75002e4ef806006c1b4ad9c2ca4639312f85cc19605f011801cbfd560001ed5e520049d704000aa6e7280180d4d40035869c80076061380102cd9f802350bc1004d7be1600ba0a891801b05d2b670b28f8e4c4b6173065817c0460073028f7c007bd4de801286314002ab754a00606c54800d6a60c801d970870040e78b0008dbf8fc01371b03002eb78866006c0f4a99c0ca3639312d85cc19605f011801cc0a416001ef5496004a18ffc00aaddfa00181b30f0035a9ca200765cd1801039fd780237023f004dc75ae00badfd71801b03d2a670328d8e4c4b6173065817c046007302905c007bd525801286400002ab77ea00606cc4000d6a729001d973470040e7f60008dc090401371d6d002eb7f5f6006c0f4a99c0ca3639312d85cc19605f011801cc117ee001f02f92004a342d000ab49b500182c36d0035ca2960076acd0c0104621080238d331004e0d49400bba5e45801b02d29e70328d8e3c4b6173065817c0460073045fb8007c0be500128d0b5002ad26d40060b0db800d728a6001dab344004118844008e34ccc01383526002ee97946006c0b4a79c0ca3638f12d85cc19605f011801cc118d7001f03422004a351c800ab4c6180182ca8a0035cb4ae0076af9e0010468e100238e389004e0fbf600bbace11801b02d29e70328d8e3c4b6173065817c046007306f228007c5ef900129ae63002aeef220060fd49c00d81a91801dc97dc00414e652008eb5a6801396af3802f203b66006c034a59bfca2e38f12b85bc19605f011801cc23411001f2bcc4004a93d8800ac2b3b801850f620036287a60077797f0010604120023cbba0004ea3ba600bd4fce5801affd28e6fb28b8e2c4ae16f065817c04600730c2350007d17868012b2ac8002b26c2000617b1b400d92dd2801df3eba0041b52c0008fabaf0013bbb08802f890696006bf749f9bdca2638b12b85bc19605f011801cc354a2001f54c8a004b0065400ad272080187077400366d40200782327801079f238024093e6004f37cd600bef3425801afcd27e6f32878e1c4ae16f065817c04600730f3fb8007d8cf00012c7420002b5df3a0061f71c400da3c0d001e1da4600421a60600909e3e8013e0366802ff09fa6006bef49d9bcca1e38712b85bc19605f011801cc442e5001f752de004b3db2000adb1bf00188c53d0036b2e380078b24500108fa4600243d3da004fb511800c0568d1801afad26e6ef2878e1c4a616f065817c0460073110b94007dd4b78012cf6c8002b6c6fe0062314f400dacb8e801e2c91600423e91a0090f4f70013ed447003015a376006beb49b9bbca1e38712985bc19605f011801cc4a905001f7daea004b546c000ade84080189098b0036bda560078ccacc01093a17002446c5a004fcbf8000c0973b1801af9d2666ef2858e1c4a616f065817c046007313e0a0007e334e8012df4f9002b9634200628974c00dbb426801e506590042811720091945bc01405433803059ac06006be34999baca1638312985ac19605f011801cc57703001f9b800004ba769c00aec62d8018afac300370ed520079bd3ac010b392d80248363f00505e1bc00c236265801af7d25e6eb2838e0c4a616b063817c04600731950f8007ef1468012fae29002bd5e1e00631c70000dcf71e801e84eae00430295e00928a73c0142a5360030c2d256006bd74939b8ca0637f12785ac18e05f011801cc6d597001fcb2dc004c0876000afa86d0018d471400375f988007a67458010cd50d8024c0ec60050f26a600c3db055801af4d2466e32818dfc49e16b063817c04600731ca3e0007f6a9680130c6c8002bfe51e00638712400de0598001eaeb70004367f1e00937cf840144ee4100312aba76006bcf4919b7ca0637f12785ac18e05f011801cc7ac67001fe99fe004c5c4e000b067420018ef11b0037a3262007b0e584010e6a508024fd8a9005184ae200c57ac95801af2d23e6df27f8dfc49e16b063817c0460073223bc400802c0200132854f002c3e7fa00641aee000df8238001ee1eff0043cee100094732f00147400d00319422d6006bc348b9b5c9f637b125859c18e05f011801c⟩
def rows1080_0Bpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_0Bvalid : rows1080_0B.check 1024 100000000 14194000 250000 5310000 7508600
    rates1080G fourthR fourthP X1080_0 cumU cumV = true := by decide +kernel
theorem rows1080_0Bcap : rows1080_0B.toRows.guardCheck 100000000 table1080_0.size table1080_0.right table1080_0.B rows1080_0Bpick
    5931000 7831000 (table1080_0.moments 4) (table1080_0.moments 5) = true := by decide +kernel
theorem rows1080_0Bbound {ι : Type*} {I : Finset ι} {w t : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_0)
    (H : CoarseSource L (rat 100000000 250000) (rat 100000000 7508600) (cfg1080G.E*cfg1080G.V) I w t)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_0.size table1080_0.right table1080_0.B 5931000 7831000 (table1080_0.moments 4) (table1080_0.moments 5) :=
  (CoarseRows.ready H HX commonQuad valid1080G rows1080_0Bvalid).guard (by decide) HM rows1080_0Bcap
def rows1080_1B : CoarseRows :=
  ⟨⟨79,
    entry 35 0xd4fb286d9994744933100634da5f4b57af7bbf924ee568f242082b5d4f271d36f70f55a0b244a5b35c742d8a55ad1ba7c8224808b8b64201bb0d8e865ca09a22797bf22fc7c07a566b15eed3150249ccaa4234b99546f1c730ba20b6df4ed8669b1b7a40bb4abe6dd16667612b6c72fe127d83961fee2f294787a5bdb0fc86b2fadc25d5cd940bf2ab8ead8f55084bec6a5e0139a143b1ecf0a77e3aa304d1ee2d4a96a5dd9f9265e60e4a3f6143a647623553a8c9f63d7d130d52cea1a1706fb41cf618b080d0a5918fc342df39edf574b63c7981d0e767d2cd6ce83c73159c73bd0f737c8eae866d68f84e8d69b5b241a918c16c34a29e0a06749285f4cabcebcb98dfc85ef31bd96e98637b2c458c37f7bda986fef1d930d8019fc5feb20bd4bc6af5b797224abed2d7583bb85957fec20b081ca8e96103900b2be69482a564f2a3a8a9b64be914db93717290690f4a50b4db5209eca7fb71386eb6aa,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0x40294ba0ba5d90b872087a6d6444bcba2d9b211c628c90f8cd49dd87259e5fd3268909bea574f4f472853e5547fb96a6a7a354a83d2afdb615d0338ae819e574c882c4eb4167b10eb6761c5c87d92ee9ddd7c7ed4c0d38361b2f9b17db4d9110beca989f658b193368aa5a05b5ad2b7626a9ff5b5f1cadb49aaedcd24e6ed3a337d5955c3acdce4584a736ca3ba5651dd7b0faee53ba786892bcd3799eb8d20f841cc7d5e21bf4caadff57b100e807811069c1262c20e18f109832484c43542621b217c0210be01285fad0439ad5221b93f1351478ae0c7c60c53e33d60119eb028d5248c744d723f033721f39492307f49b381e52751b2bab0e,
    entry 26 0x7b622f9f190507d83055f905177ea0515fef6f880dafce07eadb83184ae10d7ed8553aae19bcb9878d37a22ac8389c94e62b93978c0353e3487918e33f2238cfca8e3db0a3d722490787ae465ea992b3bd64f405294efa9e583038972893261152099657a26928239a825726e7d989cbc70677666a9ef700e8051a7a1320ee893ec9a2ac52a8db698a48782e969618a6c3c929f8858a900a62a86b95ab3991eb16245ad72feeba48ffafb18bec3311ab1ebf0ec9eed6b306ce6d09abcb541e2ad98815b66460ad99186b773abeddceb3b77d4f6e27798b9b9516eb689ebbf5da2f44683bddbc8af76f26be32e7afd3b9cc06ae7b063254c2a8db70f1529c4e1b43181002,
    entry 534 0xa18ee3001a86224003f9cd1000920f49001473333002d13a1a0062468e800d4b6cc801ca9c9e003e0a9e0008faf73d801b7bd58e81b2f3907c56e1ab07581bc04e00728827ac006a56de800ff116100249fe9600520a34c00b4cead0018a56af00355d5a40073187e800f939f980241b1316006de355fa05cbc641b15b86ac1d606f013801ca2f23b001ab73f4004009b5c00930c99001496a51002d6752e00630247000d695da001cf3a9e003e9a18000913eb35801b74d55e80b2ed905c5661a707581ac04e00728cdf90006b090c00100b0380024dabce00528b11000b5fba48018d52900035d863e0074225ec00fb303f8024727b36006dcb555a01cbae413159869c1ce06b013801ca36e55001acc27400403ce340093855e0014aaa61002d923c8006371bd000d7a7dd001d13099003ee501a00920f74d801b71d54e8032eb904c55e1a707381ac04e00728fb81c006b7338801019e590024ffaa80052ed95400b6f90d0018f784900361eb9e0074c997800fcbfaa8024b815d6006dbb54f9ffcba640f157868c1ce06b013801ca497b5001af67a20040a51e400948c740014cf813002de945a00643550c00d94d6a801d51b18003f7ab4a0093b10b9801b6bd5267f72e5902c5561a307381ac04e007295ab1c006c42e900103681a0025421280053821c000b834758019236bd003688a340075c57c000ff19960025210ed6006d9f5439fbcb8e407155868c1ce06b013801ca5f570001b26c8c004118920009597a78014f4c7b002e4128a0064fa60000daf4d5801d90a7700401136200955544d801b64d4fe7e72df900c54e19f07381ac04e00729a0e04006cf47b8010536d8002584cc600542477c00b9b1c100195ac460037026a00076bfb0c010170140025899ac6006d8753b9f7cb763ff151867c1c606b013801ca73c38001b5811e00418333400968f2b80151a08c002e8fc580065c245800dcdc03801dcf2830040a6c6e0096f7901801b5ed4d67d72db8fec54619f07181ac04e00729e0d78006d969480106bcd80025bcc620054ac7a800bb0f2100198b9d600376ae080077b7fb40103c29c8025f1a246006d735339f4cb663fb14f866c1c606b013801ca81b37001b780800041dc1ec0097700100153c19c002ee72b8006685b4400de7db0001e0d39500413b72e009898081801b59d4be7cf2d78fdc53e19b07181ac04e0072a37858006e4f37801087328002600a2a005542a4000bc4aa68019b72ec0037d3db40078b19900106189900265a59b6006d5b5299f1cb4e3f314d866c1c606b013801ca97c7e001bab76e004253bd000988093801561b5f002f3f6c000676580800e0bdc9801e5b6290041d0e7e009a3b0a1801b53d4967bf2d18fbc53619706f819c04e0072a7dbfc006ef91e8010a036400263965a0055cba0800bdaa140019eed9e0038636000079e8fd401086a808026c285c6006d475219eecb3e3ef14b865c1be067013801caa9b82001bd67180042b87bc0099647d001584034002f8de2e006812a0c00e26049001eaf5870042ba15a009bdbfad801b4ed4767b32cd8fac52e19706f819c0460072ad0c64006fbb7b0010bc1f8002678faa0056635e800bf0d97001a2055d0038ccbca007b3b5c4010c169500272b8036006d2f5199eacb2e3e7149864c1be067011801cabc717001c022b600431d938009a5f510015a94ba002fe4fbe0068d42f000e3fb0e001eecc9c00434d90c009d76329801b49d4567a72c98f8c52619306f819c0460072af1c5c007008ad8010c764e002697d440056a52e800bf93ef801a350bc0038fec38007bb3274010d364380275d8cb6006d275159e9cb263e3149864c1be067011801cabc618001c0258400431e6dc009a61fd0015a9c09002fe62800068d715800e40213001eedd7300435018e009d7d42d801b49d4567a72c98f8c52619306f819c0460072b1ce4c00706d0f8010d5c7e0026b89f20056faea800c048ae801a4b904003935212007c354b4010e6eb9002793e436006d1b5119e7cb1e3df147864c1be067011801cacfc00001c2f290004385960009b48df0015cc53b00303ed480069b876400e5edfc001f2c4a60043e61ac009f1ef81801b44d43679b2c58f7c51e18f06d819c0460072b6bd0400710e500010ed4810026f292c005785b7800c1ac3d001a83fa20039b037a007d2f1740110c6f18027fc6756006d075099e5cb0e3db145863c1b6067011801cae3cf7001c5ce120043edf4c009c4a230015f275a00308dc9a006a659c000e78fd3801f6ab4800447c20c00a0c125d801b3fd41678f2c18f5c51618f06d819c0460072ba8ea40071b2f40011074e100272c5a000580fca400c2e5c4001aaed3e003a17b5c007e269e801131a550028643cb6006cf75039e2cafe3d7143863c1b6067011801caf5f02001c86d32004457948009d343b80161559b0030e72b0006b2ba1c00e93167001fa91e80045123ea00a263fd9801b3ad3fe7832bd8f4c50e18b06d819c0460072bfd0e400726ed9001121d5400276d5c20058a99c000c44beb801ae050b003a7ffdc007f201700115728f8028ccf5e6006ce34fb9dfcaee3cf141862c1b6067011801cb08be4001cb0ca60044b7534009e1d7300163808b003135b98006bd6d2000eace6c801fe6eb90045a70bc00a403d21801b36d3de77b2b98f3c50618b06d819c0460072c3eef800730543001139e4d0027a7e46005924dc800c561c9801b12a6d003afb18a0080174ac0117c5f1802934ff36006cd34f59ddcade3cb141862c1ae067011801cb1c174001cdc482004523368009f246480165ec6500318fce6006cbbff400ed2288002037c0000463d3a600a5a7a45801b31d3c676f2b58f1c4fe18706b818c0460072c8372800739993001150fa80027df1b00059a67b000c6ade8001b40154003b720260081421000119e2b78029938d46006cc34ef9dbcace3c713f861c1ae063011801cb26044001cf1ec8004553f88009f8d4180166c6b20031b28f6006d11ba400edf1fd802056c59004687a7200a677f71801b2fd3b676b2b38f1c4fe18706b818c0460072cb5ae000740bc38011613f000280430a005a071a800c77af4001b59db6003bb05c00081d733c011b48760029d21ee6006cb74eb9d9cac63c313d861c1ae063011801cb379f9001d18ebc0045b631c00a094b500169317800320c5de006dd7a6800ef90a0002094cd000471c88c00a818fb5801b2bd39e7632af8efc4f618306b818c0460072d07e000074bc54801179e9000283f996005a9392c00c8e2eb001b8b54f003c17ee40082cf308011d9bdc802a3a66d6006ca74e39d7cab63bf13b860c1ae063011801cb49c29001d45dbc00461856800a16af48016b648800325b894006e82ff800f12edc8020d2ced0047b173600a9ba771801b27d3867572ad8eec4ee18306b818c0460072d51804007571860011928f300287541a005b0fcc400c9f922001bbe2ee003c94b4a0083c72f4011fef9f002aa2d576006c974dd9d4caae3bb13b860c1a6063011801cb5c6a3001d6e2ac00467c66000a25aa28016d99ce0032aad44006f4e7fc00f32263002110cc90048466a200ab5c705801b23d36e74f2a98edc4e6183069818c0460072d9d2b4007614130011abb060028b82cc005bac59000cb6394801beffa7003cfc6de0084bf1bc0122438d002b0b6266006c874d79d2ca9e3b313985fc1a6063011801cb67595001d874e60046b767400a2fa5d0016ef6680032e3e84006fdb2ac00f433bf002139aa90048a8b6a00ac70a65801b21d35e74b2a78ecc4e617f069818c0460072dbe4dc00765c630011b85930028d2f04005be327000cbeed4801c05716003d304c000853b22401236dc9802b3fbcb6006c7f4d59d1ca963b313985fc1a6063011801cb7547f001da8dec00470745800a39b3900170a65800332794e0070696a800f58ba700216d15c00492467e00adcc455801b1ed34e7432a58ecc4de17f069818c0460072e021dc007700c90011ce900002908968005c6fc4400cd2964001c2fc44003d96b020086303840125bbb0002ba76f86006c734cf9cfca8e3af13785fc1a6063011801cb89269001dd2ad800476d7d400a4aa1980172d885003378c9c0071315dc00f729ec8021ab0b20049b980000af6f769801b1ad33673b2a18eac4de17b069818c0460072e529680077a94e0011e83bb0029457f0005cfe8e800ce974b801c61c6e003dfe3b40087281040128103e802c104e56006c634c99cdca7e3ab13585ec1a6063011801cb9d7f6001dfd1600047d4a3800a59ea78017514d50033c8a9e0071ff42000f922cf8021e9025004a4eb0800b1133ed801b16d31e73329d8e9c4d617b067818c0460072e8ee0c00783e0e0011feccf00297b9fc005d7a68c00cfa9f6801c94bac003e7b50a00881d0c8012a5e8b002c783cf6006c574c59cbca763a713585ec19e063011801cbaf904001e279e400482f41400a677ce001774cc4003417b3e0072a8ba000fabcab8022263ad004ae23e800b2b315d801b13d30672b29b8e8c4ce17b067818c0460072ee2f100078eb1b801218e560029b92fc005e0a2b400d11a96801cc718b003ee3102008914eac012cb3c9002ce162c6006c474bf9c9ca663a313385dc19e063011801cbbf3ee001e4d93000488a83c00a751ce001793e0200346879400736ffb800fcca8e002279156004b75dea00b4536e1801b10d2f67232998e7c4ce177067817c0460072f2277c007983e880122fce60029efc90005e98d4000d25803001cf17bb003f66b4c008a60f18012f026f002d498936006c3b4bb9c7ca5e39f13185dc19e05f011801cbd4e88001e79adc0048f422800a84a280017b80c60034b8daa00741bcac00fe6af00022b75fb004c0b55200b5f8e65801b0cd2de71b2958e6c4c6177067817c0460072f6ecd8007a3365001246dd7002a26926005f1568800d36a91001d1bcdd003fcd614008b56ec001315122002db1c5b6006c2f4b59c5ca5639b13185dc19e05f011801cbe55f7001ea0a1a004950c6800a9261d8017dbef4003514efe0074e3ed0010005aa0022f4e37004c9f16e00b79a369801b09d2ce7132938e5c4be173067817c0460072faea74007ac02800125de5b002a5aaa0005f8b44400d49989801d43b7c00401b672008c11cf0013311db002e00ee76006c234b19c3ca4639712f85cc19e05f011801cbec567001eb406800498506800a991468017e93ef003536c6a0075376300100d0038023133a2004ce808a00b868899801b08d2c670f2918e5c4be173067817c0460072fe4308007b353580126b804002a80b54005fecd7000d566ac001d6c9b8004080a92008cc98500134cb75002e4ef806006c1b4ad9c2ca4639312f85cc19605f011801cbfd560001ed5e520049d704000aa6e7280180d4d40035869c80076061380102cd9f802350bc1004d7be1600ba0a891801b05d2b670b28f8e4c4b6173065817c0460073028f7c007bd4de801286314002ab754a00606c54800d6a60c801d970870040e78b0008dbf8fc01371b03002eb78866006c0f4a99c0ca3639312d85cc19605f011801cc0a416001ef5496004a18ffc00aaddfa00181b30f0035a9ca200765cd1801039fd780237023f004dc75ae00badfd71801b03d2a670328d8e4c4b6173065817c046007302905c007bd525801286400002ab77ea00606cc4000d6a729001d973470040e7f60008dc090401371d6d002eb7f5f6006c0f4a99c0ca3639312d85cc19605f011801cc117ee001f02f92004a342d000ab49b500182c36d0035ca2960076acd0c0104621080238d331004e0d49400bba5e45801b02d29e70328d8e3c4b6173065817c0460073045fb8007c0be500128d0b5002ad26d40060b0db800d728a6001dab344004118844008e34ccc01383526002ee97946006c0b4a79c0ca3638f12d85cc19605f011801cc118d7001f03422004a351c800ab4c6180182ca8a0035cb4ae0076af9e0010468e100238e389004e0fbf600bbace11801b02d29e70328d8e3c4b6173065817c046007306f228007c5ef900129ae63002aeef220060fd49c00d81a91801dc97dc00414e652008eb5a6801396af3802f203b66006c034a59bfca2e38f12b85bc19605f011801cc23411001f2bcc4004a93d8800ac2b3b801850f620036287a60077797f0010604120023cbba0004ea3ba600bd4fce5801affd28e6fb28b8e2c4ae16f065817c04600730c2350007d17868012b2ac8002b26c2000617b1b400d92dd2801df3eba0041b52c0008fabaf0013bbb08802f890696006bf749f9bdca2638b12b85bc19605f011801cc354a2001f54c8a004b0065400ad272080187077400366d40200782327801079f238024093e6004f37cd600bef3425801afcd27e6f32878e1c4ae16f065817c04600730f3fb8007d8cf00012c7420002b5df3a0061f71c400da3c0d001e1da4600421a60600909e3e8013e0366802ff09fa6006bef49d9bcca1e38712b85bc19605f011801cc442e5001f752de004b3db2000adb1bf00188c53d0036b2e380078b24500108fa4600243d3da004fb511800c0568d1801afad26e6ef2878e1c4a616f065817c0460073110b94007dd4b78012cf6c8002b6c6fe0062314f400dacb8e801e2c91600423e91a0090f4f70013ed447003015a376006beb49b9bbca1e38712985bc19605f011801cc4a905001f7daea004b546c000ade84080189098b0036bda560078ccacc01093a17002446c5a004fcbf8000c0973b1801af9d2666ef2858e1c4a616f065817c046007313e0a0007e334e8012df4f9002b9634200628974c00dbb426801e506590042811720091945bc01405433803059ac06006be34999baca1638312985ac19605f011801cc57703001f9b800004ba769c00aec62d8018afac300370ed520079bd3ac010b392d80248363f00505e1bc00c236265801af7d25e6eb2838e0c4a616b063817c04600731950f8007ef1468012fae29002bd5e1e00631c70000dcf71e801e84eae00430295e00928a73c0142a5360030c2d256006bd74939b8ca0637f12785ac18e05f011801cc6d597001fcb2dc004c0876000afa86d0018d471400375f988007a67458010cd50d8024c0ec60050f26a600c3db055801af4d2466e32818dfc49e16b063817c04600731ca3e0007f6a9680130c6c8002bfe51e00638712400de0598001eaeb70004367f1e00937cf840144ee4100312aba76006bcf4919b7ca0637f12785ac18e05f011801cc7ac67001fe99fe004c5c4e000b067420018ef11b0037a3262007b0e584010e6a508024fd8a9005184ae200c57ac95801af2d23e6df27f8dfc49e16b063817c0460073223bc400802c0200132854f002c3e7fa00641aee000df8238001ee1eff0043cee100094732f00147400d00319422d6006bc348b9b5c9f637b125859c18e05f011801c⟩
def rows1080_1Bpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_1Bvalid : rows1080_1B.check 1024 100000000 14194000 250000 5310000 7508600
    rates1080G fourthR fourthP X1080_1 cumU cumV = true := by decide +kernel
theorem rows1080_1Bcap : rows1080_1B.toRows.guardCheck 100000000 table1080_1.size table1080_1.right table1080_1.B rows1080_1Bpick
    5931000 7831000 (table1080_1.moments 4) (table1080_1.moments 5) = true := by decide +kernel
theorem rows1080_1Bbound {ι : Type*} {I : Finset ι} {w t : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_1)
    (H : CoarseSource L (rat 100000000 250000) (rat 100000000 7508600) (cfg1080G.E*cfg1080G.V) I w t)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_1.size table1080_1.right table1080_1.B 5931000 7831000 (table1080_1.moments 4) (table1080_1.moments 5) :=
  (CoarseRows.ready H HX commonQuad valid1080G rows1080_1Bvalid).guard (by decide) HM rows1080_1Bcap
def rows1080_2B : CoarseRows :=
  ⟨⟨79,
    entry 35 0xd4fb286d9994744933100634da5f4b57af7bbf924ee568f242082b5d4f271d36f70f55a0b244a5b35c742d8a55ad1ba7c8224808b8b64201bb0d8e865ca09a22797bf22fc7c07a566b15eed3150249ccaa4234b99546f1c730ba20b6df4ed8669b1b7a40bb4abe6dd16667612b6c72fe127d83961fee2f294787a5bdb0fc86b2fadc25d5cd940bf2ab8ead8f55084bec6a5e0139a143b1ecf0a77e3aa304d1ee2d4a96a5dd9f9265e60e4a3f6143a647623553a8c9f63d7d130d52cea1a1706fb41cf618b080d0a5918fc342df39edf574b63c7981d0e767d2cd6ce83c73159c73bd0f737c8eae866d68f84e8d69b5b241a918c16c34a29e0a06749285f4cabcebcb98dfc85ef31bd96e98637b2c458c37f7bda986fef1d930d8019fc5feb20bd4bc6af5b797224abed2d7583bb85957fec20b081ca8e96103900b2be69482a564f2a3a8a9b64be914db93717290690f4a50b4db5209eca7fb71386eb6aa,
    entry 23 0x5505a1a7e2e34afd228f996518d1ea0b5eb3ca32e6fb514cc47897249f298096496fdc7fbd28d9351165dfe232aac3332c84020503664a06cc8c0ced97f395ef9aa15e9c2e3c063275a812e6877dc37db373d8c6c16c6d364e59f0a0b3a71064e9ccc50af180849aede695b5880b1e8595a3f6aae1df542b86a38e693d8b8267f464a9a3a906bcd1746521b6a04108ee7d4934f10121cedfa3777a26a269ccf85099577d304aa85bcca8ae08095be6a2b7cd25265c8a4cb8948ed726b95c48aa1087c2d8fc6311d280e36ee886ddd08d61de185f682bf62c4e5b08899380ece1c18d3942815d83d090⟩,
    entry 25 0x40294ba0ba5d90b872087a6d6444bcba2d9b211c628c90f8cd49dd87259e5fd3268909bea574f4f472853e5547fb96a6a7a354a83d2afdb615d0338ae819e574c882c4eb4167b10eb6761c5c87d92ee9ddd7c7ed4c0d38361b2f9b17db4d9110beca989f658b193368aa5a05b5ad2b7626a9ff5b5f1cadb49aaedcd24e6ed3a337d5955c3acdce4584a736ca3ba5651dd7b0faee53ba786892bcd3799eb8d20f841cc7d5e21bf4caadff57b100e807811069c1262c20e18f109832484c43542621b217c0210be01285fad0439ad5221b93f1351478ae0c7c60c53e33d60119eb028d5248c744d723f033721f39492307f49b381e52751b2bab0e,
    entry 26 0x7b622f9f190507d83055f905177ea0515fef6f880dafce07eadb83184ae10d7ed8553aae19bcb9878d37a22ac8389c94e62b93978c0353e3487918e33f2238cfca8e3db0a3d722490787ae465ea992b3bd64f405294efa9e583038972893261152099657a26928239a825726e7d989cbc70677666a9ef700e8051a7a1320ee893ec9a2ac52a8db698a48782e969618a6c3c929f8858a900a62a86b95ab3991eb16245ad72feeba48ffafb18bec3311ab1ebf0ec9eed6b306ce6d09abcb541e2ad98815b66460ad99186b773abeddceb3b77d4f6e27798b9b9516eb689ebbf5da2f44683bddbc8af76f26be32e7afd3b9cc06ae7b063254c2a8db70f1529c4e1b43181002,
    entry 534 0xa18ee3001a86224003f9cd1000920f49001473333002d13a1a0062468e800d4b6cc801ca9c9e003e0a9e0008faf73d801b7bd58e81b2f3907c56e1ab07581bc04e00728827ac006a56de800ff116100249fe9600520a34c00b4cead0018a56af00355d5a40073187e800f939f980241b1316006de355fa05cbc641b15b86ac1d606f013801ca2f23b001ab73f4004009b5c00930c99001496a51002d6752e00630247000d695da001cf3a9e003e9a18000913eb35801b74d55e80b2ed905c5661a707581ac04e00728cdf90006b090c00100b0380024dabce00528b11000b5fba48018d52900035d863e0074225ec00fb303f8024727b36006dcb555a01cbae413159869c1ce06b013801ca36e55001acc27400403ce340093855e0014aaa61002d923c8006371bd000d7a7dd001d13099003ee501a00920f74d801b71d54e8032eb904c55e1a707381ac04e00728fb81c006b7338801019e590024ffaa80052ed95400b6f90d0018f784900361eb9e0074c997800fcbfaa8024b815d6006dbb54f9ffcba640f157868c1ce06b013801ca497b5001af67a20040a51e400948c740014cf813002de945a00643550c00d94d6a801d51b18003f7ab4a0093b10b9801b6bd5267f72e5902c5561a307381ac04e007295ab1c006c42e900103681a0025421280053821c000b834758019236bd003688a340075c57c000ff19960025210ed6006d9f5439fbcb8e407155868c1ce06b013801ca5f570001b26c8c004118920009597a78014f4c7b002e4128a0064fa60000daf4d5801d90a7700401136200955544d801b64d4fe7e72df900c54e19f07381ac04e00729a0e04006cf47b8010536d8002584cc600542477c00b9b1c100195ac460037026a00076bfb0c010170140025899ac6006d8753b9f7cb763ff151867c1c606b013801ca73c38001b5811e00418333400968f2b80151a08c002e8fc580065c245800dcdc03801dcf2830040a6c6e0096f7901801b5ed4d67d72db8fec54619f07181ac04e00729e0d78006d969480106bcd80025bcc620054ac7a800bb0f2100198b9d600376ae080077b7fb40103c29c8025f1a246006d735339f4cb663fb14f866c1c606b013801ca81b37001b780800041dc1ec0097700100153c19c002ee72b8006685b4400de7db0001e0d39500413b72e009898081801b59d4be7cf2d78fdc53e19b07181ac04e0072a37858006e4f37801087328002600a2a005542a4000bc4aa68019b72ec0037d3db40078b19900106189900265a59b6006d5b5299f1cb4e3f314d866c1c606b013801ca97c7e001bab76e004253bd000988093801561b5f002f3f6c000676580800e0bdc9801e5b6290041d0e7e009a3b0a1801b53d4967bf2d18fbc53619706f819c04e0072a7dbfc006ef91e8010a036400263965a0055cba0800bdaa140019eed9e0038636000079e8fd401086a808026c285c6006d475219eecb3e3ef14b865c1be067013801caa9b82001bd67180042b87bc0099647d001584034002f8de2e006812a0c00e26049001eaf5870042ba15a009bdbfad801b4ed4767b32cd8fac52e19706f819c0460072ad0c64006fbb7b0010bc1f8002678faa0056635e800bf0d97001a2055d0038ccbca007b3b5c4010c169500272b8036006d2f5199eacb2e3e7149864c1be067011801cabc717001c022b600431d938009a5f510015a94ba002fe4fbe0068d42f000e3fb0e001eecc9c00434d90c009d76329801b49d4567a72c98f8c52619306f819c0460072af1c5c007008ad8010c764e002697d440056a52e800bf93ef801a350bc0038fec38007bb3274010d364380275d8cb6006d275159e9cb263e3149864c1be067011801cabc618001c0258400431e6dc009a61fd0015a9c09002fe62800068d715800e40213001eedd7300435018e009d7d42d801b49d4567a72c98f8c52619306f819c0460072b1ce4c00706d0f8010d5c7e0026b89f20056faea800c048ae801a4b904003935212007c354b4010e6eb9002793e436006d1b5119e7cb1e3df147864c1be067011801cacfc00001c2f290004385960009b48df0015cc53b00303ed480069b876400e5edfc001f2c4a60043e61ac009f1ef81801b44d43679b2c58f7c51e18f06d819c0460072b6bd0400710e500010ed4810026f292c005785b7800c1ac3d001a83fa20039b037a007d2f1740110c6f18027fc6756006d075099e5cb0e3db145863c1b6067011801cae3cf7001c5ce120043edf4c009c4a230015f275a00308dc9a006a659c000e78fd3801f6ab4800447c20c00a0c125d801b3fd41678f2c18f5c51618f06d819c0460072ba8ea40071b2f40011074e100272c5a000580fca400c2e5c4001aaed3e003a17b5c007e269e801131a550028643cb6006cf75039e2cafe3d7143863c1b6067011801caf5f02001c86d32004457948009d343b80161559b0030e72b0006b2ba1c00e93167001fa91e80045123ea00a263fd9801b3ad3fe7832bd8f4c50e18b06d819c0460072bfd0e400726ed9001121d5400276d5c20058a99c000c44beb801ae050b003a7ffdc007f201700115728f8028ccf5e6006ce34fb9dfcaee3cf141862c1b6067011801cb08be4001cb0ca60044b7534009e1d7300163808b003135b98006bd6d2000eace6c801fe6eb90045a70bc00a403d21801b36d3de77b2b98f3c50618b06d819c0460072c3eef800730543001139e4d0027a7e46005924dc800c561c9801b12a6d003afb18a0080174ac0117c5f1802934ff36006cd34f59ddcade3cb141862c1ae067011801cb1c174001cdc482004523368009f246480165ec6500318fce6006cbbff400ed2288002037c0000463d3a600a5a7a45801b31d3c676f2b58f1c4fe18706b818c0460072c8372800739993001150fa80027df1b00059a67b000c6ade8001b40154003b720260081421000119e2b78029938d46006cc34ef9dbcace3c713f861c1ae063011801cb26044001cf1ec8004553f88009f8d4180166c6b20031b28f6006d11ba400edf1fd802056c59004687a7200a677f71801b2fd3b676b2b38f1c4fe18706b818c0460072cb5ae000740bc38011613f000280430a005a071a800c77af4001b59db6003bb05c00081d733c011b48760029d21ee6006cb74eb9d9cac63c313d861c1ae063011801cb379f9001d18ebc0045b631c00a094b500169317800320c5de006dd7a6800ef90a0002094cd000471c88c00a818fb5801b2bd39e7632af8efc4f618306b818c0460072d07e000074bc54801179e9000283f996005a9392c00c8e2eb001b8b54f003c17ee40082cf308011d9bdc802a3a66d6006ca74e39d7cab63bf13b860c1ae063011801cb49c29001d45dbc00461856800a16af48016b648800325b894006e82ff800f12edc8020d2ced0047b173600a9ba771801b27d3867572ad8eec4ee18306b818c0460072d51804007571860011928f300287541a005b0fcc400c9f922001bbe2ee003c94b4a0083c72f4011fef9f002aa2d576006c974dd9d4caae3bb13b860c1a6063011801cb5c6a3001d6e2ac00467c66000a25aa28016d99ce0032aad44006f4e7fc00f32263002110cc90048466a200ab5c705801b23d36e74f2a98edc4e6183069818c0460072d9d2b4007614130011abb060028b82cc005bac59000cb6394801beffa7003cfc6de0084bf1bc0122438d002b0b6266006c874d79d2ca9e3b313985fc1a6063011801cb67595001d874e60046b767400a2fa5d0016ef6680032e3e84006fdb2ac00f433bf002139aa90048a8b6a00ac70a65801b21d35e74b2a78ecc4e617f069818c0460072dbe4dc00765c630011b85930028d2f04005be327000cbeed4801c05716003d304c000853b22401236dc9802b3fbcb6006c7f4d59d1ca963b313985fc1a6063011801cb7547f001da8dec00470745800a39b3900170a65800332794e0070696a800f58ba700216d15c00492467e00adcc455801b1ed34e7432a58ecc4de17f069818c0460072e021dc007700c90011ce900002908968005c6fc4400cd2964001c2fc44003d96b020086303840125bbb0002ba76f86006c734cf9cfca8e3af13785fc1a6063011801cb89269001dd2ad800476d7d400a4aa1980172d885003378c9c0071315dc00f729ec8021ab0b20049b980000af6f769801b1ad33673b2a18eac4de17b069818c0460072e529680077a94e0011e83bb0029457f0005cfe8e800ce974b801c61c6e003dfe3b40087281040128103e802c104e56006c634c99cdca7e3ab13585ec1a6063011801cb9d7f6001dfd1600047d4a3800a59ea78017514d50033c8a9e0071ff42000f922cf8021e9025004a4eb0800b1133ed801b16d31e73329d8e9c4d617b067818c0460072e8ee0c00783e0e0011feccf00297b9fc005d7a68c00cfa9f6801c94bac003e7b50a00881d0c8012a5e8b002c783cf6006c574c59cbca763a713585ec19e063011801cbaf904001e279e400482f41400a677ce001774cc4003417b3e0072a8ba000fabcab8022263ad004ae23e800b2b315d801b13d30672b29b8e8c4ce17b067818c0460072ee2f100078eb1b801218e560029b92fc005e0a2b400d11a96801cc718b003ee3102008914eac012cb3c9002ce162c6006c474bf9c9ca663a313385dc19e063011801cbbf3ee001e4d93000488a83c00a751ce001793e0200346879400736ffb800fcca8e002279156004b75dea00b4536e1801b10d2f67232998e7c4ce177067817c0460072f2277c007983e880122fce60029efc90005e98d4000d25803001cf17bb003f66b4c008a60f18012f026f002d498936006c3b4bb9c7ca5e39f13185dc19e05f011801cbd4e88001e79adc0048f422800a84a280017b80c60034b8daa00741bcac00fe6af00022b75fb004c0b55200b5f8e65801b0cd2de71b2958e6c4c6177067817c0460072f6ecd8007a3365001246dd7002a26926005f1568800d36a91001d1bcdd003fcd614008b56ec001315122002db1c5b6006c2f4b59c5ca5639b13185dc19e05f011801cbe55f7001ea0a1a004950c6800a9261d8017dbef4003514efe0074e3ed0010005aa0022f4e37004c9f16e00b79a369801b09d2ce7132938e5c4be173067817c0460072faea74007ac02800125de5b002a5aaa0005f8b44400d49989801d43b7c00401b672008c11cf0013311db002e00ee76006c234b19c3ca4639712f85cc19e05f011801cbec567001eb406800498506800a991468017e93ef003536c6a0075376300100d0038023133a2004ce808a00b868899801b08d2c670f2918e5c4be173067817c0460072fe4308007b353580126b804002a80b54005fecd7000d566ac001d6c9b8004080a92008cc98500134cb75002e4ef806006c1b4ad9c2ca4639312f85cc19605f011801cbfd560001ed5e520049d704000aa6e7280180d4d40035869c80076061380102cd9f802350bc1004d7be1600ba0a891801b05d2b670b28f8e4c4b6173065817c0460073028f7c007bd4de801286314002ab754a00606c54800d6a60c801d970870040e78b0008dbf8fc01371b03002eb78866006c0f4a99c0ca3639312d85cc19605f011801cc0a416001ef5496004a18ffc00aaddfa00181b30f0035a9ca200765cd1801039fd780237023f004dc75ae00badfd71801b03d2a670328d8e4c4b6173065817c046007302905c007bd525801286400002ab77ea00606cc4000d6a729001d973470040e7f60008dc090401371d6d002eb7f5f6006c0f4a99c0ca3639312d85cc19605f011801cc117ee001f02f92004a342d000ab49b500182c36d0035ca2960076acd0c0104621080238d331004e0d49400bba5e45801b02d29e70328d8e3c4b6173065817c0460073045fb8007c0be500128d0b5002ad26d40060b0db800d728a6001dab344004118844008e34ccc01383526002ee97946006c0b4a79c0ca3638f12d85cc19605f011801cc118d7001f03422004a351c800ab4c6180182ca8a0035cb4ae0076af9e0010468e100238e389004e0fbf600bbace11801b02d29e70328d8e3c4b6173065817c046007306f228007c5ef900129ae63002aeef220060fd49c00d81a91801dc97dc00414e652008eb5a6801396af3802f203b66006c034a59bfca2e38f12b85bc19605f011801cc23411001f2bcc4004a93d8800ac2b3b801850f620036287a60077797f0010604120023cbba0004ea3ba600bd4fce5801affd28e6fb28b8e2c4ae16f065817c04600730c2350007d17868012b2ac8002b26c2000617b1b400d92dd2801df3eba0041b52c0008fabaf0013bbb08802f890696006bf749f9bdca2638b12b85bc19605f011801cc354a2001f54c8a004b0065400ad272080187077400366d40200782327801079f238024093e6004f37cd600bef3425801afcd27e6f32878e1c4ae16f065817c04600730f3fb8007d8cf00012c7420002b5df3a0061f71c400da3c0d001e1da4600421a60600909e3e8013e0366802ff09fa6006bef49d9bcca1e38712b85bc19605f011801cc442e5001f752de004b3db2000adb1bf00188c53d0036b2e380078b24500108fa4600243d3da004fb511800c0568d1801afad26e6ef2878e1c4a616f065817c0460073110b94007dd4b78012cf6c8002b6c6fe0062314f400dacb8e801e2c91600423e91a0090f4f70013ed447003015a376006beb49b9bbca1e38712985bc19605f011801cc4a905001f7daea004b546c000ade84080189098b0036bda560078ccacc01093a17002446c5a004fcbf8000c0973b1801af9d2666ef2858e1c4a616f065817c046007313e0a0007e334e8012df4f9002b9634200628974c00dbb426801e506590042811720091945bc01405433803059ac06006be34999baca1638312985ac19605f011801cc57703001f9b800004ba769c00aec62d8018afac300370ed520079bd3ac010b392d80248363f00505e1bc00c236265801af7d25e6eb2838e0c4a616b063817c04600731950f8007ef1468012fae29002bd5e1e00631c70000dcf71e801e84eae00430295e00928a73c0142a5360030c2d256006bd74939b8ca0637f12785ac18e05f011801cc6d597001fcb2dc004c0876000afa86d0018d471400375f988007a67458010cd50d8024c0ec60050f26a600c3db055801af4d2466e32818dfc49e16b063817c04600731ca3e0007f6a9680130c6c8002bfe51e00638712400de0598001eaeb70004367f1e00937cf840144ee4100312aba76006bcf4919b7ca0637f12785ac18e05f011801cc7ac67001fe99fe004c5c4e000b067420018ef11b0037a3262007b0e584010e6a508024fd8a9005184ae200c57ac95801af2d23e6df27f8dfc49e16b063817c0460073223bc400802c0200132854f002c3e7fa00641aee000df8238001ee1eff0043cee100094732f00147400d00319422d6006bc348b9b5c9f637b125859c18e05f011801c⟩
def rows1080_2Bpick : ℕ → ℕ := entry 7 0x9f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080
theorem rows1080_2Bvalid : rows1080_2B.check 1024 100000000 14194000 250000 5310000 7508600
    rates1080G fourthR fourthP X1080_2 cumU cumV = true := by decide +kernel
theorem rows1080_2Bcap : rows1080_2B.toRows.guardCheck 100000000 table1080_2.size table1080_2.right table1080_2.B rows1080_2Bpick
    5931000 7831000 (table1080_2.moments 4) (table1080_2.moments 5) = true := by decide +kernel
theorem rows1080_2Bbound {ι : Type*} {I : Finset ι} {w t : ι → ℚ} {L : Layers (rat 100000000 14194000)}
    (HX : PayTable L 1024 100000000 X1080_2)
    (H : CoarseSource L (rat 100000000 250000) (rat 100000000 7508600) (cfg1080G.E*cfg1080G.V) I w t)
    (HM : Mass I w t (rat 100000000 250000) (rat 100000000 5310000)) :
    Guard I w t 100000000 table1080_2.size table1080_2.right table1080_2.B 5931000 7831000 (table1080_2.moments 4) (table1080_2.moments 5) :=
  (CoarseRows.ready H HX commonQuad valid1080G rows1080_2Bvalid).guard (by decide) HM rows1080_2Bcap
end Iris71.Certificate.Data
end

/- IrisSchedule -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def params880 : Parameters :=
  ⟨12238600, 6760000, 5620472, 5620472, 5496910, 5496910, 5728394, 5796565,
    cfg880G, cfg880H, cfg880g, cfg880h⟩
structure Cutoffs880 where
  g₀ : ℕ
  g₁ : ℕ
  h₀ : ℕ
  h₁ : ℕ
  c₀ : ℕ
  c₁ : ℕ
def cutoffs880 : ℕ → Cutoffs880
  | 0 => ⟨5620472, 5620472, 5496910, 5496910, 5728394, 5796565⟩
  | 1 => ⟨5859908, 5922681, 5685835, 5685835, 5639910, 5718276⟩
  | 2 => ⟨5812513, 5924191, 5706361, 5706361, 5722031, 5769128⟩
  | 3 => ⟨5960000, 6061267, 5737468, 5737468, 5789788, 5826452⟩
  | 4 => ⟨6005000, 6087830, 5764766, 5764766, 5749819, 5794159⟩
  | 5 => ⟨5992893, 6036374, 5777406, 5786441, 5503826, 5708631⟩
  | 6 => ⟨6017052, 6097154, 5757993, 5799274, 5498038, 5703059⟩
  | 7 => ⟨5974087, 6040781, 5620077, 5774717, 5502011, 5700015⟩
  | 8 => ⟨5989941, 6080869, 5647263, 5764557, 5500215, 5702998⟩
  | 9 => ⟨5953909, 6035355, 5679996, 5816574, 5500147, 5697065⟩
  | 10 => ⟨6009211, 6026025, 5735000, 5799342, 5496843, 5707896⟩
  | 11 => ⟨6013117, 6030441, 5785755, 5792219, 5498048, 5709156⟩
  | 12 => ⟨6013215, 6021834, 5784022, 5784022, 5491962, 5711226⟩
  | 13 => ⟨6015174, 6022625, 5780579, 5780579, 5491752, 5719450⟩
  | 14 => ⟨6020345, 6028862, 5775050, 5775050, 5495906, 5728028⟩
  | 15 => ⟨6022291, 6029282, 5778821, 5778821, 5495469, 5739125⟩
  | 16 => ⟨6033913, 6033913, 5775229, 5775229, 5494579, 5739096⟩
  | 17 => ⟨5961667, 5961667, 5762649, 5762649, 5491506, 5744602⟩
  | 18 => ⟨5909032, 5909032, 5727802, 5727802, 5487220, 5738470⟩
  | 19 => ⟨5862159, 5862159, 5678755, 5678755, 5493573, 5761701⟩
  | 20 => ⟨6246496, 6246496, 5611884, 5611884, 5504796, 5769593⟩
  | _ => ⟨7211229, 7211229, 5913418, 5913418, 5533953, 5852346⟩
def paramsFor880 (i : ℕ) : Parameters :=
  let w := cutoffs880 i
  { params880 with
    U₀ := w.g₀
    U₁ := w.g₁
    h₀ := w.h₀
    h₁ := w.h₁
    B₀ := w.c₀
    B₁ := w.c₁ }
def bin880 : ℕ → Bin
  | 0 => ⟨3750, X880_0, table880_0⟩
  | 1 => ⟨3950, X880_1, table880_1⟩
  | 2 => ⟨4265, X880_2, table880_2⟩
  | 3 => ⟨4510, X880_3, table880_3⟩
  | 4 => ⟨4710, X880_4, table880_4⟩
  | 5 => ⟨4845, X880_5, table880_5⟩
  | 6 => ⟨4970, X880_6, table880_6⟩
  | 7 => ⟨5065, X880_7, table880_7⟩
  | 8 => ⟨5160, X880_8, table880_8⟩
  | 9 => ⟨5280, X880_9, table880_9⟩
  | 10 => ⟨5380, X880_10, table880_10⟩
  | 11 => ⟨5480, X880_11, table880_11⟩
  | 12 => ⟨5605, X880_12, table880_12⟩
  | 13 => ⟨5730, X880_13, table880_13⟩
  | 14 => ⟨5855, X880_14, table880_14⟩
  | 15 => ⟨5980, X880_15, table880_15⟩
  | 16 => ⟨6150, X880_16, table880_16⟩
  | 17 => ⟨6360, X880_17, table880_17⟩
  | 18 => ⟨6570, X880_18, table880_18⟩
  | 19 => ⟨6800, X880_19, table880_19⟩
  | 20 => ⟨7110, X880_20, table880_20⟩
  | _ => ⟨7498, X880_21, table880_21⟩
theorem validBin880_0 : (bin880 0).Valid (paramsFor880 0) :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_0Gbound x h, fun x h => rows880_0Hbound x h,
    fun x h m => rows880_0gbound x h m, fun x h m => rows880_0hbound x h m,
    fun x h m => rows880_0Bbound x h m⟩
def paramsBase : Parameters :=
  ⟨12238600, 5698460, 5600000, 5600000, 5486947, 5486947, 5332300, 5356757,
    cfg880G, cfg880H, cfg880g, cfg880h⟩
structure CutoffsBase where
  g₀ : ℕ
  g₁ : ℕ
  h₀ : ℕ
  h₁ : ℕ
  c₀ : ℕ
  c₁ : ℕ
def cutoffsBase : ℕ → CutoffsBase
  | 0 => ⟨5600000, 5600000, 5486947, 5486947, 5332300, 5356757⟩
  | 1 => ⟨5371216, 5391008, 5457884, 5476118, 5325026, 5343297⟩
  | 2 => ⟨5436069, 5436069, 5499977, 5514350, 5388378, 5411739⟩
  | 3 => ⟨5481811, 5501135, 5594565, 5606618, 5457354, 5472090⟩
  | 4 => ⟨5518635, 5518635, 5591248, 5591248, 5490697, 5504735⟩
  | 5 => ⟨5549536, 5549536, 5610213, 5610213, 5530904, 5556485⟩
  | 6 => ⟨5558190, 5558190, 5651005, 5651005, 5552613, 5580493⟩
  | 7 => ⟨5548771, 5566985, 5691300, 5698958, 5572706, 5615806⟩
  | 8 => ⟨5571628, 5588504, 5716880, 5716880, 5609757, 5641222⟩
  | 9 => ⟨5608929, 5608929, 5730741, 5737756, 5628417, 5666827⟩
  | 10 => ⟨5607614, 5617166, 5731777, 5736966, 5653654, 5688146⟩
  | 11 => ⟨5605889, 5620067, 5704909, 5714160, 5652149, 5685604⟩
  | 12 => ⟨5612599, 5612599, 5659137, 5669523, 5653612, 5687322⟩
  | 13 => ⟨5627321, 5627321, 5669638, 5678123, 5652232, 5684973⟩
  | 14 => ⟨5656991, 5656991, 5623893, 5634052, 5656991, 5681668⟩
  | 15 => ⟨5734296, 5734296, 5617174, 5627704, 5658697, 5683429⟩
  | 16 => ⟨5807663, 5807663, 5575607, 5584531, 5661318, 5681980⟩
  | 17 => ⟨5886901, 5886901, 5551210, 5565993, 5657128, 5683494⟩
  | 18 => ⟨5978132, 5978132, 5518686, 5525703, 5654974, 5688686⟩
  | 19 => ⟨6114115, 6114115, 5541887, 5541887, 5665009, 5682186⟩
  | 20 => ⟨6308242, 6308242, 5604939, 5604939, 5651733, 5686622⟩
  | 21 => ⟨6586534, 6586534, 5730915, 5730915, 5662640, 5687965⟩
  | 22 => ⟨7175000, 7175000, 5964674, 5964674, 5677951, 5692062⟩
  | _ => ⟨250000, 250000, 6053525, 6053525, 5683130, 5692549⟩
def paramsForBase (i : ℕ) : Parameters :=
  let w := cutoffsBase i
  { paramsBase with
    U₀ := w.g₀
    U₁ := w.g₁
    h₀ := w.h₀
    h₁ := w.h₁
    B₀ := w.c₀
    B₁ := w.c₁ }
def binBase : ℕ → Bin
  | 0 => ⟨3610, XBase_0, tableBase_0⟩
  | 1 => ⟨4440, XBase_1, tableBase_1⟩
  | 2 => ⟨5050, XBase_2, tableBase_2⟩
  | 3 => ⟨5440, XBase_3, tableBase_3⟩
  | 4 => ⟨5590, XBase_4, tableBase_4⟩
  | 5 => ⟨5730, XBase_5, tableBase_5⟩
  | 6 => ⟨5906, XBase_6, tableBase_6⟩
  | 7 => ⟨6074, XBase_7, tableBase_7⟩
  | 8 => ⟨6230, XBase_8, tableBase_8⟩
  | 9 => ⟨6380, XBase_9, tableBase_9⟩
  | 10 => ⟨6495, XBase_10, tableBase_10⟩
  | 11 => ⟨6610, XBase_11, tableBase_11⟩
  | 12 => ⟨6720, XBase_12, tableBase_12⟩
  | 13 => ⟨6830, XBase_13, tableBase_13⟩
  | 14 => ⟨6935, XBase_14, tableBase_14⟩
  | 15 => ⟨7030, XBase_15, tableBase_15⟩
  | 16 => ⟨7125, XBase_16, tableBase_16⟩
  | 17 => ⟨7220, XBase_17, tableBase_17⟩
  | 18 => ⟨7357, XBase_18, tableBase_18⟩
  | 19 => ⟨7500, XBase_19, tableBase_19⟩
  | 20 => ⟨7675, XBase_20, tableBase_20⟩
  | 21 => ⟨7900, XBase_21, tableBase_21⟩
  | 22 => ⟨8095, XBase_22, tableBase_22⟩
  | _ => ⟨8477, XBase_23, tableBase_23⟩
theorem validBinBase_0 : (binBase 0).Valid (paramsForBase 0) :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_0Gbound x h, fun x h => rowsBase_0Hbound x h,
    fun x h m => rowsBase_0gbound x h m, fun x h m => rowsBase_0hbound x h m,
    fun x h m => rowsBase_0Bbound x h m⟩
def params1080 : Parameters :=
  ⟨14194000, 7508600, 5931000, 7831000, 5931000, 7831000, 5931000, 7831000,
    cfg1080G, cfg1080H, cfg1080g, cfg1080h⟩
def bin1080 : ℕ → Bin
  | 0 => ⟨2610, X1080_0, table1080_0⟩
  | 1 => ⟨4350, X1080_1, table1080_1⟩
  | _ => ⟨5800, X1080_2, table1080_2⟩
theorem validBin1080_0 : (bin1080 0).Valid params1080 :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows1080_0Gbound x h, fun x h => rows1080_0Hbound x h,
    fun x h m => rows1080_0gbound x h m, fun x h m => rows1080_0hbound x h m,
    fun x h m => rows1080_0Bbound x h m⟩
theorem validBin1080_1 : (bin1080 1).Valid params1080 :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows1080_1Gbound x h, fun x h => rows1080_1Hbound x h,
    fun x h m => rows1080_1gbound x h m, fun x h m => rows1080_1hbound x h m,
    fun x h m => rows1080_1Bbound x h m⟩
theorem validBin1080_2 : (bin1080 2).Valid params1080 :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows1080_2Gbound x h, fun x h => rows1080_2Hbound x h,
    fun x h m => rows1080_2gbound x h m, fun x h m => rows1080_2hbound x h m,
    fun x h m => rows1080_2Bbound x h m⟩
theorem select1080 {Q : ℚ} {L : Layers (rat 100000000 params1080.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 params1080.gap) (rat 100000000 205000) Q) :
    ∃ i < 3, (bin1080 i).Selected L Q ∧ (bin1080 i).Valid params1080 := by
  rcases lt_or_ge Q (rat 200 2610) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,X1080_0pay⟩,validBin1080_0⟩
  rcases lt_or_ge Q (rat 200 4350) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,X1080_1pay H lo1⟩,validBin1080_1⟩
  exact ⟨2,by decide,⟨(cap1080 H).le,X1080_2pay H lo2⟩,validBin1080_2⟩
end Iris71.Certificate.Data
end

/- AtlasRecipe71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
def weakTop : ℚ := 95307986 / 24914673
def halfTop : ℚ := 88024 / 28896
def weakHalf : ℚ := 23087077759 / 7830325800
def smallFront : ℚ := val 6000000
def smallBack : ℚ := val 3030000
structure Recipe (p : Parameters) (E : ℚ) : Prop where
  gap : 0 < val p.gap
  G : baseLens.Compatible p.G E
  H : ∀ l : Pane, l.lens.Compatible p.H E
  g : baseLens.Compatible p.g E
  h : firstPane.lens.Compatible p.h E
  sg : p.G.Y = topRate
  sh : p.H.Y = halfTop
  wg : p.g.Y = weakTop
  wh : p.h.Y = weakHalf
  fg : 2*p.G.f ≤ smallFront
  fg' : 2*p.g.f ≤ smallFront
  fh : p.H.f ≤ smallBack
  fh' : p.h.f ≤ smallBack
  L : p.G.L = 11 ∧ p.H.L = 11 ∧ p.g.L = 11 ∧ p.h.L = 11
  A : p.H.A = p.G.A ∧ p.g.A = p.G.A ∧ p.h.A = p.G.A
open Iris71.Certificate.Data
theorem recipe880 : Recipe params880 Dual.E₁ := by
  have g : baseLens.Compatible cfg880G Dual.E₁ := by
    constructor
    · rfl
    · rfl
    · rfl
    · change 88024/21672 ≤ (1:ℚ)*topRate
      rw [one_mul,topRate]
    · norm_num [Dual.E₁,Dual.V,cfg880G,baseLens]
  have h (l : Pane) : l.lens.Compatible cfg880H Dual.E₁ := by
    constructor
    · rfl
    · rfl
    · rfl
    · change 88024/28896 ≤ (3/4:ℚ)*topRate
      norm_num [topRate]
    · norm_num [Dual.E₁,Dual.V,cfg880H,Pane.lens]
  have g' : baseLens.Compatible cfg880g Dual.E₁ := by
    exact ⟨rfl,rfl,rfl,by change weakTop ≤ 1*topRate;norm_num [weakTop,topRate],g.staticCost⟩
  have h' : firstPane.lens.Compatible cfg880h Dual.E₁ := by
    exact ⟨rfl,rfl,rfl,by change weakHalf ≤ 3/4*topRate;norm_num [weakHalf,topRate],(h _).staticCost⟩
  refine ⟨Dual.val_pos (by decide),g,h,g',h',rfl,rfl,rfl,rfl,?_,?_,?_,?_,
    ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩ <;>
      norm_num [params880,cfg880G,cfg880g,cfg880H,cfg880h,smallFront,smallBack,Dual.val,Dual.unit,Certificate.rat]
theorem recipeBase : Recipe paramsBase Dual.E₁ := by
  have g : baseLens.Compatible cfg880G Dual.E₁ := by
    constructor
    · rfl
    · rfl
    · rfl
    · change 88024/21672 ≤ (1:ℚ)*topRate
      rw [one_mul,topRate]
    · norm_num [Dual.E₁,Dual.V,cfg880G,baseLens]
  have h (l : Pane) : l.lens.Compatible cfg880H Dual.E₁ := by
    constructor
    · rfl
    · rfl
    · rfl
    · change 88024/28896 ≤ (3/4:ℚ)*topRate
      norm_num [topRate]
    · norm_num [Dual.E₁,Dual.V,cfg880H,Pane.lens]
  have g' : baseLens.Compatible cfg880g Dual.E₁ := by
    exact ⟨rfl,rfl,rfl,by change weakTop ≤ 1*topRate;norm_num [weakTop,topRate],g.staticCost⟩
  have h' : firstPane.lens.Compatible cfg880h Dual.E₁ := by
    exact ⟨rfl,rfl,rfl,by change weakHalf ≤ 3/4*topRate;norm_num [weakHalf,topRate],(h _).staticCost⟩
  refine ⟨Dual.val_pos (by decide),g,h,g',h',rfl,rfl,rfl,rfl,?_,?_,?_,?_,
    ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩ <;>
      norm_num [paramsBase,cfg880G,cfg880g,cfg880H,cfg880h,smallFront,smallBack,Dual.val,Dual.unit,Certificate.rat]
theorem recipe1080 : Recipe params1080 Dual.E₂ := by
  have g : baseLens.Compatible cfg1080G Dual.E₂ := by
    constructor
    · rfl
    · rfl
    · rfl
    · change 88024/21672 ≤ (1:ℚ)*topRate
      rw [one_mul,topRate]
    · norm_num [Dual.E₂,Dual.V,cfg1080G,baseLens]
  have h (l : Pane) : l.lens.Compatible cfg1080H Dual.E₂ := by
    constructor
    · rfl
    · rfl
    · rfl
    · change 88024/28896 ≤ (3/4:ℚ)*topRate
      norm_num [topRate]
    · norm_num [Dual.E₂,Dual.V,cfg1080H,Pane.lens]
  have g' : baseLens.Compatible cfg1080g Dual.E₂ := by
    exact ⟨rfl,rfl,rfl,by change weakTop ≤ 1*topRate;norm_num [weakTop,topRate],g.staticCost⟩
  have h' : firstPane.lens.Compatible cfg1080h Dual.E₂ := by
    exact ⟨rfl,rfl,rfl,by change weakHalf ≤ 3/4*topRate;norm_num [weakHalf,topRate],(h _).staticCost⟩
  refine ⟨Dual.val_pos (by decide),g,h,g',h',rfl,rfl,rfl,rfl,?_,?_,?_,?_,
    ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩ <;>
      norm_num [params1080,cfg1080G,cfg1080g,cfg1080H,cfg1080h,smallFront,smallBack,Dual.val,Dual.unit,Certificate.rat]
end Iris71.Geo
end
end

/- AtlasTier71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
def Classified (family : Family) (P : Ideal R) : Prop := family = .base ∨
  ∃ F d, PlaneLaw P F d ∧ match family with
  | .full => topRate ≤ intrinsic F
  | .weak => weakTop ≤ intrinsic F ∧ weakHalf ≤ firstPane.rate F
  | .front => halfTop ≤ firstPane.rate F
  | .back => halfTop ≤ secondPane.rate F
  | .base => True
theorem full_weak : weakTop ≤ topRate := by norm_num [topRate,weakTop]
theorem half_weak : weakHalf ≤ halfTop := by norm_num [weakHalf,halfTop]
theorem top_half {l : Pane} (ht : topRate ≤ intrinsic F) : halfTop ≤ l.rate F := by
  have he : halfTop = 3/4*topRate := by norm_num [halfTop,topRate]
  rw [he,Pane.rate]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ht (by norm_num)) (by positivity)
theorem Classified.sG {f : Family} (h : Classified f P) (hc : Recipe p E)
    (hu : f.strongG) : baseLens.Screen p.G P := by
  rcases h with rfl|⟨F,d,hF,h⟩
  · contradiction
  cases f <;> try contradiction
  exact ⟨F,d,hF,by rw [hc.sg];exact h⟩
theorem Classified.sH {f : Family} (h : Classified f P) (hc : Recipe p E)
    (hu : f.strongH) : firstPane.lens.Screen p.H P := by
  rcases h with rfl|⟨F,d,hF,h⟩
  · contradiction
  cases f <;> try contradiction
  · exact ⟨F,d,hF,by rw [hc.sh];exact top_half (l:=firstPane) h⟩
  exact ⟨F,d,hF,by rw [hc.sh];exact h⟩
theorem Classified.sJ {f : Family} (h : Classified f P) (hc : Recipe p E)
    (hu : f.strongJ) : secondPane.lens.Screen p.H P := by
  rcases h with rfl|⟨F,d,hF,h⟩
  · contradiction
  cases f <;> try contradiction
  · exact ⟨F,d,hF,by rw [hc.sh];exact top_half (l:=secondPane) h⟩
  exact ⟨F,d,hF,by rw [hc.sh];exact h⟩
theorem Classified.g {f : Family} (h : Classified f P) (hc : Recipe p E)
    (hu : f.useG) : baseLens.Screen p.g P := by
  rcases h with rfl|⟨F,d,hF,h⟩
  · contradiction
  cases f <;> try contradiction
  · exact ⟨F,d,hF,by rw [hc.wg];exact full_weak.trans h⟩
  exact ⟨F,d,hF,by rw [hc.wg];exact h.1⟩
theorem Classified.h {f : Family} (h : Classified f P) (hc : Recipe p E)
    (hu : f.useH) : firstPane.lens.Screen p.h P := by
  rcases h with rfl|⟨F,d,hF,h⟩
  · contradiction
  cases f <;> try contradiction
  · exact ⟨F,d,hF,by rw [hc.wh];exact half_weak.trans (top_half (l:=firstPane) h)⟩
  · exact ⟨F,d,hF,by rw [hc.wh];exact h.2⟩
  exact ⟨F,d,hF,by rw [hc.wh];exact half_weak.trans h⟩
end Iris71.Geo
end
end

/- AtlasClassify71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
theorem PlaneLaw.intrinsic_eq (h : PlaneLaw P F d) :
    intrinsic F = (2*14448^2 / 88024^2 * planeX F +
      14448*(2*73576-14448) / 88024^2 * planeY F) / Dual.V := by
  rw [intrinsic,staticFee,h.index,area_formula]
  rfl
theorem first_eq (F : R) : firstPane.rate F = 3/4*intrinsic F + planeB F/(4*B) := by
  rw [Pane.rate,seed_wt]
  change 3/4 * intrinsic F + (planeB F:ℚ)*88024 / (4*((277199:ℕ)+1:ℚ)) = _
  norm_num [B];ring
theorem second_eq (F : R) : secondPane.rate F = 3/4*intrinsic F + planeA F/(4*A) := by
  rw [Pane.rate,seed_wt]
  change 3/4 * intrinsic F + (planeA F:ℚ)*88024 / (4*((3611999:ℕ)+1:ℚ)) = _
  norm_num [A];ring
theorem PlaneLaw.full (h : PlaneLaw P F d)
    (hc : 2 ≤ planeY F ∨ (1 ≤ planeY F ∧ 6 ≤ planeX F) ∨ 11 ≤ planeX F) :
    Classified .full P := by
  refine Or.inr ⟨F,d,h,?_⟩
  change topRate ≤ intrinsic F
  rw [h.intrinsic_eq,topRate,Dual.V]
  rcases hc with h₁|⟨h₁,h₂⟩|h₁
  · have : (2:ℚ) ≤ planeY F := by exact_mod_cast h₁
    have hx : (1:ℚ) ≤ planeX F := by
      have hle : planeY F ≤ planeX F := by
        apply MvPolynomial.degreeOf_le_iff.mpr
        intro a ha
        apply le_trans _ (Finset.le_sup (f:=jetF slots) ha)
        change a 1 ≤ a 0 + a 1 + a 2
        omega
      exact_mod_cast (show 1 ≤ planeX F by omega)
    linarith only [this,hx]
  · have : (1:ℚ) ≤ planeY F := by exact_mod_cast h₁
    have hv : (6:ℚ) ≤ planeX F := by exact_mod_cast h₂
    linarith only [this,hv]
  have : (11:ℚ) ≤ planeX F := by exact_mod_cast h₁
  linarith only [this,Nat.cast_nonneg (α:=ℚ) (planeY F)]
theorem PlaneLaw.weak (h : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hx : 5 ≤ planeX F) (hb : 1 ≤ planeB F) : Classified .weak P := by
  have he : weakTop ≤ intrinsic F := by
    rw [h.intrinsic_eq,weakTop,Dual.V]
    have hy' : (1:ℚ) ≤ planeY F := by exact_mod_cast hy
    have hx' : (5:ℚ) ≤ planeX F := by exact_mod_cast hx
    linarith only [hx',hy']
  refine Or.inr ⟨F,d,h,he,?_⟩
  rw [first_eq]
  have hb' : (1:ℚ) ≤ planeB F := by exact_mod_cast hb
  unfold B weakHalf
  unfold weakTop at he
  norm_num
  linarith only [hb',he]
theorem PlaneLaw.front (h : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hx : (1 ≤ planeX F ∧ 18 ≤ planeB F) ∨ (2 ≤ planeX F ∧ 14 ≤ planeB F) ∨
      (3 ≤ planeX F ∧ 10 ≤ planeB F) ∨ (4 ≤ planeX F ∧ 6 ≤ planeB F)) :
    Classified .front P := by
  refine Or.inr ⟨F,d,h,?_⟩
  change halfTop ≤ firstPane.rate F
  rw [first_eq,h.intrinsic_eq,halfTop,B,Dual.V]
  have hy' : (1:ℚ) ≤ planeY F := by exact_mod_cast hy
  rcases hx with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    have u := Nat.cast_le (α:=ℚ) |>.mpr h₁ <;>
    have v := Nat.cast_le (α:=ℚ) |>.mpr h₂ <;> norm_num <;> push_cast at u v <;> linarith only [u,v,hy']
theorem PlaneLaw.back (h : PlaneLaw P F d) (ha : 500 ≤ planeA F) : Classified .back P := by
  refine Or.inr ⟨F,d,h,?_⟩
  change halfTop ≤ secondPane.rate F
  rw [second_eq,halfTop,A]
  have ha' : (500:ℚ) ≤ planeA F := by exact_mod_cast ha
  norm_num
  linarith only [ha',intrinsic_nn F]
end Iris71.Geo
end
end

/- AtlasSurvey71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
structure Survey (N : Net Ω (Fin 5)) (G C : ℕ) (E : ℚ) (p : Parameters)
    (tab : Layers (val p.mass)) : Prop where
  weights : Weigh N G C
  scale : ScaleEq G C E
  recipe : Recipe p E
  box : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits
  five : Focus N (AlgHom.id Ω R) slots limits (unitC C) 5 tab
  base : Focus N (generic slots Ω) threeSlots (rest orderBoth limits) (unitC C) 3 tab
  left : Focus N (generic slotsS Ω) fourSlots (rest orderS limits) (unitC C) 4 tab
  right : Focus N (generic slotsT Ω) fourSlots (rest orderT limits) (unitC C) 4 tab
  raw : ∀ i < tab.n, ∃ j : ℕ, (j:ℚ)/unitC C = tab.level i ∧
    tab.R i ≤ 6 * (finrank Ω (N.V j):ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1))
open Koala73.Slices Koala73.Slices.Orbit K1
open Koala6971.Order2 (Source2)
open Iris71.Certificate.Data
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h a₁ b₁ : ℕ} {U₁ : Submodule K1_14.L Source2}
theorem survey (d : Supply g w₀ Γ h U₁) (l : Scale h a₁ b₁)
    (h' : Pattern U₁ h tab) (hc : Recipe p ((a₁:ℚ)/b₁)) :
    Survey (l.net g w₀ Γ) (3*h*a₁) (3*h*b₁) (a₁/b₁) p tab := by
  have hb := l.pos
  have ha : 0 < a₁ := hb.trans l.heavy
  have hh : 0 < h := by have := l.low;omega
  refine ⟨l.weigh g w₀ Γ,⟨by positivity,by positivity,?_⟩,hc,l.box g w₀ Γ,
    d.eyesAll l h',d.eyesBoth l h',d.eyesS l h',d.eyesT l h',?_⟩
  · push_cast;field_simp
  intro i hi
  rw [h'.num] at hi
  refine ⟨b₁*(i+1),l.level h' i,?_⟩
  rw [h'.rank]
  exact d.bound_at l hi
theorem first_survey (d : Supply g w₀ Γ h U₁) (lo : 980 ≤ h) (hi : h ≤ 5433) :
    Survey ((scale_first lo hi).net g w₀ Γ) (3*h*15803) (3*h*1000) Dual.E₁ params880 d.first :=
  survey d (scale_first lo hi) d.pattern_first recipe880
theorem second_survey (d : Supply g w₀ Γ h U₁) (lo : 1515 ≤ h) (hi : h ≤ 5433) :
    Survey ((scale_second lo hi).net g w₀ Γ) (3*h*404) (3*h*27) Dual.E₂ params1080 (d.second lo) :=
  survey d (scale_second lo hi) (d.pattern_second lo) recipe1080
end Iris71.Geo
end
end

/- AtlasStaticPlace71 -/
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
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Koala7000.IsolatedJet22J (Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4 Support4Cap)
open MvPolynomial (aeval eval support_rename_of_injective degreeOf_le_iff)
open Atlas71.Static
variable {Q : Poly4} {H₀ : Flow.Raw}
theorem Packet.presentation (pk : Packet g w₀ Γ h) :
    ∃ M : Data71, ∃ D : Decode M Γ, M.overhead = h ∧ D.scalar = g := by
  obtain ⟨r,B,V,F,a,hC,hR,he,_⟩ := pk
  have hd : ∀ z ∈ Γ, (g z).natDegree ≤ 131071 + h := by
    intro z hz
    have hb := hC.degree z hz
    omega
  exact ⟨⟨h,r⟩,⟨g,hC.inj,hd,hR⟩,rfl,rfl⟩
theorem Flow.Lift.less (h : Flow.Lift F H₀) : H₀.support ⊆ F.support := by
  have he := h.small
  rwa [Flow.raw_support] at he
theorem Flow.Lift.four (h : Flow.Lift F H₀) (ht : degreeOf 4 F = 0) :
    ∃ Q : Poly4, rename Fin.castSucc Q = H₀ := by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 4)
  intro i hi
  have hh := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
  have hc : degreeOf i H₀ ≤ degreeOf i F := by
    rw [MvPolynomial.degreeOf_eq_sup,MvPolynomial.degreeOf_eq_sup];exact Finset.sup_mono h.less
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  exact (hh (Nat.eq_zero_of_le_zero (hc.trans ht.le))).elim
theorem Flow.Lift.fourCap (q : Flow.Lift F H₀) (h : rename Fin.castSucc Q = H₀)
    (hd : planeX F ≤ d) (hw : degreeOf 2 F = 0) (hs : degreeOf 3 F = 0) :
    HasCap4 Q ((d,d,0,d),0) := by
  intro m hm
  have ht : emb45Exp m ∈ H₀.support := by
    rw [← h,support_rename_of_injective (Fin.castSucc_injective 4)]
    exact mem_image.mpr ⟨m,hm,rfl⟩
  have hu := q.less ht
  have hj : jetF slots (emb45Exp m) ≤ d := (Finset.le_sup hu).trans hd
  have hy : emb45Exp m (2:Fin 4).castSucc ≤ 0 := degreeOf_le_iff.mp hw.le _ hu
  have hv : emb45Exp m (3:Fin 4).castSucc ≤ 0 := degreeOf_le_iff.mp hs.le _ hu
  change emb45Exp m (0:Fin 4).castSucc + emb45Exp m (1:Fin 4).castSucc +
    emb45Exp m (2:Fin 4).castSucc ≤ d at hj
  simp only [emb45Exp_apply_castSucc] at hj hy hv
  simp only [Support4Cap, Set.mem_ofPred_eq]
  omega
theorem eval_four (H : Poly4) (x : Fin 5 → BaseField) :
    eval x (rename Fin.castSucc H) = eval (x ∘ Fin.castSucc) H := by
  have hh : (eval x).comp (rename Fin.castSucc : Poly4 →ₐ[BaseField] Flow.Raw).toRingHom =
      eval (x ∘ Fin.castSucc) := by
    ext <;> simp
  exact DFunLike.congr_fun hh H
theorem eval_static (M : Data71) (D : Decode M Γ) (hd : D.scalar = g)
    (w₀ z : K) (hs : ∀ m ∈ Q.support, m 3 = 0) :
    eval (staticJetPoint M D z) Q = eval (physicalPoint g w₀ z) (rename Fin.castSucc Q) := by
  rw [eval_four,MvPolynomial.eval_eq',MvPolynomial.eval_eq',←hd]
  refine sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · rfl
  change _ ^ m 3 = _ ^ m 3
  rw [hs m hm,pow_zero,pow_zero]
end Iris71.Geo
end
end
