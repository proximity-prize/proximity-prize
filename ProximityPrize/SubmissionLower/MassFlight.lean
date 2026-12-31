import ProximityPrize.SubmissionLower.MassKinetics
import ProximityPrize.SubmissionLower.Ribbon7112
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
variable {G C M : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {z s : ℚ} {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop}
variable {F : Motion}

namespace Register
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {l₀ : Lens τ ι ν}
theorem poolTight (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (thin : l₀.Thin) (minY : l₀.coeff * 3 ≤ F.Y) (hc : l₀.Compatible F E)
    (hz : Lens.Invoices F pool id (fun P => (r P).N))
    (w : Entry → ℚ)
    (reb : l₀.PoolRebates F pool id (fun P => w (r P)))
    (ha : ∀ P ∈ pool, w (r P) ≠ 0 → P ≠ ⊥ ∧ w (r P) = l₀.bill E (b P) P ∧
      l₀.Screen F P ∧ F.f * w (r P) ≤ (r P).N) :
    l₀.PoolSource N C F rows pool (fun P => w (r P)) (fun P => (r P).t) (fun P => (r P).N) := by
  apply l₀.pool_source (M:=id) (ax:=b) thin minY ss.weights ss.scale hc ss.inside _ _ _ _ _ hz reb
  · intro P hp
    by_cases hw : w (r P) = 0
    · exact hw.ge
    obtain ⟨hn,he,_⟩ := ha P hp hw
    rw [he]
    exact l₀.nn ss.scale.large (reg.parent P hp hn)
  · intro P hp
    exact (Dual.val_nn _).trans (reg.time P hp)
  · intro P hp
    by_cases hw : w (r P) = 0
    · rw [hw,mul_zero]
      exact reg.samples P hp
    exact (ha P hp hw).2.2.2
  · exact fun _ _ _ _ _ _ h => h
  intro P hp hw
  obtain ⟨hn,he,hs,_⟩ := ha P hp hw
  exact ⟨reg.parent P hp hn,he,hs,(reg.start P hp hn).1⟩

end Register
end Iris71.Geo
end
end
namespace Iris71
namespace Motion
open Finset
structure PoolTimed (F : Motion) (cut : ℚ) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type} (I : Finset ι) (w t n : ι → ℚ) (z s c b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ w i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*w i ≤ n i
  layer : ∀ J, J = I → 0 < (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (z < L.level i → P.atClock (L.level i-z) s c b Q) ∧
      Alignment P mode U ∧
      F.PoolLayer ℕ cut U.r₁ U.r₂ J w t n (L.R i) (L.level i)

  sectionAt : ∀ {W a T : ℚ} {J : Finset ι}, SharpRate F cut W a T →
    J = I → W ≤ (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
      SectionAt ((if mode = 3 then 2 else 3)+1) (L.R i) (L.level i) (mean J w t) a T

end Motion
end Iris71
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
local instance poolBothInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

variable {z s c b Q : ℚ} {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {F : Motion}
theorem WindowSurvey.poolLeft (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : firstProjection.lens.PoolSource N C F tab I w t n) :
    F.PoolTimed (firstProjection.lens.cutoff F) 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_,h.sectioned
    ⟨orderS,alignS,rfl⟩ ss.box ss.massWitness⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.oppositeSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate.Corridor Iris71.Dual
open Iris71.Certificate (rat)
open scoped Classical
variable {G C M : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {pool : Finset (Ideal R)} {r : Ideal R → Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop}
variable {a : Certificate.Interval.Terms E}

theorem Register.poolPlane (reg : Register N C E i pool b r) (ss : WindowSurvey N G C E rows)
    (loc : Located N C rows fees l i j) (bill : Screening a pool r)
    (sh : firstProjection.lens.PoolRebates a.h pool id (fun P => (r P).h)) :
    a.h.PoolTimed (firstProjection.lens.cutoff a.h) 5 rows pool (fun P => (r P).h)
      (fun P => (r P).t) (fun P => (r P).N)
      (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo) := by
  have inv : Lens.Invoices a.h pool id (fun P => (r P).N) := by
    intro F hf hu hs hcost I hI hi
    rw [a.amount]
    rw [a.limits] at hcost
    exact bill.invoices F hf hu hs hcost I hI hi
  have hh := reg.poolTight ss (Lens.project_thin firstProjection) a.hm a.hc inv Entry.h sh (by
    intro P hp hw
    have hn : P ≠ ⊥ := by
      intro he
      apply hw
      rw [Entry.h,(reg.idle P hp he).1]
      rfl
    refine ⟨hn,?_,bill.projected P hp hw⟩
    unfold Entry.h at hw ⊢
    split_ifs at hw ⊢
    · exact reg.first P hp hn
    contradiction)
  exact ss.poolLeft loc.lower hh
end Iris71.Geo
end
namespace Iris71
open Finset

def block {ι : Type} (I : Finset ι) (w : ι → ℚ) (_ : Unit) := ∑ i ∈ I, w i
def clock {ι : Type} (I : Finset ι) (w t : ι → ℚ) (_ : Unit) := mean I w t

theorem block_mass {ι : Type} {I : Finset ι} {w t : ι → ℚ} {W z : ℚ}
    (h : 0 < (∑ i ∈ I, w i) → W ≤ (∑ i ∈ I, w i) → z ≤ mean I w t) :
    AtMass {()} (block I w) (clock I w t) W z := by
  intro J hJ hp hw
  have hn : J.Nonempty := by
    by_contra hh
    simp [not_nonempty_iff_eq_empty.mp hh] at hp
  have h' : J = {()} := Subset.antisymm hJ (singleton_subset_iff.mpr (by
    obtain ⟨j,hj⟩ := hn
    cases j
    exact hj))
  subst J
  simp only [sum_singleton,block] at hp hw
  simp only [mean,sum_singleton,block,clock]
  rw [mul_div_cancel_left₀ _ hp.ne']
  exact h hp hw

theorem AtMass.blocked {ι : Type} {I : Finset ι} {w t : ι → ℚ} {W z : ℚ}
    (h : AtMass I w t W z) : AtMass {()} (block I w) (clock I w t) W z :=
  block_mass (h I (Subset.refl _))
end Iris71
namespace Iris71.Certificate.Ribbon.Store
open Finset Iris71.Certificate.Tangent Iris71.Motion
section
variable {R P : ℕ → ℕ}
variable {a T : ℚ}
private theorem pool_section_mono {d : ℕ} {R v z z' a' T' : ℚ} (h : SectionAt d R v z a T)
    (hz : z ≤ z') (ha : a ≤ a') (hT : 0 < T) (ht : T ≤ T') :
    SectionAt d R v z' a' T' := by
  obtain ⟨L,h₀,h₁,hs⟩ := h
  refine ⟨L,h₀,h₁,?_⟩
  intro i hi
  rcases hs i hi with he|⟨x,y,hx,hx',hy,hl,hw⟩
  · exact Or.inl he
  refine Or.inr ⟨x,y,hx,hx',hy,hl,?_⟩
  have hr := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hw)
    (show 0 < T^2*x by positivity)
  have hx₀ := sub_nonneg.mpr hx'
  calc
    _ ≤ (max 0 (v-z-a*((1-(i:ℚ)/672)-x)))^2 := by gcongr
    _ ≤ T^2*x*(x-y) := hw
    _ ≤ _ := by gcongr

end
variable {R P : ℕ → ℕ}
section
variable {M mode : ℕ} {F : Motion} {cut z a T ρ v price₀ : ℚ} {m : Env}
variable {L : Layers (val M)} {ι : Type} {I J : Finset ι} {w t n : ι → ℚ}

theorem pool_traverse
    (h : F.PoolTimed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (rate : SharpRate F cut price₀ a T) (hJ : J = I) (hw : price₀ ≤ ∑ i ∈ J, w i)
    (hd : m.d = if mode = 3 then 2 else 3) (ht : mean J w t ≤ z) :
    Moving L (m.d+1) z a T := by
  apply moving_increase _ ht
  intro i hi hr
  obtain ⟨P,V,_,link,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hr
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ.subset hj)) hw (fun j hj => h.price j (hJ.subset hj))
  rw [hd]
  cases link with
  | base V _ => exact V.moving hr hc
  | left => exact P.moving hr hc
  | right V _ => exact V.moving hr hc

theorem pool_width_of_admits
    (h : F.PoolTimed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (rate : SharpRate F cut price₀ a T) (hJ : J = I) (hw : price₀ ≤ ∑ i ∈ J, w i)
    (hd : m.d = if mode = 3 then 2 else 3) (ht : mean J w t ≤ z)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s) (hq : 0 < m.v)
    (hr : 0 ≤ ρ) (ha : Admits m m.d z a T ρ v) : L.Width ρ v := by
  obtain ⟨g,⟨hx,hg,y,r,h₂,h₃,hp⟩,hb⟩ := ha
  have hx' := (val_pos hs).trans_le hx
  refine ⟨by linarith only [hx',val_nn T₀],?_⟩
  intro i hi hiR
  by_contra! hv
  obtain ⟨P,V,hp',link,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi (hr.trans_lt hiR)
  have hc' := hfix.moving rate (fun j hj => h.nonneg j (hJ.subset hj)) hw (fun j hj => h.price j (hJ.subset hj))
  have hg' := P.clock_cap (hp' (by linarith)) (val_pos hs) (val_pos hc) (val_mono hδ)
    (val_pos (by decide)) (rat_pos (by decide : 0 < 200) hq) le_rfl hr hiR hx
    (by linarith only [hv]) hg h₂ h₃
    (by exact le_trans (le_of_eq (by unfold Residual4.postBound; ring)) hp)
  let r₀ := max 0 (L.level i-mean J w t-a*(1-V.r₁))
  have hT := rate.scale
  have hb₀ : (r₀/T)^2 ≤ V.r₁^2-V.r₂ := by
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hT),mul_comm _ (T^2)]
    exact hc'
  obtain ⟨y₀,hy⟩ := lift_aligned (hr.trans_lt hiR) hiR.le hg'.le link hb₀ hd
  have hy' := hb hy V.bound (div_nonneg (le_max_left ..) hT.le)
  rw [mul_div_cancel₀ _ hT.ne'] at hy'
  linarith only [hy',ht,hv,show L.level i-mean J w t-a*(1-V.r₁) ≤ r₀ from le_max_right ..]
end

section
variable {M mode idx w₀ z₀ : ℕ} {F : Motion} {cut : ℚ} {m : Env} {C : DualRate}
variable {L : Layers (val M)} {ι : Type} {I : Finset ι} {w t n : ι → ℚ} {A : ℕ → ℕ}

theorem pool_pay {c : Cards}
    (h : F.PoolTimed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (hd : m.d = if mode = 3 then 2 else 3)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (hC : C.Valid F S cut) (ok : c.ok m M R P A = true)
    (hit : c.supports C z₀ w₀ idx = true) : AtMass {()} (block I w) (clock I w t) (val w₀) (val z₀) := by
  obtain ⟨y,cert,hz,charge⟩ := Cards.fits ok hit
  have rate := DualRate.check.sound sn hC charge
  apply block_mass
  intro hp hw
  by_contra! hz'
  have hn : m.d = 2 ∨ m.d = 3 := by rw [hd]; split <;> simp
  apply Card.bound hs hc hn hr hx cert (slice y.rays z₀ hz) (slice.bound y.rays z₀ hz)
    (amount.bound y.rays z₀ hz Ray.a) (amount.bound y.rays z₀ hz Ray.T)
    rate.scale (pool_traverse h rate rfl hw hd hz'.le)
  · intro k hk hr₀
    rw [hd]
    exact pool_section_mono (h.sectionAt rate rfl hw k hk hr₀) hz'.le le_rfl rate.scale le_rfl
  intro hq i hi v hh
  exact L.density_le (pool_width_of_admits h rate rfl hw hd hz'.le hs hc hδ hq (strip_nonneg _ _) hh)
end
end Iris71.Certificate.Ribbon.Store
