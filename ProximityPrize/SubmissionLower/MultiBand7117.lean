import ProximityPrize.SubmissionLower.ReserveLocate
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

namespace Iris71.Certificate.Ribbon.Store
open Tangent Motion Finset Iris71.Certificate.Corridor
variable {M gap : ℕ} {L : Layers (val M)} {fees : List (ℕ × ℕ)}

structure MultiBand where
  bands : List Band

def MultiBand.Covers (b : MultiBand) (L : Layers (val M)) :=
  ∀ D ∈ b.bands, D.Covers L

def MultiBand.valid (b : MultiBand) (M gap : ℕ) (fees : List (ℕ × ℕ)) :=
  b.bands.all fun D =>
    decide (D.first = 0 ∧ D.last = N ∧ D.mass = M) ||
    fees.any fun x => decide (D.first = 8*x.1 ∧ D.last = N ∧ x.1 ≤ 1024 ∧
      1024*D.mass+x.1*(gap+215100)+1024*x.2 ≤ 1024*M)

theorem MultiBand.full (L : Layers (val M)) : (Band.mk 0 N M).Covers L := by
  have ht := L.integrate_density (val_nn M) nn
  simp only [Band.Covers,segment,Finset.range_zero,Finset.sum_empty,sub_zero]
  exact ht

theorem MultiBand.ofSingle {D : Band} (h : D.Covers L) :
    (MultiBand.mk [⟨0,N,M⟩,D]).Covers L := by
  intro B hB
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl|rfl
  · exact full L
  exact h

theorem MultiBand.ofRefusal {b : MultiBand}
    (h : ¬ Ticketed L (fun k f => (k,f) ∈ fees) gap) (ok : b.valid M gap fees = true) :
    b.Covers L := by
  intro D hd
  have hv := List.all_eq_true.mp ok D hd
  rcases D with ⟨i,j,m⟩
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hv
  rcases hv with ⟨rfl,rfl,rfl⟩|⟨⟨k,f⟩,hf,rfl,rfl,hk,hb⟩
  · exact full L
  exact Band.fromRefusal hk (fun a => h ⟨k,f,hf,a⟩) hb

structure MultiTable where
  rows : List (Card × ℕ)

def MultiTable.validOn (c : MultiTable) (b : MultiBand) (m : Env) (R P A : ℕ → ℕ) :=
  c.rows.all fun row =>
    match b.bands[row.2]? with
    | some d => row.1.validOn d m R P A
    | none => false

def MultiTable.supports (c : MultiTable) (C : DualRate) (z w i : ℕ) :=
  match c.rows[i]? with
  | some row => row.1.charge C z w
  | none => false

variable {R P A : ℕ → ℕ} {c : MultiTable} {b : MultiBand} {m : Env} {idx z w : ℕ} {C : DualRate}
theorem MultiTable.fits (mass : b.Covers L) (ok : c.validOn b m R P A = true)
    (hit : c.supports C z w idx = true) :
    ∃ D : Band, D.Covers L ∧ ∃ y : Card, y.validOn D m R P A = true ∧
      z ≤ (y.rays true).z ∧ C.check S w (amount y.rays z Ray.a) (amount y.rays z Ray.T) = true := by
  unfold MultiTable.supports at hit
  split at hit
  · rename_i e he
    have h := List.all_eq_true.mp ok e (List.mem_of_getElem? he)
    simp only [Card.charge,Bool.and_eq_true,decide_eq_true_eq] at hit
    split at h
    · rename_i d hd
      exact ⟨d,mass d (List.mem_of_getElem? hd),e.1,h,hit⟩
    contradiction
  contradiction
end Iris71.Certificate.Ribbon.Store

namespace Iris71.Certificate.Ribbon.Store
open Tangent Motion Finset
variable {R P : ℕ → ℕ}
variable {a T z : ℚ}
private theorem section_raise {d : ℕ} {R v z z' a' T' : ℚ} (h : SectionAt d R v z a T)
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

section
variable {M mode idx w₀ z₀ : ℕ} {F : Motion} {cut : ℚ} {m : Env} {C : DualRate}
variable {L : Layers (val M)} {ι : Type} {I : Finset ι} {w t n : ι → ℚ} {A : ℕ → ℕ}

theorem MultiTable.pay {c : MultiTable} {s : MultiBand}
    (h : F.Timed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (hd : m.d = if mode = 3 then 2 else 3)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (hC : C.Valid F S cut) (mass : s.Covers L)
    (ok : c.validOn s m R P A = true)
    (hit : c.supports C z₀ w₀ idx = true) : AtMass I w t (val w₀) (val z₀) := by
  obtain ⟨D,covering,y,cert,hz,charge⟩ := MultiTable.fits mass ok hit
  have rate := DualRate.check.sound sn hC charge
  intro J hJ hp hw
  by_contra! hz'
  have hn : m.d = 2 ∨ m.d = 3 := by rw [hd]; split <;> simp
  apply Card.boundOn hs hc hn hr hx covering cert (slice y.rays z₀ hz) (slice.bound y.rays z₀ hz)
    (amount.bound y.rays z₀ hz Ray.a) (amount.bound y.rays z₀ hz Ray.T)
    rate.scale (traverse h rate hJ hw hd hz'.le)
  · intro k hk hr₀
    rw [hd]
    exact section_raise (h.sectionAt rate hJ hw k hk hr₀) hz'.le le_rfl rate.scale le_rfl
  intro hq i hi v hh
  exact L.density_le (width_of_admits h rate hJ hw hd hz'.le hs hc hδ hq (strip_nonneg _ _) hh)

theorem MultiTable.poolPay {c : MultiTable} {s : MultiBand}
    (h : F.PoolTimed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (hd : m.d = if mode = 3 then 2 else 3)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (hC : C.Valid F S cut) (mass : s.Covers L)
    (ok : c.validOn s m R P A = true)
    (hit : c.supports C z₀ w₀ idx = true) : AtMass {()} (block I w) (clock I w t) (val w₀) (val z₀) := by
  obtain ⟨D,covering,y,cert,hz,charge⟩ := MultiTable.fits mass ok hit
  have rate := DualRate.check.sound sn hC charge
  apply block_mass
  intro hp hw
  by_contra! hz'
  have hn : m.d = 2 ∨ m.d = 3 := by rw [hd]; split <;> simp
  apply Card.boundOn hs hc hn hr hx covering cert (slice y.rays z₀ hz) (slice.bound y.rays z₀ hz)
    (amount.bound y.rays z₀ hz Ray.a) (amount.bound y.rays z₀ hz Ray.T)
    rate.scale (pool_traverse h rate rfl hw hd hz'.le)
  · intro k hk hr₀
    rw [hd]
    exact section_raise (h.sectionAt rate rfl hw k hk hr₀) hz'.le le_rfl rate.scale le_rfl
  intro hq i hi v hh
  exact L.density_le (pool_width_of_admits h rate rfl hw hd hz'.le hs hc hδ hq (strip_nonneg _ _) hh)
end
end Iris71.Certificate.Ribbon.Store
