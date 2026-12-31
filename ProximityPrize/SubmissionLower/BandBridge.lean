import ProximityPrize.SubmissionLower.MassFlight
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000
namespace Iris71.Certificate.Ribbon.Store
open Tangent Motion Finset
variable {R P : ℕ → ℕ}

structure Band where
  first : ℕ
  last : ℕ
  mass : ℕ

def Band.Covers (b : Band) {m : ℚ} (L : Layers m) :=
  (N:ℚ) * val b.mass ≤ segment b.first b.last (L.density N)

theorem Band.split {M j u : ℕ} (L : Layers (val M)) (hu : u ≤ M) :
    (Band.mk 0 j u).Covers L ∨ (Band.mk j N (M-u)).Covers L := by
  have h := L.integrate_density (val_nn M) nn
  have h' : val (M-u)+val u=val M := by rw [←val_add,Nat.sub_add_cancel hu]
  simp only [Band.Covers,segment,Finset.range_zero,Finset.sum_empty]
  by_cases hb : (N:ℚ)*val u ≤ ∑ i ∈ range j, L.density N i
  · exact .inl (by simpa using hb)
  exact .inr (by linarith only [h,hb,congrArg (fun x : ℚ => (N:ℚ)*x) h'])

variable {D : Band}

def Card.rangeCost (D : Band) (c : Card) (R P A : ℕ → ℕ) (b : Bool) : ℕ :=
  let bill := (c.fans b).bill (c.rays b) R P
  diff A D.first c.o + bill c.o c.l + bill c.h c.e + diff A c.e c.f + bill c.f D.last


def Card.validOn (D : Band) (c : Card) (m : Env) (R P A : ℕ → ℕ) : Bool :=
  let cost := Rapid.flow m c.rays c.h c.l c.tape
  decide (D.first ≤ c.o ∧ c.o ≤ c.l ∧ c.l ≤ c.h ∧ c.h ≤ c.e ∧ c.e ≤ c.f ∧ c.f ≤ D.last ∧ D.last ≤ N ∧
    (0 < m.v ∨ c.l=c.h) ∧ (c.fans false).sliced = (c.fans true).sliced) &&
    forBoth (fun b => (c.fans b).audit (m.d+1) (c.rays b) P) &&
    cost.accept && decide (2*c.rangeCost D R P A false+cost.left < 2*N*D.mass ∧
      2*c.rangeCost D R P A true+cost.right < 2*N*D.mass)


theorem Card.boundOn {m : Env} {M : ℕ} {z a T : ℚ}
    {L : Layers (val M)} {c : Card} {A : ℕ → ℕ}
    (hs : 0 < m.s) (hd : 0 < m.δ) (hn : m.d=2 ∨ m.d=3)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (hD : D.Covers L) (ok : c.validOn D m R P A = true)
    (t : Blend) (hz : z ≤ t.side (front c.rays)) (ha : a ≤ t.side (price c.rays))
    (ht : T ≤ t.side (speed c.rays)) (hT : 0 < T)
    (H : Moving L (m.d+1) z a T)
    (sections : ∀ k < L.n, 0 < L.R k → SectionAt (m.d+1) (L.R k) (L.level k) z a T)
    (hi : 0 < m.v → ∀ i < N, ∀ w, Admits m m.d z a T (rank i) w → L.density N i ≤ w) : False := by
  simp only [validOn,Rapid.flow_eq,Bool.and_eq_true,forBoth_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hlo,ho,hl,hh,he,hf,hN,hv,joint⟩,hok⟩,hc⟩,hA,hB⟩ := ok
  let J := cascade m c.rays c.h c.l c.tape
  have hj : 2*segment c.l c.h (L.density N) ≤ J.cost t := by
    rcases hv with hv|hv
    · exact cascade.sound hs hd hv hn hc t hz ha ht (L.density N) (hi hv)
    rw [hv]
    have hu := t.mono (val_nn J.left) (val_nn J.right)
    rw [t.const] at hu
    simpa only [segment,sub_self,mul_zero,Output.cost] using hu
  have hdim : GoodDim (m.d+1) := by unfold GoodDim;omega
  have h₁ := hx.segment hlo (by omega)
  have h₂ := moving_free hdim hT H t hz ha ht hr sections joint hok ho (by omega)
  have h₃ := moving_free hdim hT H t hz ha ht hr sections joint hok hh (by omega)
  have h₄ := hx.segment he (hf.trans hN)
  have h₅ := moving_free hdim hT H t hz ha ht hr sections joint hok hf hN
  have hw : t.atQ (2*val (c.rangeCost D R P A false)+val J.left)
      (2*val (c.rangeCost D R P A true)+val J.right) < 2*(N:ℚ)*val D.mass :=
    Blend_strict t (bill_bound hA) (bill_bound hB)
  unfold Band.Covers at hD
  change _ ≤ val (diff A D.first c.o) at h₁
  change _ ≤ val (diff A c.e c.f) at h₄
  simp only [Output.cost,segment,Finset.range_zero,Finset.sum_empty,rangeCost,
    val_add,Blend.side,Blend.atQ] at h₁ h₂ h₃ h₄ h₅ hj hw hD
  linarith only [h₁,h₂,h₃,h₄,h₅,hj,hw,hD]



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

def Cards.validOn (D : Band) (c : Cards) (m : Env) (R P A : ℕ → ℕ) :=
  List.all c (fun y => y.validOn D m R P A)


theorem Cards.fitsOn {c : Cards} {m : Env} {i z w : ℕ} {C : DualRate} {A : ℕ → ℕ}
    (hc : c.validOn D m R P A = true) (h : c.supports C z w i = true) :
    ∃ y : Card, y.validOn D m R P A = true ∧ z ≤ (y.rays true).z ∧
      C.check S w (amount y.rays z Ray.a) (amount y.rays z Ray.T) = true := by
  unfold Cards.supports at h
  split at h
  · rename_i y hy
    simp only [Card.charge,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨y,List.all_eq_true.mp hc _ (List.mem_of_getElem? hy),h⟩
  contradiction


end Iris71.Certificate.Ribbon.Store
namespace Iris71.Certificate.Ribbon.Store
open Tangent Motion Finset
variable {M : ℕ} {L : Layers (val M)}

theorem Band.mono {a b : Band}
    (hf : a.first = b.first) (hl : a.last = b.last) (hm : a.mass ≤ b.mass)
    (h : b.Covers L) : a.Covers L := by
  unfold Band.Covers
  rw [hf,hl]
  exact (mul_le_mul_of_nonneg_left (val_mono hm) (by positivity)).trans h

structure Slice where
  lo : ℕ
  hi : ℕ

def Slice.Covers (s : Slice) {M : ℕ} (L : Layers (val M)) :=
  (s.lo = 0 ∨ (Band.mk 0 768 s.lo).Covers L) ∧
  (M ≤ s.hi ∨ (Band.mk 768 N (M-s.hi)).Covers L)

theorem Slice.full (M : ℕ) (L : Layers (val M)) : (Slice.mk 0 M).Covers L :=
  ⟨.inl rfl, .inl le_rfl⟩

variable {s : Slice}

theorem Slice.splitAt (covered : s.Covers L) {u : ℕ} (hu : u ≤ M) :
    (Slice.mk s.lo u).Covers L ∨ (Slice.mk u s.hi).Covers L := by
  rcases Band.split (j:=768) L hu with a | b
  · exact .inr ⟨.inr a,covered.2⟩
  · exact .inl ⟨covered.1,.inr b⟩

structure BandTable where
  full : Cards
  pref : List (Card × ℕ)
  suff : List (Card × ℕ)

def BandTable.validOn (c : BandTable) (m : Env) (M : ℕ) (R P A : ℕ → ℕ) :=
  c.full.validOn ⟨0,N,M⟩ m R P A &&
  c.pref.all (fun e => e.1.validOn ⟨0,768,e.2⟩ m R P A) &&
  c.suff.all (fun e => e.1.validOn ⟨768,N,e.2⟩ m R P A)

def BandTable.pick (d : List (Card × ℕ)) (v : ℕ) (C : DualRate) (z w i : ℕ) :=
  match d[i]? with
  | some e => decide (0 < e.2 ∧ e.2 ≤ v) && e.1.charge C z w
  | none => false

def BandTable.supports (c : BandTable) (s : Slice) (M : ℕ) (C : DualRate) (z w idx : ℕ) :=
  if idx%3 = 0 then c.full.supports C z w (idx/3)
  else if idx%3 = 1 then pick c.pref s.lo C z w (idx/3)
  else pick c.suff (M-s.hi) C z w (idx/3)

variable {c : BandTable} {m : Env} {idx z w : ℕ} {C : DualRate} {R P A : ℕ → ℕ}

theorem BandTable.fits (mass : s.Covers L) (ok : c.validOn m M R P A = true)
    (hit : c.supports s M C z w idx = true) :
    ∃ D : Band, D.Covers L ∧ ∃ y : Card, y.validOn D m R P A = true ∧
      z ≤ (y.rays true).z ∧ C.check S w (amount y.rays z Ray.a) (amount y.rays z Ray.T) = true := by
  simp only [BandTable.validOn, Bool.and_eq_true] at ok
  unfold BandTable.supports at hit
  split at hit
  · refine ⟨⟨0,N,M⟩,?_,Cards.fitsOn ok.1.1 hit⟩
    have ht := L.integrate_density (val_nn M) nn
    simp only [Band.Covers,segment,Finset.range_zero,Finset.sum_empty,sub_zero]
    exact ht
  split at hit
  · unfold BandTable.pick at hit
    split at hit
    · rename_i e he
      simp only [Card.charge,Bool.and_eq_true,decide_eq_true_eq] at hit
      refine ⟨⟨0,768,e.2⟩,?_,e.1,List.all_eq_true.mp ok.1.2 _ (List.mem_of_getElem? he),hit.2⟩
      exact Band.mono (b:=⟨0,768,s.lo⟩) rfl rfl hit.1.2 (mass.1.resolve_left (Nat.ne_of_gt (hit.1.1.trans_le hit.1.2)))
    contradiction
  unfold BandTable.pick at hit
  split at hit
  · rename_i e he
    simp only [Card.charge,Bool.and_eq_true,decide_eq_true_eq] at hit
    refine ⟨⟨768,N,e.2⟩,?_,e.1,List.all_eq_true.mp ok.2 _ (List.mem_of_getElem? he),hit.2⟩
    exact Band.mono (b:=⟨768,N,M-s.hi⟩) rfl rfl hit.1.2 (mass.2.resolve_left (by have := hit.1; omega))
  contradiction
end Iris71.Certificate.Ribbon.Store

namespace Iris71.Certificate.Ribbon.Store
open Tangent Motion Finset
variable {R P : ℕ → ℕ}
section
variable {M mode idx w₀ z₀ : ℕ} {F : Motion} {cut : ℚ} {m : Env} {C : DualRate}
variable {L : Layers (val M)} {ι : Type} {I : Finset ι} {w t n : ι → ℚ} {A : ℕ → ℕ}

theorem BandTable.pay {c : BandTable} {s : Slice}
    (h : F.Timed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (hd : m.d = if mode = 3 then 2 else 3)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (hC : C.Valid F S cut) (mass : s.Covers L)
    (ok : c.validOn m M R P A = true)
    (hit : c.supports s M C z₀ w₀ idx = true) : AtMass I w t (val w₀) (val z₀) := by
  obtain ⟨D,covering,y,cert,hz,charge⟩ := BandTable.fits mass ok hit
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

theorem BandTable.poolPay {c : BandTable} {s : Slice}
    (h : F.PoolTimed cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
    (hd : m.d = if mode = 3 then 2 else 3)
    (hs : 0 < m.s) (hc : 0 < m.δ) (hδ : m.δ ≤ m.s)
    (hr : Roots N S (m.d+1) R P) (hx : PayTable L N S A)
    (hC : C.Valid F S cut) (mass : s.Covers L)
    (ok : c.validOn m M R P A = true)
    (hit : c.supports s M C z₀ w₀ idx = true) : AtMass {()} (block I w) (clock I w t) (val w₀) (val z₀) := by
  obtain ⟨D,covering,y,cert,hz,charge⟩ := BandTable.fits mass ok hit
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
