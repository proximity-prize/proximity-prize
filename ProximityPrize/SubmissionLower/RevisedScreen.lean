import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.Sky057
import ProximityPrize.SubmissionLower.RevisedBoundary
import ProximityPrize.SubmissionLower.Quoin7101

section PackRevisedCut
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable {N : Net Ω (Fin 5)} {J P : Ideal R} {G C : ℕ} {z : ℚ}
variable {g : Decoders} {w : K} {Γ : Finset K} {cut : K → Ideal R}

def atDim (z : ℚ) : ℕ → ℚ
  | 1 => value 45000
  | 2 => value 215000
  | 3 => value 900000
  | 4 => z
  | _ => 0
structure Pick (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ) (J : Ideal R) : Prop where
  prime : J.IsPrime
  proper : dim J < 5
  small : age N C J ≤ atDim z (dim J)
  pure : ∀ P : Ideal R, P.IsPrime → P < J → dim P < 5 → atDim z (dim P) < age N C P
structure Assignment (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ)
    (g : Decoders) (w : K) (Γ : Finset K) (cut : K → Ideal R) : Prop where
  has : ∀ v ∈ Γ, Pick N C z (cut v)
  onMark : ∀ v ∈ Γ, cut v ≤ stamp g w v

theorem chooseCut (C : ℕ) (z : ℚ) (hz : ∀ v ∈ Γ, N.top (stamp g w v) = 0) :
    ∃ cut, Assignment N C z g w Γ cut := by
  have there (v) (h : v ∈ Γ) : ∃ J, Pick N C z J ∧ J ≤ stamp g w v := by
    let U := (Finset.range 5).filter fun d =>
      ∃ J : Ideal R, J.IsPrime ∧ J ≤ stamp g w v ∧ dim J = d ∧ age N C J ≤ atDim z d
    have h₀ : 0 ∈ U := by
      refine mem_filter.mpr ⟨mem_range.mpr (by decide),_,stamp_prime ..,le_rfl,stamp_dim ..,?_⟩
      simp [age,hz v h,atDim]
    have hh : U.Nonempty := ⟨_,h₀⟩
    obtain ⟨hd,J,hj,hle,he,ht⟩ := mem_filter.mp (max'_mem U hh)
    refine ⟨J,⟨hj,he.trans_lt (mem_range.mp hd),by rw [he];exact ht,?_⟩,hle⟩
    intro P hp hl hu
    by_contra! hg
    have hm : dim P ∈ U := mem_filter.mpr ⟨mem_range.mpr hu,P,hp,hl.le.trans hle,rfl,hg⟩
    have hs := dim_strict hp hl hj.ne_top
    exact hs.not_ge ((le_max' _ _ hm).trans he.symm.le)
  choose! u hu hv using there
  exact ⟨u,hu,hv⟩

theorem Pick.antichain (q : Pick N C z J) (r : Pick N C z P) (h : J ≤ P) : J = P := by
  by_contra h₀
  exact q.small.not_gt (r.pure J q.prime (lt_of_le_of_ne h h₀) q.proper)

theorem Pick.over (h : Pick N C z J) (d : ℕ) (hd : d < 5) : Over N C J d (atDim z d) := by
  intro P hp hj he
  exact he ▸ (h.pure P hp hj (he ▸ hd)).le

theorem Pick.divisor {E : ℚ} (p : Pick N C z J) (s : ScaleEq G C E) (hd : dim J = 4) :
    DivisorBox.Early N (z*Atlas71.Physical.factor C) J := by
  have h := p.small
  rw [hd] at h
  exact ⟨p.prime,hd,(div_le_iff₀ s.fac).mp h⟩

def divisors (Γ : Finset K) (cut : K → Ideal R) := Γ.filter fun v => dim (cut v) = 4

theorem Assignment.divisors {E : ℚ} (h : Assignment N C z g w Γ cut)
    (s : ScaleEq G C E) :
    ∀ P ∈ (Section.divisors Γ cut).image cut, DivisorBox.Early N (z*Atlas71.Physical.factor C) P := by
  intro P hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨hs,hd⟩ := mem_filter.mp hv
  exact (h.has v hs).divisor s hd

theorem Assignment.product {A : Finset (Ideal R)} {φ : Ideal R → R} {Δ : Finset K}
    (h : Assignment N C z g w Γ cut) (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A)
    (hr : DivisorBox.Roots A φ) :
    ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) (∏ P ∈ A, φ P) = 0 := by
  intro v hv
  apply h.onMark v (hs hv)
  rw [hr.span _ (hc v hv)]
  exact Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ (hc v hv))
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedCut

section PackRevisedOwners
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {J P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {i₁ j₁ : Bin} {I₀ : Finset (Ideal R)}
def closeTime (i : Bin) (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) :=
  if P = ⊥ then value i.stop else max (value 215000) (age N C P)
def gateTime (j : Bin) := value (j.gap+215100)
theorem Pick.clear (q : Pick N C (gateTime j₁) J) :
    Over N C J 4 (value 215000+value j₁.gap) := by
  refine fun M hm hl hd => le_trans ?_ (q.over 4 (by decide) M hm hl hd)
  norm_num [atDim,gateTime,value,rat]
  linarith

def mine (I : Finset (Ideal R)) (owner : Ideal R → Ideal R) (P : Ideal R) := I.filter fun J => owner J = P
structure Chosen (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (J P : Ideal R) : Prop where
  cover : P ≤ J
  real : P ≠ ⊥ → P.IsPrime ∧ dim P = 3 ∧ age N C P ≤ (value i₁.stop)
  least : ∀ M : Ideal R, M.IsPrime → dim M = 3 → M ≤ J → (if P = ⊥ then (value i₁.stop) else age N C P) ≤ age N C M
theorem findOwner (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (J : Ideal R) :
    ∃ P, Chosen N C i₁ J P := by
  by_cases h : ∃ j, ∃ P : Ideal R, P.IsPrime ∧ dim P = 3 ∧ P ≤ J ∧
      age N C P ≤ (value i₁.stop) ∧ j = N.top P
  · obtain ⟨P,hp,hd,hj,ht,he⟩ := Nat.find_spec h
    refine ⟨P,hj,fun _ => ⟨hp,hd,ht⟩,?_⟩
    intro M hm hm' hl
    have hn : P ≠ ⊥ := by intro hb;rw [hb,dim_zero_ideal,Fintype.card_fin] at hd;omega
    rw [ite_eq_right hn]
    rcases le_total (value i₁.stop) (age N C M) with ha|ha
    · exact ht.trans ha
    have hh : N.top P ≤ N.top M := he.symm.trans_le (Nat.find_min' h ⟨M,hm,hm',hl,ha,rfl⟩)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by unfold Atlas71.Physical.factor;positivity)
  refine ⟨⊥,bot_le,fun he => (he rfl).elim,?_⟩
  intro M hm hd hl
  rw [ite_eq_left rfl]
  exact le_of_not_ge fun ht => h ⟨_,M,hm,hd,hl,ht,rfl⟩
def seating (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (J : Ideal R) := (findOwner N C i₁ J).choose
theorem seated (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (J : Ideal R) :
    Chosen N C i₁ J (seating N C i₁ J) := (findOwner N C i₁ J).choose_spec
theorem Chosen.high (hc : value 900000 < value i₁.stop) (h : Chosen N C i₁ J P) : closeTime i₁ N C P ≤ (value i₁.stop) := by
  unfold closeTime;split
  · exact le_rfl
  next hn => exact max_le ((show value 215000 < value 900000 by norm_num [value,rat]).trans hc).le (h.real hn).2.2
theorem Chosen.high3 (h : Chosen N C i₁ J P) (q : Pick N C (gateTime j₁) J) (hd : dim J = 3) :
    closeTime i₁ N C P ≤ (value 900000) := by
  have ht := q.small
  rw [hd] at ht
  have hm : (if P = ⊥ then (value i₁.stop) else age N C P) ≤ (value 900000) :=
    (h.least J q.prime hd le_rfl).trans ht
  unfold closeTime
  split <;> rename_i he
  · rwa [ite_eq_left he] at hm
  rw [ite_eq_right he] at hm
  exact max_le (show value 215000 < value 900000 by norm_num [value,rat]).le hm
theorem Chosen.low (hc : value 900000 < value i₁.stop) (h : Chosen N C i₁ J P) (q : Pick N C (gateTime j₁) J) (hd : dim J ≤ 2) :
    (value 900000) < closeTime i₁ N C P := by
  unfold closeTime;split
  · exact hc
  next hn =>
    obtain ⟨hp,he,_⟩ := h.real hn
    have hl : P < J := lt_of_le_of_ne h.cover (by rintro rfl;omega)
    have ht := q.pure P hp hl (by omega)
    rw [he] at ht
    exact lt_of_lt_of_le ht (le_max_right _ _)
theorem Chosen.early (h : Chosen N C i₁ J P) (q : Pick N C (gateTime j₁) J) (hn : P ≠ ⊥) :
    Early N C P (value 215000) (value j₁.gap) (closeTime i₁ N C P) := by
  refine ⟨by rw [closeTime,ite_eq_right hn];exact le_max_right _ _,?_⟩
  intro M hm hl hd
  exact q.clear M hm (hl.trans_le h.cover) hd
theorem Pick.later {τ : ℚ} (q : Pick N C (gateTime j₁) J) (hd : 1 ≤ dim J) (hu : dim J ≤ 2)
    (hs : Over N C J 3 τ) : Later N C J (rankKid J) (value 215000) (value j₁.gap) (value 170000) (τ-(value 215000)) := by
  refine ⟨?_,q.clear,by rw [add_sub_cancel];exact hs,(q.over 2 (by decide))⟩
  have h := q.small
  unfold rankKid
  interval_cases he : dim J
  · change age N C J ≤ value 45000 at h
    have hh : value 45000 = baseTime (value 215000) (value 170000) (1-1) := by
      norm_num [baseTime,value,rat]
    rwa [← hh]
  exact h
theorem Chosen.later (h : Chosen N C i₁ J P) (q : Pick N C (gateTime j₁) J) (hd : 1 ≤ dim J) (hu : dim J ≤ 2) :
    Later N C J (rankKid J) (value 215000) (value j₁.gap) (value 170000) (closeTime i₁ N C P-(value 215000)) := by
  apply q.later hd hu
  intro M hm hl he
  have hh := h.least M hm he hl.le
  unfold closeTime;split <;> rename_i hn
  · rwa [ite_eq_left hn] at hh
  rw [ite_eq_right hn] at hh
  exact max_le ((show value 215000 < value 900000 by norm_num [value,rat]).le.trans (q.over 3 (by decide) M hm hl he)) hh
def fiber (Δ : Finset K) (cut : K → Ideal R) (J : Ideal R) :=
  Δ.filter fun z => cut z = J
theorem fiber_mem {v : K} : v ∈ fiber Δ cut J ↔ v ∈ Δ ∧ cut v = J := mem_filter
theorem fiber_sum (Δ : Finset K) (cut : K → Ideal R) (hh : ∀ v ∈ Δ, cut v ∈ I₀) :
    (∑ J ∈ I₀, ((fiber Δ cut J).card:ℚ)) = Δ.card := by
  have h := sum_fiberwise_of_maps_to hh (fun _ => (1:ℚ))
  simpa [fiber] using h
theorem fiber_disjoint (Δ : Finset K) (cut : K → Ideal R) (I₀ : Finset (Ideal R)) :
    Set.PairwiseDisjoint (I₀:Set (Ideal R)) (fiber Δ cut) := by
  intro i _ j _ h
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    h ((fiber_mem.mp h₁).2.symm.trans (fiber_mem.mp h₂).2)
theorem Assignment.fiber_on (q : Assignment N C (gateTime j₁) g w₀ Γ cut) (hs : Δ ⊆ Γ) :
    On g w₀ J (fiber Δ cut J) := by
  intro z hz f hf
  obtain ⟨h,he⟩ := fiber_mem.mp hz
  rw [← he] at hf
  exact q.onMark z (hs h) hf
def home (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (cut : K → Ideal R) := seating N C i₁ ∘ cut
def sponsors (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (Δ : Finset K) (cut : K → Ideal R) :=
  insert ⊥ (Δ.image (home N C i₁ cut))
def kids (Δ : Finset K) (cut : K → Ideal R) := (Δ.image cut).filter fun J => dim J ≤ 2
def Usable (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (J : Ideal R) : Prop :=
  1 ≤ dim J ∧ dim J ≤ 3 ∧
  (dim J ≤ 2 → Child J (rankKid J)) ∧
  (seating N C i₁ J ≠ ⊥ → Parent (seating N C i₁ J) (isAxis (seating N C i₁ J)))
structure Regular (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (j₁ : Bin)
    (g : Decoders) (w₀ : K) (Γ Δ : Finset K) (cut : K → Ideal R) : Prop
    extends Assignment N C (gateTime j₁) g w₀ Γ cut where
  time : value 900000 < value i₁.stop
  sub : Δ ⊆ Γ
  ok : ∀ z ∈ Δ, Usable N C i₁ (cut z)
namespace Regular
variable (q : Regular N C i₁ j₁ g w₀ Γ Δ cut)
include q
theorem kid (h : J ∈ kids Δ cut) :
    Pick N C (gateTime j₁) J ∧ 1 ≤ dim J ∧ dim J ≤ 2 ∧ Child J (rankKid J) := by
  obtain ⟨hi,hd⟩ := mem_filter.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact ⟨q.has v (q.sub hv),(q.ok v hv).1,hd,(q.ok v hv).2.2.1 hd⟩
theorem sponsor (hp : P ∈ sponsors N C i₁ Δ cut) (hn : P ≠ ⊥) :
    Parent P (isAxis P) ∧ Early N C P (value 215000) (value j₁.gap) (closeTime i₁ N C P) ∧
      closeTime i₁ N C P ≤ (value i₁.stop) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_insert.mp hp).resolve_left hn)
  have h := seated N C i₁ (cut v)
  exact ⟨(q.ok v hv).2.2.2 hn,h.early (q.has v (q.sub hv)) hn,h.high q.time⟩
theorem sponsors_on : On g w₀ P (fiber Δ (home N C i₁ cut) P) := by
  intro z hz F hf
  obtain ⟨hv,he⟩ := fiber_mem.mp hz
  rw [←he] at hf
  exact q.onMark z (q.sub hv) ((seated N C i₁ (cut z)).cover hf)
theorem cover (ht : (value 900000) < closeTime i₁ N C P) :
    ((fiber Δ (home N C i₁ cut) P).card:ℚ) ≤
      ∑ i ∈ mine (kids Δ cut) (seating N C i₁) P, ((fiber Δ cut i).card:ℚ) := by
  let I := mine (kids Δ cut) (seating N C i₁) P
  have hs : fiber Δ (home N C i₁ cut) P ⊆ I.biUnion (fiber Δ cut) := by
    intro v hv
    obtain ⟨h,he⟩ := fiber_mem.mp hv
    have hh := (q.ok v h).2.1
    have hl : dim (cut v) ≤ 2 := by
      by_contra! hn
      rw [← he] at ht
      exact ht.not_ge ((seated N C i₁ (cut v)).high3 (q.has v (q.sub h)) (by omega))
    exact mem_biUnion.mpr ⟨cut v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem cut h,hl⟩,he⟩,
      fiber_mem.mpr ⟨h,rfl⟩⟩
  have h := card_le_card hs
  rw [card_biUnion (fiber_disjoint Δ cut I)] at h
  exact_mod_cast h
end Regular
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedOwners

section PackRevisedRegister
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M : ℕ} {E : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}
namespace Regular
variable (q : Regular N C i j g w Γ Δ cut)
include q

def children : Auction.Children N C i j where
  nodes := kids Δ cut
  dim := rankKid
  hours := fun a => closeTime i N C (seating N C i a) - value 215000
  separate := fun a ha b hb => (q.kid ha).1.antichain (q.kid hb).1
  valid := fun _ ha => (q.kid ha).2.2.2
  later := by
    intro a ha
    obtain ⟨h,h₁,h₂,_⟩ := q.kid ha
    exact (seated N C i a).later h h₁ h₂
  nonneg := by
    intro a ha
    obtain ⟨h,_,h₂,_⟩ := q.kid ha
    have ht := (seated N C i a).low q.time h h₂
    exact sub_nonneg.mpr ((show value 215000 ≤ value 900000 by norm_num [value,rat]).trans ht.le)
  stop := by
    intro a _
    have hc : 215000 ≤ i.stop := by
      have ht := q.time
      norm_num [value,rat] at ht
      by_contra! hh
      have hm : (i.stop:ℚ) < 215000 := by exact_mod_cast hh
      linarith
    refine (sub_le_sub ((seated N C i a).high q.time) le_rfl).trans ?_
    unfold value rat
    rw [Nat.cast_sub hc,sub_div]

theorem node_paid (E : ℚ) :
    (∑ a ∈ kids Δ cut, firstProjection.payment E (value 170000)
      (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)) =
      q.children.due firstProjection E := rfl

theorem count_bags :
    (∑ a ∈ sponsors N C i Δ cut, ((fiber Δ (home N C i cut) a).card:ℚ)) = Δ.card := by
  exact fiber_sum _ _ fun _ hv => mem_insert_of_mem (mem_image_of_mem _ hv)
end Regular
end Iris71.Certificate.Corridor.Section
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {g : Decoders} {w : K} {t : Finset K} {h m : ℕ}
variable {N : Net Ω (Fin 5)} {rows : Layers (Dual.val (panel h m).mass)} {i j : Bin}
theorem audit_panel (h m : ℕ) (hl : 1004 ≤ h) :
    Settlement.audit (panel h m).mass (panel h m).slope
      (Settlement.price (band h m)) (Settlement.lane (band h m)) = true := by
  unfold band panel
  split_ifs
  · exact Settlement.audited0
  · exact Settlement.audited1
  · exact Settlement.audited2
  · exact Settlement.audited3
  · exact Settlement.audited4
theorem Scene.safe (s : Scene g w t h m N rows i j) :
    (Settlement.mkFrame (panel h m).mass (panel h m).slope i j).safe (Settlement.price (band h m) i) :=
  Settlement.audit.safe (audit_panel h m (by have := s.low; omega)) s.sel.located.row s.sel.located.chosen s.sel.located.adjacent
theorem Scene.assignment (s : Scene g w t h m N rows i j) :
    ∃ cut, Section.Assignment N ((panel h m).cost h*1000) (Section.gateTime j) g w t cut :=
  Section.chooseCut _ _ s.hits
end Atlas71.Physical.Mixed.Numeric
end
end
end PackRevisedRegister

section PackRevisedCash
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor
namespace Settlement.Frame
variable {d : Frame} {cost : ℕ}
theorem start_pos : 0 < Settlement.last := by norm_num [Settlement.last]
theorem mid_pos : Settlement.last < Settlement.mid := by norm_num [Settlement.last,Settlement.mid]
theorem scale_pos : 0 < Settlement.scale := by norm_num [Settlement.scale]
theorem house_pos : 0 < Settlement.H := by norm_num [Settlement.H,Settlement.A,Settlement.B,Settlement.V]
theorem ordered (s : d.safe cost) :
    Settlement.last < d.cut ∧ d.cut < d.gate ∧ d.stop < d.gate ∧ 0 < d.stop ∧ 0 < d.gate := by
  obtain ⟨_,_,hm,hs,_⟩ := s
  unfold cut at *
  exact ⟨mid_pos.trans (hm.trans hs),by linarith,by linarith, start_pos.trans (mid_pos.trans hm),
    by linarith only [hm,hs,start_pos,mid_pos]⟩
theorem points_allow (s : d.safe cost) :
    H*d.slope^3/(Settlement.last*Settlement.start*Settlement.mid*d.gate) ≤ d.j*scale := by
  obtain ⟨h₁,h₂,_,_,_⟩ := ordered s
  have hc := start_pos.trans h₁
  have he := s.1
  have hh := house_pos
  have ht : 0 < Settlement.last*Settlement.start*Settlement.mid :=
    by norm_num [Settlement.last,Settlement.start,Settlement.mid]
  have hm := mul_le_mul_of_nonneg_right (le_max_left d.points (2*d.curves)) scale_pos.le
  rw [points,div_mul_cancel₀ _ scale_pos.ne'] at hm
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left h₂.le ht.le)) hm
theorem curves_allow (s : d.safe cost) :
    2*(H*d.slope^2*710000000/(d.gate-Settlement.last)) ≤ d.j*scale := by
  obtain ⟨h₁,h₂,_,_,_⟩ := ordered s
  have hh := house_pos
  have hm := mul_le_mul_of_nonneg_right (le_max_right d.points (2*d.curves)) scale_pos.le
  rw [curves,mul_assoc,div_mul_cancel₀ _ scale_pos.ne'] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr h₁) (by linarith only [h₂])) (by norm_num)) hm
theorem reserve_allow (s : d.safe cost) :
    0 ≤ d.reserve ∧
    371882391*(H*d.slope) ≤ d.reserve*scale*(d.gate-d.stop) ∧
    6700000*(H*d.slope^2) ≤ d.reserve*scale*(d.gate-d.stop) := by
  have hg := sub_pos.mpr (ordered s).2.2.1
  have he := s.1
  have hs := scale_pos
  have hh := house_pos
  have hu : d.coeff*H*d.slope/scale/(d.gate-d.stop) ≤ d.reserve := le_max_left _ _
  have hc : 371882391 ≤ d.coeff := le_max_left _ _
  have hc' : 6700000*d.slope ≤ d.coeff := le_max_right _ _
  have hv : 0 < d.coeff := by linarith only [hc]
  refine ⟨le_trans (by positivity) hu,?_⟩
  have hw := (div_le_iff₀ hs).mp ((div_le_iff₀ hg).mp hu)
  constructor
  · linarith only [hw,mul_le_mul_of_nonneg_right hc (mul_pos hh he).le]
  linarith only [hw,mul_le_mul_of_nonneg_right hc' (mul_pos hh he).le]
theorem blend_first (s : d.safe cost) :
    d.j*scale*(1673/10000) ≤ d.j*d.blend 0*scale*(d.mass-d.gate+1673/10000*d.gate) := by
  have hm := sub_pos.mpr s.2.2.2.2.1
  have hg := (ordered s).2.2.2.2
  have hb : 0 < d.mass-d.gate+1673/10000*d.gate := by positivity
  unfold blend frac
  rw [sub_zero]
  exact le_of_eq (by field_simp)
theorem blend_second (s : d.safe cost) :
    d.reserve*(1673/10000) ≤ d.reserve*d.blend d.stop*
      (d.mass-d.gate+1673/10000*(d.gate-d.stop)) := by
  have hm := sub_pos.mpr s.2.2.2.2.1
  have hg := sub_pos.mpr (ordered s).2.2.1
  have hb : 0 < d.mass-d.gate+1673/10000*(d.gate-d.stop) := by positivity
  unfold blend frac
  exact le_of_eq (by rw [mul_assoc,div_mul_cancel₀ _ hb.ne'])
theorem mass_upper {M E : ℕ} {i j : Bin} (s : (mkFrame M E i j).safe cost) :
    (mkFrame M E i j).mass < value M := by
  have h := (ordered s).2.2.2.2.trans s.2.2.2.2.1
  cases M with
  | zero => norm_num [mkFrame,value,rat] at h
  | succ m => norm_num [mkFrame,value,rat];linarith
end Settlement.Frame
end Iris71.Certificate.Corridor
end
end PackRevisedCash

section PackRevisedPayment
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Corridor.Auction
open Finset
def ceiling (n d : ℕ) := (n + d - 1) / d

/-- Upper bounds on the jet moments in the three exceptional ranges. -/
def quota (group horizon : ℕ) :=
  match group with
  | 4 | 5 => if horizon = 5200000 then 13000000000000000 else 0
  | 1 => if horizon = 5400000 then 12175514329490000 else
         if horizon = 5000000 then 10270927734375000 else 0
  | 2 => if horizon = 5600000 then 15759884622465000 else 0
  | 3 => if horizon = 5400000 then 10941160156250000 else 0
  | _ => 0

variable {ι : Type*} {I : Finset ι} {r : ι → Dual.Entry}
variable {a : Lot} {n k : ℕ}

theorem ceil_ge (x d : ℕ) (hd : 0 < d) : x ≤ ceiling x d * d := by
  have h := Nat.mod_add_div (x+d-1) d
  have h' := Nat.mod_lt (x+d-1) hd
  rw [ceiling,Nat.mul_comm]
  omega

theorem sum_steps (h : a.Full I r) (hd : 0 < a.denom)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    (∑ i ∈ I, a.units (r i))*a.denom ≤ (a.steps+1)*n := by
  have bound (i : ι) (h' : i ∈ I) :
      (a.units (r i):ℚ)*budget a.denom ≤ ((a.steps:ℚ)+1)*a.pay (r i) := by
    by_cases hu : a.units (r i) = 0
    · rw [hu,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (h.1 i h')
    have hlt : a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i)/budget a.denom)⌉₊ := by
      unfold Lot.units at *
      omega
    exact ((lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mp
      (Nat.lt_ceil.mp hlt)).le
  have hq := sum_le_sum bound
  rw [← sum_mul,← Nat.cast_sum,← mul_sum] at hq
  have hx := hq.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  apply (Nat.cast_le (α:=ℚ)).mp
  unfold budget at hx
  push_cast at hx ⊢
  linarith only [hx]

def squeeze (a : Lot) (n : ℕ) :=
  if a.steps = 0 then a.weight*ceiling n 100000000
  else ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)

theorem shrink (h : a.Full I r) (hd : 0 < a.denom)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    (∑ i ∈ I, a.collect (r i)) ≤ budget (squeeze a n) := by
  unfold Lot.collect squeeze
  by_cases hs : a.steps=0
  · simp only [hs,ite_true,← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hi (Dual.val_nn _)) ?_
    have hu := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight (ceil_ge n 100000000 (by decide)))
    unfold value rat budget
    push_cast at hu ⊢
    linarith only [hu]
  simp only [hs,ite_false,← sum_div,← mul_sum,← Nat.cast_sum]
  apply (div_le_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hh := Nat.mul_le_mul_left (a.weight*100000000) (sum_steps h hd hi)
  have hc := ceil_ge (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)
    (Nat.mul_pos hd (Nat.pos_of_ne_zero hs))
  have hl : a.weight*100000000*(∑ i ∈ I, a.units (r i)) ≤
      ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)*a.steps := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [mul_assoc,show ceiling _ _ * a.steps * a.denom =
      ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)*(a.denom*a.steps) by ring]
    exact hh.trans (by rw [show a.weight*100000000*((a.steps+1)*n) =
      a.weight*100000000*n*(a.steps+1) by ring];exact hc)
  have hu := (Nat.cast_le (α:=ℚ)).mpr hl
  unfold value rat budget
  push_cast at hu ⊢
  linarith only [hu]

def group (lane : ℕ) (i : Bin) := if lane = 0 then
  if i.lo = 4830 ∨ i.lo = 5380 ∨ i.lo = 5570 then 4 else
  if i.lo = 6600 ∨ i.lo = 6630 ∨ i.lo = 6760 then 5 else
  if 5650 ≤ i.lo ∧ i.lo ≤ 6190 then 1 else
  if 6220 ≤ i.lo ∧ i.lo ≤ 6570 then 2 else
  if 6820 ≤ i.lo ∧ i.lo ≤ 6960 then 3 else 0
  else 0

def Lot.trimmed (g : ℕ) (a : Lot) :=
  if a.slot=0 ∧ 0 < quota g a.stop then min a.price (squeeze a (quota g a.stop)) else a.price

def Lot.Trim (a : Lot) (g : ℕ) (I : Finset ι) (r : ι → Dual.Entry) : Prop :=
  a.slot=0 → 0 < quota g a.stop → (∑ i ∈ I, a.pay (r i)) ≤ budget (quota g a.stop)

theorem Lot.trim_bound {g : ℕ} (ha : a.Full I r) (hd : 0 < a.denom) (hr : a.Trim g I r) :
    ∑ i ∈ I, a.collect (r i) ≤ budget (a.trimmed g) := by
  unfold trimmed
  split
  · rename_i h
    rcases le_total a.price (squeeze a (quota g a.stop)) with hy|hy
    · rw [min_eq_left hy]
      exact total ha hd
    rw [min_eq_right hy]
    exact shrink ha hd (hr h.1 h.2)
  exact total ha hd

theorem lots_trim {g : ℕ} {l : List Lot}
    (h : ∀ a ∈ l, a.Full I r) (hd : ∀ a ∈ l, 0 < a.denom) (he : ∀ a ∈ l, a.Trim g I r) :
    ∑ i ∈ I, (l.map (fun a => a.collect (r i))).sum ≤ budget (l.map (Lot.trimmed g)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (a.trimmed g+(l.map (Lot.trimmed g)).sum) =
      budget (a.trimmed g)+budget (l.map (Lot.trimmed g)).sum by unfold budget;push_cast;ring]
    exact add_le_add (Lot.trim_bound (h a (by simp)) (hd a (by simp)) (he a (by simp)))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)))

def Scheme.thin (s : Scheme) (g upper : ℕ) :=
  s.main * upper * 500000 + (s.lots.map (Lot.trimmed g)).sum

theorem Scheme.thin_bound {s : Scheme} {upper limit g : ℕ} (hs : s.valid upper limit = true)
    (hc : s.Covers I r) (hq : (∑ i ∈ I, (r i).Q) ≤ rat 200 upper)
    (hr : ∀ a ∈ s.lots, a.Trim g I r) :
    ∑ i ∈ I, (r i).N ≤ budget (s.thin g upper) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  apply le_trans (sum_le_sum hc.2)
  unfold charge
  rw [sum_add_distrib,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
    (lots_trim hc.1 hs.2 hr)) ?_
  unfold budget value rat thin
  push_cast
  exact le_of_eq (by ring)

open Settlement
def wide (d : Frame) := d.bill - d.trim +
  max d.trim (max (Frame.four 6-2435/1000*d.pay) (Frame.four 7-2499/1000*d.pay))

def adjust (k M E : ℕ) (i j : Bin) :=
  budget ((fees k i).thin (group k i) i.hi) + wide (mkFrame M E i j) < 26494/100
instance (k M E : ℕ) (i j : Bin) : Decidable (adjust k M E i j) := by unfold adjust;infer_instance

def testWindow (k M E : ℕ) := (lane k).all fun i => (lane k).all fun j =>
  if i.lo = j.lo ∨ i.hi = j.lo then decide (adjust k M E i j) else true

theorem adjust_of_test {k M E : ℕ} {i j : Bin}
    (ok : testWindow k M E = true) (hi : i ∈ lane k) (hj : j ∈ lane k)
    (adjacent : i = j ∨ i.hi = j.lo) :
    adjust k M E i j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo = j.lo ∨ i.hi = j.lo := adjacent.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,decide_eq_true_eq] using h

set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
theorem tight0 : testWindow 0 11912438 15959 = true := by decide +kernel
theorem tight1 : testWindow 1 12176043 16374 = true := by decide +kernel
theorem tight2 : testWindow 2 12559854 17555 = true := by decide +kernel
theorem tight3 : testWindow 3 12096628 16095 = true := by decide +kernel
theorem tight4 : testWindow 4 13706000 10751 = true := by decide +kernel

end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {M C G : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {L : Layers (value M)}
variable {k f : ℕ} {i j : Bin}
structure Statement (N : Net Ω (Fin 5)) (C M slope k : ℕ) (E : ℚ) (i j : Bin) (card : ℕ) where
  children : Children N C i j
  roots : Finset (Ideal R)
  row : Ideal R → Entry
  credit : (∑ a ∈ roots, (row a).Q) ≤ children.due firstProjection E
  grid : ∀ a ∈ (fees k i).lots, GridBound roots row a
  quotes : ∀ a ∈ roots, ∃ x : Quote, x.Applies (row a) ∧ 10000000000000000 ≤ x.score (fees k i)
  loss : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+(Settlement.mkFrame M slope i j).bill ∨
    ((card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+wide (Settlement.mkFrame M slope i j)) ∧
    (∀ b ∈ (fees k i).lots, b.Trim (group k i) roots row)

theorem Statement.bound {slope card : ℕ} (a : Statement N C M slope k E i j card) (hk : k ≤ 4)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (hf : (Settlement.mkFrame M slope i j).safe (Settlement.price k i)) :
    (ok : testWindow k M slope = true) → card < 264940000000000000 := by
  intro ok
  have hq := (max_lt_iff.mp (a.children.both s)).1
  have hv := verified k hk i s.located.row
  have cover : (fees k i).Covers a.roots a.row := by
    constructor
    · intro b hb
      obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := a.grid b hb
      exact Lot.of_grid hg hm hc
    intro b hb
    obtain ⟨x,hx,hc⟩ := a.quotes b hb
    exact Quote.charge hx hv hc
  have hu := a.credit.trans hq.le
  rcases a.loss with he|⟨he,ht⟩
  · exact Scheme.below hv cover hu hf he
  have hw := adjust_of_test ok s.located.row s.located.chosen s.located.adjacent
  have ht' := Scheme.thin_bound hv cover hu ht
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold adjust at hw
  unfold Settlement.scale at he
  push_cast
  linarith only [ht',he,hw]
end Iris71.Certificate.Corridor.Auction
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

theorem adjusted (h m : ℕ) (hl : 1004 ≤ h) :
    testWindow (band h m) (panel h m).mass (panel h m).slope = true := by
  unfold band panel
  split_ifs
  · exact tight0
  · exact tight1
  · exact tight2
  · exact tight3
  · exact tight4
def Accounted72 : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    Nonempty (Statement N ((panel h m).cost h*1000) (panel h m).mass (panel h m).slope (band h m)
      ((panel h m).slope/1000) i j t.card)

theorem exclude_accounted (hcol : Accounted72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (lo : a + 1209 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5526) : False := by
  let h := B.natDegree-a
  have hl : 1209 ≤ h := by unfold h;omega
  have hu : h ≤ 5526 := by unfold h;omega
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,by omega⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨ledger⟩ := hcol scene
  exact (ledger.bound hk hw hf (adjusted h m (by omega))).not_ge hn.le
end Atlas71.Physical.Mixed.Numeric
end
end
end PackRevisedPayment

section PackRevisedScreen
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- QuoinMix71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
def credit (p : ℚ) :=
  if p ≤ μ then ρ*(p-μ) else if p ≤ Λ then ρ*(p-μ)/(1-p) else p-μ
def debit (p : ℚ) := η₀ * max (p - Λ) 0
def loss (p : ℚ) := max (μ-p) 0
theorem average {p : ℚ} (hl : 0 ≤ p) (hp : p ≤ 1) :
    ρ*(p-μ) ≤ (1-p)*credit p + p*debit p := by
  unfold credit debit
  split_ifs with h h'
  · rw [max_eq_right (by linarith : p-Λ ≤ 0)]
    nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
  · rw [max_eq_right (by linarith : p-Λ ≤ 0),mul_div_cancel₀ _ (by linarith : 1-p ≠ 0)]
    linarith
  · rw [max_eq_left (by linarith : 0 ≤ p-Λ)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-Λ) (by linarith : 0 ≤ η₀*p-(p-μ))]
theorem credit_low {p : ℚ} (h : p ≤ μ) : credit p = -ρ * loss p := by
  rw [credit,ite_eq_left h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
  ring
theorem credit_bound (p : ℚ) : credit p ≤ p-μ+Λ*loss p := by
  by_cases h : p ≤ μ
  · rw [credit_low h,loss,max_eq_left (by linarith : 0 ≤ μ-p)]
    linarith
  rw [loss,max_eq_right (by linarith : μ-p ≤ 0),mul_zero,add_zero,credit,ite_eq_right h]
  split_ifs with h'
  · rw [div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-μ) (by linarith : 0 ≤ Λ-p)]
  · exact le_rfl
theorem credit_l {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : p ≤ t) :
    (1-t)*credit p ≤ ρ*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have hn := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1-t)
      (by linarith : ρ*(p-μ) ≤ 0)
    linarith
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    linarith
  · linarith
theorem credit_r {p t : ℚ} (hm : μ ≤ t) (ht : t ≤ Λ) (hp : t ≤ p) :
    (1-t)*credit p ≤ α₀*(p-μ)-(Λ-μ)*(t-μ) := by
  unfold credit
  split_ifs with h h'
  · have : p = μ := by linarith
    have : t = μ := by linarith
    subst p t
    norm_num
  · rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ Λ-p) (by linarith : 0 ≤ p-t)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ t-μ) (by linarith : 0 ≤ p-Λ)]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {x r y l u a c v t : ℚ}
theorem test_bound (hx : 0 ≤ x) (hx' : x ≤ 804/10000)
    (hl : 0 ≤ l) (hl' : l ≤ 154/1000)
    (h : μ-x-l - (μ-y - ((γ₀+x)*μ+r) - (Λ*l+u)) ≤ κ₀*(μ-x-l-450/N₀)^2+ε₀) :
    r+u < 404/1000*x - y + 2*κ₀*l*x := by
  linarith only [h, hx,hx',hl,hl',mul_le_mul_of_nonneg_left hx' hx,mul_le_mul_of_nonneg_left hl' hl]
theorem extra_low (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 154/1000)
    (hv : (137047/262144)*v ≤ (γ₀+x)*(a-v)) (hc : c ≤ r+v-ρ*a) :
    c ≤ r+202/1000*x := by
  have hp : 0 < α₀+x := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hv,hx,ha,mul_le_mul_of_nonneg_left ha' hx,
    mul_le_mul_of_nonneg_left hc hp.le,sq_nonneg x]
theorem threshold_small (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : r < 404/1000*x-y) (ht : (γ₀+x)*(t-μ) ≤ r) : t ≤ Λ := by
  by_contra! hn
  linarith only [hx,hy,hr,ht,mul_le_mul_of_nonneg_left hn.le
    (by linarith : 0 ≤ γ₀+x)]
theorem extra_high (hx : 0 ≤ x) (hx' : x ≤ 804/10000) (hy : 0 ≤ y)
    (hr : r < 404/1000*x-y) (hm : μ ≤ t) (ht : (γ₀+x)*(t-μ) ≤ r)
    (hc : (1-t)*c ≤ α₀*r + ((137047/262144)*ρ - (Λ-μ)*(γ₀+x))*(t-μ)) :
    c ≤ r+202/1000*x := by
  have h : t ≤ Λ := threshold_small hx hy hr ht
  have hs : 0 < γ₀+x := by linarith
  have h0 : 0 ≤ r := le_trans (mul_nonneg hs.le (sub_nonneg.mpr hm)) ht
  have h1 : 0 ≤ (137047/262144)*ρ - (Λ-μ)*(γ₀+x) := by linarith
  have h2 : (γ₀+x)*(1-t)*c ≤ ρ*(α₀+x)*r := by
    linarith only [mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht h1]
  have h3 : ρ*(α₀+x) ≤ 3/2*((γ₀+x)*(1-t)) := by linarith only [hx,hy,hr,ht]
  have h4 : c ≤ 3/2*r := by
    apply (mul_le_mul_iff_right₀ (mul_pos hs (by linarith : 0 < 1-t))).mp
    linarith only [h2,mul_le_mul_of_nonneg_right h3 h0]
  linarith
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def frac (s : Finset ι) : ℚ := s.card / N₀
def part (s : Finset ι) (f : ι → ℚ) : ℚ := (∑ i ∈ s, f i) / N₀
theorem frac_nonneg (s : Finset ι) : 0 ≤ frac s := by unfold frac; positivity
theorem frac_sdiff (h : s ⊆ b) : frac (b \ s) = frac b - frac s := by
  unfold frac
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),sub_div]
theorem part_sdiff (h : s ⊆ b) (f : ι → ℚ) : part (b \ s) f = part b f - part s f := by
  unfold part
  rw [sum_sdiff_eq_sub h,sub_div]
theorem part_const (s : Finset ι) (q : ℚ) : part s (fun _ => q) = frac s * q := by
  unfold part frac
  rw [sum_const,nsmul_eq_mul]
  ring
theorem part_add (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i + g i) = part s f + part s g := by
  unfold part
  rw [sum_add_distrib,add_div]
theorem part_sub (s : Finset ι) (f g : ι → ℚ) :
    part s (fun i => f i - g i) = part s f - part s g := by
  unfold part
  rw [sum_sub_distrib,sub_div]
theorem part_mul (s : Finset ι) (q : ℚ) (f : ι → ℚ) :
    part s (fun i => q * f i) = q * part s f := by
  unfold part
  rw [← mul_sum,mul_div_assoc]
theorem part_mono (h : ∀ i ∈ s, f i ≤ g i) : part s f ≤ part s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by norm_num)
theorem part_subset (h : s ⊆ b) (hf : ∀ i ∈ b, 0 ≤ f i) : part s f ≤ part b f :=
  div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg h fun i hi _ => hf i hi) (by norm_num)
theorem part_pos (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ part s f :=
  div_nonneg (sum_nonneg h) (by norm_num)
theorem part_congr (h : ∀ i ∈ s, f i = g i) : part s f = part s g := by
  unfold part
  rw [sum_congr rfl h]
theorem pick_bottom (p : ι → ℚ) {k : ℕ} (hk : 0 < k) (h : k ≤ b.card) :
    ∃ s ⊆ b, s.card = k ∧ ∃ t : ℚ, (∀ i ∈ s, p i ≤ t) ∧ (∀ i ∈ b \ s, t ≤ p i) := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image (b.powersetCard k) (fun r => ∑ i ∈ r, p i)
    (powersetCard_nonempty.mpr h)
  obtain ⟨hs,hk'⟩ := mem_powersetCard.mp hs
  obtain ⟨j,hj,hmax⟩ := exists_max_image s p (card_pos.mp (by omega))
  refine ⟨s,hs,hk',p j,hmax,fun i hi => ?_⟩
  obtain ⟨hib,his⟩ := mem_sdiff.mp hi
  have hi' : i ∉ s.erase j := fun ht => his (mem_of_mem_erase ht)
  have ht : insert i (s.erase j) ∈ b.powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hib ((erase_subset j s).trans hs),?_⟩
    rw [card_insert_of_notMem hi',card_erase_of_mem hj]
    omega
  specialize hmin _ ht
  rw [sum_insert hi'] at hmin
  linarith [sum_erase_add s p hj]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem pick_top (h : frac b ≤ 226/1000) (hf : ∀ i ∈ b, 0 ≤ f i) :
    ∃ s ⊆ b, frac s ≤ 154/1000 ∧ η₀ * part b f ≤ part s f := by
  by_cases hb : b.card = 0
  · rw [card_eq_zero.mp hb] at *
    exact ⟨∅,Subset.rfl,by norm_num [frac],by simp [part]⟩
  let k := (681*b.card + 999)/1000
  have hk : 0 < k := by unfold k; omega
  obtain ⟨s,hs,hc,t,hs',ho'⟩ := pick_bottom (fun i => -f i) hk (b := b) (by unfold k; omega)
  have hs1 : 681*b.card ≤ 1000*s.card := by unfold k at hc; omega
  have hs2 : 1000*s.card ≤ 681*b.card + 999 := by unfold k at hc; omega
  have hs3 : 681*(b.card : ℚ) ≤ 1000*s.card := by exact_mod_cast hs1
  have hs4 : 1000*(s.card : ℚ) ≤ 681*b.card + 999 := by exact_mod_cast hs2
  have hq : η₀ * frac b ≤ frac s := by unfold frac; linarith
  refine ⟨s,hs,by unfold frac at *; linarith,?_⟩
  let r := max (-t) 0
  have h1 : part s (fun _ => r) ≤ part s f := part_mono fun i hi =>
    max_le (by linarith [hs' i hi]) (hf i (hs hi))
  have h2 : part (b \ s) f ≤ part (b \ s) (fun _ => r) := part_mono fun i hi =>
    le_max_of_le_left (by linarith [ho' i hi])
  rw [part_const] at h1
  rw [part_const,part_sdiff hs,frac_sdiff hs] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hq (by exact le_max_right _ _ : 0 ≤ r)]
def hot (p : ι → ℚ) (b : Finset ι) := b.filter fun i => Λ < p i
theorem remove_hot (h : frac (hot p b) ≤ 226/1000) :
    ∃ s ⊆ b, frac s ≤ 154/1000 ∧ Λ*frac s+part b (fun i => debit (p i)) ≤ part s p := by
  let f (i : ι) := p i - Λ
  have hh : ∀ i ∈ hot p b, 0 ≤ f i :=
    fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2.le
  obtain ⟨s,hs,hs',hf⟩ := pick_top h hh
  refine ⟨s,hs.trans (filter_subset _ _),hs',?_⟩
  have he : part (hot p b) f = part b (fun i => max (p i-Λ) 0) := by
    unfold part hot f
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    split_ifs with h'
    · exact (max_eq_left (by linarith : 0 ≤ p i - Λ)).symm
    · exact (max_eq_right (by linarith : p i - Λ ≤ 0)).symm
  rw [he] at hf
  unfold f at hf
  rw [part_sub,part_const] at hf
  unfold debit
  rw [part_mul]
  linarith
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
variable {x r y t : ℚ}
  (hs : s ⊆ b) (hc : frac s = (137047/262144)) (ho : frac (b \ s) = γ₀+x)
  (hr : part (b \ s) (fun i => p i-μ) = r)
  (hl : ∀ i ∈ s, p i ≤ t) (hh : ∀ i ∈ b \ s, t ≤ p i)
  (hx : 0 ≤ x) (hx' : x ≤ 804/10000) (hy : 0 ≤ y) (hr' : r < 404/1000*x-y)
include hs hc ho hr hl hh hx
theorem low_hit (ht : t ≤ μ) (ha : part b (fun i => loss (p i)) ≤ 154/1000) :
    part b (fun i => credit (p i)) ≤ r+202/1000*x := by
  let L i := loss (p i)
  let C i := credit (p i)
  have h1 : part s (fun _ => μ-t) ≤ part s L :=
    part_mono fun i hi => le_max_of_le_left (by linarith [hl i hi])
  have h2 : part (b \ s) L ≤ part (b \ s) (fun _ => μ-t) :=
    part_mono fun i hi => max_le (by linarith [hh i hi]) (by linarith)
  rw [part_const,hc] at h1
  rw [part_const,ho] at h2
  have he : part s C = part s (fun i => -ρ * L i) :=
    part_congr fun i hi => credit_low ((hl i hi).trans ht)
  rw [part_mul] at he
  have hg : part (b \ s) C ≤ part (b \ s) (fun i => p i-μ+Λ*L i) :=
    part_mono fun i _ => credit_bound _
  rw [part_add,hr,part_mul,part_sdiff hs C] at hg
  apply extra_low (a := part b L) (v := part (b \ s) L) hx
    (part_pos fun _ _ => le_max_right _ _) ha
  · linarith only [part_sdiff hs L, h2,mul_le_mul_of_nonneg_left h1
      (by linarith : 0 ≤ γ₀+x),congrArg (fun q => (γ₀+x)*q) (part_sdiff hs L)]
  · change part b C ≤ _
    linarith only [he,hg,part_sdiff hs L]
include hx' hy hr' in
theorem high_hit (ht : μ ≤ t) :
    part b (fun i => credit (p i)) ≤ r+202/1000*x := by
  have hm : part (b \ s) (fun _ => t-μ) ≤ part (b \ s) (fun i => p i-μ) :=
    part_mono fun i hi => sub_le_sub (hh i hi) le_rfl
  rw [part_const,ho,hr] at hm
  have h := threshold_small hx hy hr' hm
  have h1 : part s (fun i => (1-t)*credit (p i)) ≤ part s (fun _ => ρ*(t-μ)) :=
    part_mono fun i hi => credit_l ht h (hl i hi)
  have h2 : part (b \ s) (fun i => (1-t)*credit (p i)) ≤
      part (b \ s) (fun i => α₀*(p i-μ)-(Λ-μ)*(t-μ)) :=
    part_mono fun i hi => credit_r ht h (hh i hi)
  rw [part_mul,part_const,hc] at h1
  rw [part_mul,part_sub,part_mul,hr,part_const,ho,part_sdiff hs] at h2
  apply extra_high hx hx' hy hr' ht hm
  linarith only [h1,h2]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
def Pass (w b : Finset ι) (p : ι → ℚ) : Prop :=
  ∀ s ⊆ b, s.card = 137047 → ∀ m ⊆ w \ b,
    frac m - (part s p + part m p) ≤ κ₀ * (frac m-450/N₀)^2 + ε₀
def score (w b : Finset ι) (p : ι → ℚ) :=
  part b (fun i => credit (p i)) + part (w \ b) (fun i => debit (p i))
theorem label_bound (hw : w.card = 262144) (hb : b ⊆ w)
    (hmin : 178305 ≤ b.card) (hmax : b.card ≤ 199370)
    (ha : part w (fun i => loss (p i)) ≤ 154/1000)
    (hh : frac (hot p w) ≤ 226/1000)
    (hy : part w p ≤ μ) (htest : Pass w b p) :
    score w b p < Λ*(μ-frac (w \ b))-(μ-part w p) := by
  obtain ⟨s,hs,hs',t,hl,hh'⟩ := pick_bottom p (b := b)
    (by norm_num : 0 < 137047) (by omega)
  let x := μ-frac (w \ b)
  let y := μ-part w p
  let r := part (b \ s) (fun i => p i-μ)
  have hw' : frac w = 1 := by norm_num [frac,hw]
  have hc : frac s = (137047/262144) := by norm_num [frac,hs']
  have hx : 0 ≤ x := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (178305 : ℚ) ≤ b.card by exact_mod_cast hmin]
  have hx' : x ≤ 804/10000 := by
    unfold x
    rw [frac_sdiff hb,hw']
    unfold frac
    linarith [show (b.card : ℚ) ≤ 199370 by exact_mod_cast hmax]
  have ho : frac (b \ s) = γ₀+x := by
    unfold x
    rw [frac_sdiff hb,hw',frac_sdiff hs,hc]
    ring
  have hr : part (b \ s) p = (γ₀+x)*μ+r := by
    unfold r
    rw [part_sub,part_const,ho]
    ring
  have he (d : Finset ι) (hd : d ⊆ w \ b) (hd' : frac d ≤ 154/1000)
      (u : ℚ) (hu : Λ*frac d+u ≤ part d p) :
      r+u < 404/1000*x-y+2*κ₀*frac d*x := by
    have hm := htest s hs hs' _ (sdiff_subset (t := d))
    rw [frac_sdiff hd,part_sdiff hd,part_sdiff hb] at hm
    rw [part_sdiff hs] at hr
    apply test_bound hx hx' (frac_nonneg _) hd'
    rw [show μ-x = frac (w \ b) by unfold x; ring, show μ-y = part w p by unfold y; ring]
    linarith only [hm,hr,hu]
  have hr' : r < 404/1000*x-y := by
    have hr0 := he ∅ (empty_subset _) (by norm_num [frac]) 0 (by simp [part,frac])
    simpa [frac] using hr0
  have hc' : part b (fun i => credit (p i)) ≤ r+202/1000*x := by
    rcases le_total t μ with ht|ht
    · exact low_hit hs hc ho (r := r) rfl hl hh' hx ht
        ((part_subset hb (fun _ _ => le_max_right _ _)).trans ha)
    · exact high_hit hs hc ho (r := r) rfl hl hh' hx hx' (sub_nonneg.mpr hy) hr' ht
  have hhot : frac (hot p (w \ b)) ≤ 226/1000 := by
    apply le_trans _ hh
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast card_le_card (filter_subset_filter _ sdiff_subset)
  obtain ⟨d,hd,hd',hu⟩ := remove_hot hhot
  have hr2 := he d hd hd' _ hu
  change part b _ + part (w \ b) _ < Λ*x-y
  linarith only [hr2,hc',hx,mul_le_mul_of_nonneg_right hd' hx]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {ι : Type*} [DecidableEq ι] {s b w : Finset ι} {p f g : ι → ℚ}
theorem second (hw : w.card = 262144)
    (h2 : 47889/100000 ≤ part w (fun i => 2*p i - (p i)^2))
    (a : ℚ) :
    part w (fun i => (p i - a)^2) ≤ (2-2*a)*part w p + a^2-47889/100000 := by
  have h := part_congr (s := w) (f := fun i => (p i-a)^2)
    (g := fun i => (2-2*a)*p i+a^2-(2*p i-(p i)^2)) (fun _ _ => by ring)
  rw [h,part_sub,part_add,part_mul,part_const,show frac w = 1 by norm_num [frac,hw]]
  linarith
theorem moments (hw : w.card = 262144) (hy : part w p ≤ μ)
    (h2 : 47889/100000 ≤ part w (fun i => 2*p i - (p i)^2)) :
    part w (fun i => loss (p i)) ≤ 154/1000 ∧ frac (hot p w) ≤ 226/1000 := by
  constructor
  · have h : part w (fun i => (8/10)*loss (p i)) ≤ part w (fun i => (p i-(μ+1/5))^2) := by
      apply part_mono
      intro i _
      unfold loss
      rcases le_total 0 (μ-p i) with hi|hi
      · rw [max_eq_left hi]
        linarith only [sq_nonneg (p i - μ + 1/5)]
      · rw [max_eq_right hi,mul_zero]
        exact sq_nonneg _
    rw [part_mul] at h
    linarith only [hy,h,second hw h2 (μ+1/5)]
  · have h : part (hot p w) (fun _ => (Λ-19/100)^2) ≤ part w (fun i => (p i-19/100)^2) := by
      apply le_trans _ (part_subset (filter_subset (fun i => Λ < p i) w) (fun _ _ => sq_nonneg _))
      apply part_mono
      intro i hi
      exact pow_le_pow_left₀ (by norm_num) (sub_le_sub (mem_filter.mp hi).2.le le_rfl) 2
    rw [part_const] at h
    linarith only [hy,h,second hw h2 (19/100)]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
structure Law (c : Finset «Z») where
  wt : «Z» → ℚ
  nonneg : ∀ z ∈ c, 0 ≤ wt z
  atom : ∀ z ∈ c, wt z ≤ 1/20000
  mass : ∑ z ∈ c, wt z = 1
namespace Law
variable (d : Law c) {f g : «Z» → ℚ}
def expect (f : «Z» → ℚ) := ∑ z ∈ c, d.wt z * f z
theorem const (a : ℚ) : d.expect (fun _ => a) = a := by
  rw [expect,← sum_mul,d.mass,one_mul]
theorem add (f g : «Z» → ℚ) : d.expect (fun z => f z+g z) = d.expect f+d.expect g := by
  simp only [expect,mul_add,sum_add_distrib]
theorem sub (f g : «Z» → ℚ) : d.expect (fun z => f z-g z) = d.expect f-d.expect g := by
  simp only [expect,mul_sub,sum_sub_distrib]
theorem mul (a : ℚ) (f : «Z» → ℚ) : d.expect (fun z => a*f z) = a*d.expect f := by
  rw [expect,expect,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
theorem mono (h : ∀ z ∈ c, f z ≤ g z) : d.expect f ≤ d.expect g :=
  sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (d.nonneg z hz)
theorem strict (h : ∀ z ∈ c, f z < g z) : d.expect f < d.expect g := by
  have he : ∃ z ∈ c, 0 < d.wt z := by
    by_contra! hn
    have : (∑ z ∈ c, d.wt z) ≤ 0 := sum_nonpos hn
    linarith [d.mass]
  obtain ⟨z,hz,hp⟩ := he
  exact sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (d.nonneg i hi))
    ⟨z,hz,mul_lt_mul_of_pos_left (h z hz) hp⟩
theorem exchange {ι : Type*} (s : Finset ι) (F : «Z» → ι → ℚ) :
    d.expect (fun z => part s (F z)) = part s (fun i => d.expect (fun z => F z i)) := by
  unfold part expect
  simp only [div_eq_mul_inv,←mul_assoc,mul_sum]
  rw [←sum_mul,sum_comm]
variable {ι : Type*} [DecidableEq ι] (b : «Z» → Finset ι)
def miss (i : ι) := d.expect (fun z => if i ∈ b z then 0 else 1)
theorem domain (i : ι) : 0 ≤ d.miss b i ∧ d.miss b i ≤ 1 := by
  unfold miss
  constructor
  · conv_lhs => rw [← d.const 0]
    apply d.mono
    intro z _
    split <;> simp
  · conv_rhs => rw [← d.const 1]
    apply d.mono
    intro z _
    split <;> simp
theorem missing (s : Finset ι) (f : ι → ℚ) :
    d.expect (fun z => part (s \ b z) f) = part s (fun i => d.miss b i * f i) := by
  let F (z : «Z») (i : ι) := f i * (if i ∈ b z then 0 else 1)
  have he (z : «Z») : part (s \ b z) f = part s (F z) := by
    have he' : s \ b z = s.filter (fun i => i ∉ b z) := by ext; simp
    unfold part F
    rw [he',sum_filter]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ b z <;> simp [h]
  simp_rw [he]
  rw [d.exchange]
  apply part_congr
  intro i _
  unfold F miss
  rw [d.mul,mul_comm]
theorem count (s : Finset ι) :
    d.expect (fun z => frac (s \ b z)) = part s (d.miss b) := by
  simpa only [part_const,mul_one] using d.missing b s (fun _ => 1)
theorem hitting (s : Finset ι) (h : ∀ z ∈ c, b z ⊆ s) (f : ι → ℚ) :
    d.expect (fun z => part (b z) f) = part s (fun i => (1-d.miss b i)*f i) := by
  have he : d.expect (fun z => part (b z) f) =
      d.expect (fun z => part s f-part (s \ b z) f) := by
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [part_sdiff (h i hi)]
    ring
  rw [he,d.sub,d.const,d.missing,←part_sub]
  apply part_congr
  intro i _
  ring
end Law
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
structure Codes (c : Finset «Z») (w : Finset ι) (b : «Z» → Finset ι) : Prop where
  size : w.card = 262144
  contained : ∀ z ∈ c, b z ⊆ w
  many : ∀ z ∈ c, 178305 ≤ (b z).card
  few : ∀ z ∈ c, (b z).card ≤ 199370
  pair : ∀ z ∈ c, ∀ y ∈ c, y ≠ z → (b z ∩ b y).card ≤ 136597
namespace Codes
variable (h : Codes c w b) (d : Law c)
include h
theorem mean : part w (d.miss b) ≤ μ := by
  rw [← d.count,← d.const μ]
  apply d.mono
  intro z hz
  unfold frac
  rw [card_sdiff_of_subset (h.contained z hz),h.size]
  have hc : (262144 - (b z).card : ℕ) ≤ 83839 := by have := h.many z hz; omega
  linarith [show (((262144 - (b z).card : ℕ) : ℚ)) ≤ 83839 by exact_mod_cast hc]
theorem row {z : «Z»} (hz : z ∈ c) :
    47889/100000 ≤ frac (w \ b z) + part (b z) (d.miss b) := by
  classical
  have h0 : d.expect (fun y => (125547/262144)-(if y = z then (125547/262144) else 0)) ≤
      d.expect (fun y => frac (w \ b z) + frac (b z \ b y)) := by
    apply d.mono
    intro y hy
    split_ifs with e
    · linarith [frac_nonneg (w \ b z),frac_nonneg (b z \ b y)]
    · have hm := card_sdiff_add_card_inter (b z) (b y)
      have hi := h.pair z hz y hy e
      have ht := h.contained z hz
      have he : 125547 ≤ (w \ b z).card + (b z \ b y).card := by
        rw [card_sdiff_of_subset ht,h.size]
        omega
      have he' : (125547 : ℚ) ≤ ((w \ b z).card : ℚ) + (b z \ b y).card := by exact_mod_cast he
      unfold frac
      linarith
  have he : d.expect (fun y => if y = z then (125547/262144) else 0) = d.wt z * ((125547/262144)) := by
    simp [Law.expect,mul_ite,hz]
  rw [d.sub,d.const,he,d.add,d.const,d.count] at h0
  linarith [d.atom z hz]
theorem union_bound : 47889/100000 ≤ part w (fun i => 2*d.miss b i - (d.miss b i)^2) := by
  have he : d.expect (fun _ => 47889/100000) ≤
      d.expect (fun z => frac (w \ b z)+part (b z) (d.miss b)) :=
    d.mono fun _ hz => h.row d hz
  rw [d.const,d.add,d.count,d.hitting b w h.contained,← part_add] at he
  apply he.trans
  apply part_mono
  intro i _
  exact le_of_eq (by ring)
end Codes
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem impossible (h : Codes c w b) (d : Law c) (test : ∀ z ∈ c, Pass w (b z) (d.miss b)) : False := by
  obtain ⟨ha,hh⟩ := moments h.size (h.mean d) (h.union_bound d)
  have he : d.expect (fun z => score w (b z) (d.miss b)) <
      d.expect (fun z => Λ*(μ-frac (w \ b z))-(μ-part w (d.miss b))) :=
    d.strict fun z hz => label_bound h.size (h.contained z hz) (h.many z hz)
      (h.few z hz) ha hh (h.mean d) (test z hz)
  unfold score at he
  rw [d.add,d.hitting b w h.contained,d.missing,d.sub,d.mul,d.sub,d.const,d.const,
    d.count,←part_add] at he
  have hl : part w (fun i => ρ*(d.miss b i-μ)) ≤
      part w (fun i => (1-d.miss b i)*credit (d.miss b i) + d.miss b i*debit (d.miss b i)) :=
    part_mono fun i _ => average (d.domain b i).1 (d.domain b i).2
  rw [part_mul,part_sub,part_const,show frac w = 1 by norm_num [frac,h.size]] at hl
  linarith only [he,hl]
end Koala73.Quoin72
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Quoin72
open Finset
open scoped Classical
local notation "μ" => (83839 / 262144 : ℚ)
local notation "ρ" => (232 / 1000 : ℚ)
local notation "Λ" => (768 / 1000 : ℚ)
local notation "α₀" => (178305 / 262144 : ℚ)
local notation "γ₀" => (178305 / 262144 - 137047 / 262144 : ℚ)
local notation "κ₀" => (131072 / 263564 : ℚ)
local notation "η₀" => (178305 / 262144 : ℚ)
local notation "ε₀" => (1 / 81000 : ℚ)
local notation "N₀" => (262144 : ℚ)
variable {«Z» : Type*} {c : Finset «Z»}
variable {ι : Type*} [DecidableEq ι] {w : Finset ι} {b : «Z» → Finset ι}
theorem force (h : Codes c w b) (d : Law c)
    (he : ∀ z ∈ c, ∀ T ⊆ w, ∀ e : ℕ, e + 137047 ≤ T.card → (T \ b z).card = e →
      d.expect (fun y => ((e - (T \ b y).card : ℕ) : ℚ))/N₀ ≤ κ₀ * ((e : ℚ)/N₀-450/N₀)^2 + ε₀) :
    False := by
  apply impossible h d
  intro z hz s hs hc m hm
  have hd : Disjoint s m := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hm hj)).2 (hs hi)
  have ht : s ∪ m ⊆ w := union_subset (hs.trans (h.contained z hz)) (hm.trans sdiff_subset)
  have hm' : (s ∪ m) \ b z = m := by
    ext i
    rw [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hi|hi,hh⟩
      · exact (hh (hs hi)).elim
      · exact hi
    · intro hi
      exact ⟨Or.inr hi,(mem_sdiff.mp (hm hi)).2⟩
  refine le_trans ?_ (he z hz (s ∪ m) ht m.card (by rw [card_union_of_disjoint hd,hc];omega)
    (by rw [hm']))
  have hu := d.mono (f := fun y => (m.card : ℚ) - ((s ∪ m) \ b y).card)
    (g := fun y => ((m.card - ((s ∪ m) \ b y).card : ℕ) : ℚ)) (by
      intro y _
      by_cases hi : ((s ∪ m) \ b y).card ≤ m.card
      · rw [Nat.cast_sub hi]
      · exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hi))).trans (by positivity))
  rw [d.sub,d.const] at hu
  apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
  have he' := d.count b (s ∪ m)
  unfold frac at he'
  simp only [div_eq_mul_inv,mul_comm _ N₀⁻¹,d.mul] at he'
  have hpart : part (s ∪ m) (d.miss b) = part s (d.miss b) + part m (d.miss b) := by
    unfold part
    rw [sum_union hd,add_div]
  rw [sub_div,←hpart,←he']
  unfold frac
  exact le_of_eq (by ring)
end Koala73.Quoin72
end
end

/- QuoinForce71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Quoin72
namespace Weights
variable (W : Weights c j w P L)
def law_quoin72 (hp : 0 < W.total) (ha : ∀ z ∈ c, 20000 * W.m z ≤ W.total) : Law c where
  wt z := W.m z / W.total
  nonneg z hz := div_nonneg (W.pos z hz) hp.le
  atom z hz := (div_le_iff₀ hp).mpr (by linarith [ha z hz])
  mass := by
    simp only [div_eq_mul_inv,←sum_mul]
    exact mul_inv_cancel₀ hp.ne'
theorem expect_cut_quoin72 (hp : 0 < W.total) (ha : ∀ z ∈ c, 20000 * W.m z ≤ W.total)
    {g : R} {n : ℕ} (hg : g ∉ P) (hc : WeightCap w n g)
    (t : «Z» → ℕ) (ht : ∀ z ∈ c, t z ≤ L) (hv : ∀ z ∈ c, g ∈ thick (j z) (t z)) :
    (W.law_quoin72 hp ha).expect (fun z => (t z : ℚ)) * W.total ≤ n+1 := by
  rw [Law.expect,sum_mul]
  refine le_trans (le_of_eq ?_) (W.cut hg hc t ht hv)
  apply sum_congr rfl
  intro z _
  change W.m z / W.total * (t z : ℚ) * W.total = _
  field_simp
theorem fit_quoin72 {a m n q : ℕ} {u M : ℚ} (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (hq : q ≤ 83839) (ht : 263564*(a : ℚ) ≤ M) (hu : 0 ≤ u)
    (he : u*M ≤ ↑(q*m + Window.spanCost (q-min q 450)*n)+1) :
    u/262144 ≤ 131072 / 263564 * ((q : ℚ)/262144-450/262144)^2 + 1/81000 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hh : 4*(q*m + Window.spanCost (q-min q 450)*n) ≤ 4*(83839*(10*a))+ (q-min q 450)*(q-min q 450)*(2*a) := by
    rw [mul_add,← mul_assoc 4 (Window.spanCost (q-min q 450)),mul_comm 4 (Window.spanCost (q-min q 450))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
      (Nat.mul_le_mul (Window.span_le (q-min q 450)) hn)
  have hh' : 4*((q : ℚ)*m + Window.spanCost (q-min q 450)*(n : ℚ)) ≤
      4*(83839*(10*(a : ℚ)))+ ((q-min q 450 : ℕ) : ℚ)*↑(q-min q 450 : ℕ)*(2*a) := by exact_mod_cast hh
  have lower : ((q-min q 450 : ℕ) : ℚ)*↑(q-min q 450 : ℕ) ≤ ((q:ℚ)-450)^2 := by
    rcases le_total q 450 with h|h
    · rw [min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
      exact sq_nonneg _
    · rw [min_eq_right h,Nat.cast_sub h,pow_two]
      norm_num
  have lm := mul_le_mul_of_nonneg_right lower (by positivity : (0:ℚ) ≤ 2*a)
  push_cast at he
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℚ) by positivity)).mp
  linarith only [ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) a) (sq_nonneg ((q : ℚ)-450))]
end Weights
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Quoin72 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem Weights.contradiction_quoin72 (W : Weights c j w P 262144) (h : Codes c S A)
    (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (htot : 263564*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 20000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 136597 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 136597, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_quoin72 hp ha'
  apply Quoin72.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := Lough.test_weight v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
  have hq : e ≤ 83839 := by
    have hsmall : T \ A z ⊆ S \ A z := by
      intro x hx
      exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hbound := card_le_card hsmall
    rw [he',card_sdiff_of_subset (h.contained z hz),h.size] at hbound
    have hmany := h.many z hz
    omega
  let t (y : «Z») := e - (T \ A y).card
  have hd : 0 ≤ D.expect (fun y => (t y : ℚ)) :=
    sum_nonneg fun i hi => mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
  exact fit_quoin72 ha hm hn hq htot hd (W.expect_cut_quoin72 hp ha' hg' hc' t
    (fun y _ => (Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end Koala73.Geometry
end
end

/- QuoinScreen72 -/
section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem pair_bound71 (hg : Packet r g t a) (hd : a ≤ 136597)
    {y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : y ≠ z) :
    (marks r (g z) ∩ marks r (g y)).card ≤ 136597 := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71 (hg : Packet r g t a) (hd : a ≤ 136597) :
    ∃ y : K, ∀ z ∈ t, z ≠ y → (marks r (g z)).card ≤ 199370 := by
  by_cases h : ∃ y ∈ t, 199370 < (marks r (g y)).card
  · obtain ⟨y,hy,hμ⟩ := h
    refine ⟨y,fun z hz hne => ?_⟩
    have hp := pair_bound71 hg hd hy hz hne
    have hs := card_le_univ (marks r (g y) ∪ marks r (g z))
    rw [IRSProfile.card_index] at hs
    have ht := card_union_add_card_inter (marks r (g y)) (marks r (g z))
    omega
  push Not at h
  exact ⟨0,fun z hz _ => h z hz⟩
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
abbrev Slots71 := Option (Fin (136597+1))
def width71 (m n : ℕ) : Slots71 → ℕ
  | none => n
  | some l => m + l.val*n
def slot71 (l : ℕ) : Slots71 := some ⟨min l 136597,Nat.lt_succ_of_le (min_le_right _ _)⟩
theorem price_slot71 (m n : ℕ) (l : ℕ) : width71 m n (slot71 l) ≤ m + l*n := by
  simp only [slot71,width71]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
end Koala73.Slices.Orbit.QuoinScreen72
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.QuoinScreen72
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
end Koala73.Slices.Orbit.QuoinScreen72
end
end
end PackRevisedScreen
