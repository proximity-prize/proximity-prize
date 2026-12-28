import ProximityPrize.SubmissionLower.RevisedCut
import ProximityPrize.SubmissionLower.QuinticScene
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedOwners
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
end AgMerge_RevisedOwners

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
theorem audit_panel (h m : ℕ) :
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
  Settlement.audit.safe (audit_panel h m) s.sel.located.row s.sel.located.chosen s.sel.located.adjacent
theorem Scene.assignment (s : Scene g w t h m N rows i j) :
    ∃ cut, Section.Assignment N ((panel h m).cost h*1000) (Section.gateTime j) g w t cut :=
  Section.chooseCut _ _ s.hits
end Atlas71.Physical.Mixed.Numeric
end
end
