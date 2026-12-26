-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky064

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasJoin71 -/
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
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
variable {l₀ : Pane} {L₁ : Finset (Ideal R)}
def DivCost (N : Net Ω (Fin 5)) (C : ℕ) (p : Parameters) (g : Decoders) (w₀ : K)
    (Γ : Finset K) (x : ℚ) : Prop :=
  ∀ cut : K → Ideal R, Selection N C p g w₀ Γ cut →
    ((divOnly Γ cut).card:ℚ) ≤ x * Census.scale
theorem Survey.account (ss : Survey N G C E p tab) (hd : Designed p) (sd : Schedule p c E)
    (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hl : c.late ≤ 10) (hc : CheapStatic p)
    (hz : ∀ z ∈ Γ, N.top (stamp g w₀ z) = 0)
    (hq : StaticPrices p.G g w₀ Γ) (hp : ParentPrices c D₁ E g w₀ Γ h)
    (hv : DivCost N C p g w₀ Γ x)
    (hy : 1310/100+x ≤ τ) :
    Accounted N C E p tab c D₁ Γ (τ*Census.scale) := by
  obtain ⟨cut,sel⟩ := selection (C:=C) p hz
  have hs := sel.irregular
  refine sel.keep.finish ss hd sd pk ht hl hq hp ?_ (hs.joint sel.keep ss sd)
    (cost:=(10392/1000+x)*Census.scale) ?_ ?_
  · exact sum_nonneg fun i hi => (hs.left hi).rent_nn ss.scale.large
  · linarith only [sel.cover,sel.isolated ss sd,sel.lines ss sd pk ht,sel.dropped ss sd pk ht,
      sel.surfaces ss sd hc hq pk ht,hv cut sel]
  unfold Census.scale
  linarith only [hy]
def Laws (p : Parameters) (c : Phase) (D₁ : Catalog) (E : ℚ) : Prop :=
  ∀ {g w₀ Γ h}, Packet g w₀ Γ h → Tuning c h → (c.L₀ ≤ 37916 ∨ 1486 ≤ h) →
    StaticPrices p.G g w₀ Γ ∧ ParentPrices c D₁ E g w₀ Γ h
def FirstDiv : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 956 ≤ h) (hi : h ≤ 5369), h ≤ 1485 →
    DivCost ((scale_first lo hi).net g w Γ) (3*h*1000) params880 g w Γ (464/100)
def SecondDiv : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 1486 ≤ h) (hi : h ≤ 5369),
    DivCost ((scale_second lo hi).net g w Γ) (3*h*27) params1080 g w Γ (1992/100)
open Iris71.Dual.Data
theorem all_high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂)
    (a : FirstDiv) (b : SecondDiv) : GoalPacket7101.Exclude 956 5369 := by
  apply high_ranges
  · intro g w Γ h U₁ pk d lo hi hm
    have ht := tuning_first lo hm
    obtain ⟨hq,hp⟩ := l pk ht (Or.inl le_rfl)
    exact (first_survey d lo hi).account designed880 sched880 pk ht (by norm_num [Dual.first])
      cheap_first (fun _ hz => (scale_first lo hi).sample hz) hq hp (a pk d lo hi hm) (by norm_num)
  intro g w Γ h U₁ pk d lo hi
  have ht := tuning_second lo hi
  obtain ⟨hq,hp⟩ := l' pk ht (Or.inr lo)
  exact (second_survey d lo hi).account designed1080 sched1080 pk ht (by norm_num [Dual.second])
    cheap_second (fun _ hz => (scale_second lo hi).sample hz) hq hp (b pk d lo hi) (by norm_num)
end Iris71.Geo
end
end

/- AtlasDivCost71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Iris71.Certificate (Parameters)
open Iris71.Certificate.Data
variable {p : Parameters} {cut : K → Ideal R} {Δ : Finset K}
def LightPrice (g : Decoders) (w₀ : K) (Γ : Finset K) :=
  ∀ Δ ⊆ Γ, ∀ F : R, F ≠ 0 → Slim F → (∀ z ∈ Δ, MvPolynomial.aeval (point g w₀ z) F = 0) →
    (Δ.card:ℚ) ≤ (3623/1000)*Census.scale
theorem Roots.fixed_count (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C)
    (sel : Selection N C p g w₀ Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ z ∈ Δ, cut z ∈ A₀)
    (hf : ∀ P ∈ A₀, Fixed (φ P)) (hq : StaticPrices p.G g w₀ Γ) (hl : p.G.L = 11)
    (ha : 0 ≤ p.G.A) : (Δ.card:ℚ) ≤ p.G.A*(804357/1000)*Census.scale := by
  have hx := hs.stationary he th
  rw [hs.total] at hx
  have hh (P : Ideal R) (_hP : P ∈ A₀) : 0 ≤ staticFee slots (φ P) := area_pos _ _
  rw [← fiber_sum Δ cut hm]
  calc
    _ ≤ ∑ P ∈ A₀, (p.G.A * (8649/100) * staticFee slots (φ P) * Census.scale) := by
      refine sum_le_sum fun P hP => ?_
      have hz := hh P hP
      have hb := (single_le_sum hh hP).trans_lt hx
      have hsmall := (he _ hP).small th (hs.span _ hP)
      have he' : φ P ∈ P := by
        have he'' : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
        rwa [← hs.span _ hP] at he''
      refine (hq.2 _ (hs.prime _ hP) (hf _ hP) hsmall (by rw [hl];exact hb.trans (by norm_num)) _
        ((filter_subset _ Δ).trans hs₀) (fun z hz => sel.fiber_on hs₀ z hz _ he')).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by norm_num [Census.scale])
      rw [pow_succ,mul_assoc]
      exact mul_le_mul le_rfl (mul_le_mul_of_nonneg_right (by nlinarith) hz)
        (by positivity) ha
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      unfold Census.scale
      linarith only [mul_le_mul_of_nonneg_left hx.le ha]
theorem Roots.moving_count (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Tight N t G C)
    (sel : Selection N C p g w₀ Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ z ∈ Δ, cut z ∈ A₀)
    (hf : ∀ P ∈ A₀, ¬ Fixed (φ P)) (hq : LightPrice g w₀ Γ) :
    (Δ.card:ℚ) ≤ (3623/1000)*Census.scale := by
  refine hq Δ hs₀ _ hs.prod_ne (hs.travel he th hf) ?_
  intro z hz
  apply sel.onMark z (hs₀ hz)
  have hp := hm z hz
  have hd : (∏ P ∈ A₀, φ P) ∈ Ideal.span ({φ (cut z)} : Set R) :=
    Ideal.mem_span_singleton.mpr (dvd_prod_of_mem _ hp)
  rwa [← hs.span _ hp] at hd
theorem priced (th : Tight N (gate p*unitC C) G C) (hq : StaticPrices p.G g w₀ Γ)
    (hl : p.G.L = 11) (ha : 0 ≤ p.G.A) (hb : LightPrice g w₀ Γ)
    (hx : p.G.A*(804357/1000)+3623/1000 ≤ x) : DivCost N C p g w₀ Γ x := by
  intro cut sel
  let S₀ := divOnly Γ cut
  let I₀ := S₀.image cut
  have hs : S₀ ⊆ Γ := filter_subset _ _
  have he (P : Ideal R) (hP : P ∈ I₀) : Early N (gate p*unitC C) P := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hP
    have h := sel.has _ (hs hv)
    have hd := (mem_filter.mp hv).2
    have hb := h.small
    rw [cutoff,ite_eq_left hd] at hb
    exact ⟨h.prime,hd,(div_le_iff₀ (by unfold Atlas71.Physical.factor;have := th.weights.pos;positivity)).mp hb⟩
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun z => Fixed (φ (cut z))
  have h₁ := (hφ.sub hs₁).fixed_count (fun _ h => he _ (hs₁ h)) th sel
    ((filter_subset f S₀).trans hs) (fun z hz => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    (fun _ h => (mem_filter.mp h).2) hq hl ha
  have h₂ := (hφ.sub hs₂).moving_count (fun _ h => he _ (hs₂ h)) th sel
    ((filter_subset (fun z => ¬ f z) S₀).trans hs) (fun z hz => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    (fun _ h => (mem_filter.mp h).2) hb
  have h₃ := add_le_add h₁ h₂
  rw [← Nat.cast_add,card_filter_add_card_filter_not] at h₃
  refine h₃.trans ?_
  unfold Census.scale
  linarith only [hx]
end DivisorBox
end Iris71.Geo
end
end

/- AtlasDivJoin71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Iris71.Certificate.Data Iris71.Dual.Data
def Slender : Prop :=
  ∀ {g w Γ h}, Packet g w Γ h → 956 ≤ h → h ≤ 5369 → LightPrice g w Γ
theorem first_cost (l : Laws params880 Dual.first catalog880 Dual.E₁) (sl : Slender) :
    FirstDiv := by
  intro g w Γ h U₁ pk d lo hi hm
  have th := tight d (scale_first lo hi) d.pattern_first (z:=gate params880)
    (by norm_num [gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
    (by norm_num [gate,start,params880,Dual.val,Dual.unit,Certificate.rat]) (by decide)
  exact priced th (l pk (tuning_first lo hm) (Or.inl le_rfl)).1 rfl
    (by norm_num [params880,cfg880G]) (sl pk lo hi) (by norm_num [params880,cfg880G])
theorem second_cost (l : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    SecondDiv := by
  intro g w Γ h U₁ pk d lo hi
  have th := tight d (scale_second lo hi) (d.pattern_second lo) (z:=gate params1080)
    (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
    (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat]) (by decide)
  exact priced th (l pk (tuning_second lo hi) (Or.inr lo)).1 rfl
    (by norm_num [params1080,cfg1080G]) (sl pk (by omega) hi) (by norm_num [params1080,cfg1080G])
theorem high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    GoalPacket7101.Exclude 956 5369 :=
  all_high l l' (first_cost l sl) (second_cost l' sl)
end DivisorBox
end Iris71.Geo
end
end

/- AtlasDivOffset71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Slope Flow
open Quartz71 (Law jetDegree Counts)
theorem extract_law (hn : F ≠ 0) (hs : Slim F)
    (hz : ∀ z ∈ Δ, aeval (point g w₀ z) F = 0) :
    ∃ G : Law, G ≠ 0 ∧ jetDegree G ≤ wt (jetF slots) F ∧
      degreeOf 1 G ≤ wt (idxF slots) F ∧ degreeOf 2 G ≤ wt (seedF slots 0) F ∧
      degreeOf 3 G ≤ wt (seedF slots 1) F ∧ Counts g Δ G := by
  obtain ⟨H,l⟩ := choose_lift hn
  have hd (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hv : degreeOf 1 F ≤ wt (idxF slots) F := by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact (Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
  have hw : degreeOf 2 H = 0 := by
    rw [← raw_var]
    apply Nat.eq_zero_of_le_zero
    apply (hd 2).trans
    apply degreeOf_le_iff.mpr
    intro m hm
    have he : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hs.y
    omega
  obtain ⟨G,hG⟩ := physical_pre hw
  have hg : G ≠ 0 := by
    intro hh
    exact l.ne (by rw [← hG,hh,map_zero])
  refine ⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
    ?_,?_,?_,?_,?_⟩
  · rw [offset_width,← embed_width,hG]
    exact Finset.sup_mono l.small
  · rw [offset_degree,← embed_degree,hG]
    exact (hd 1).trans hv
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 3
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 4
  intro z hz'
  apply coeffIn.injective
  rw [← embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end

/- AtlasSlender71 -/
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
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Quartz71 (Law jetDegree Counts Input seedDegree)
open Iris71.Certificate.Data Iris71.Dual.Data
def Four : Prop :=
  ∀ {r : I → K} {g : Decoders} {Γ Δ : Finset K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
    {w₀ : K} {q : Law},
    Input r g Γ B₁ V₁ J a w₀ → (∃ h ≤ 5369, Packet g w₀ Γ h) → Δ ⊆ Γ → q ≠ 0 → jetDegree q ≤ 4 →
    degreeOf 1 q ≤ 1 → degreeOf 2 q ≤ 300 → degreeOf 3 q ≤ 5 → Counts g Δ q →
    Δ.card ≤ 3623000000000000
theorem slender (h4 : Four) : Slender := by
  intro g w Γ h pk lo hi Δ hs F hn ht hz
  obtain ⟨r,B₁,V₁,J,a,hI,_⟩ := pk.input lo hi
  obtain ⟨q,hq,hx,hy,ha,hb,hc⟩ := extract_law hn ht hz
  have hu := ha.trans ht.a
  have hv := hb.trans ht.b
  suffices Δ.card ≤ 3623000000000000 by
    rw [show (3623/1000)*Census.scale = 3623000000000000 by norm_num [Census.scale]]
    exact_mod_cast this
  by_cases h₀ : wt (idxF slots) F = 0
  · have hE : seedDegree q ≤ 63921222997 := by unfold seedDegree Soft.Twist.p;omega
    have h₁ := hI.value_small hs hq ((Quartz71.degree0_jetDegree q).trans (hx.trans ht.x))
      (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt (by decide)) hE
      (by decide) (by decide) hc
    omega
  rcases ht.rate (Nat.pos_of_ne_zero h₀) with h3|⟨hx',hb'⟩
  · exact (hI.general_cubic30 hs hq (hx.trans h3) (hy.trans ht.y)
      (hu.trans (by decide)) (hv.trans (by decide)) hc).trans (by decide)
  exact h4 hI ⟨_,hi,pk⟩ hs hq (hx.trans hx') (hy.trans ht.y) hu (hb.trans hb') hc
theorem high_four (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (q : Four) : GoalPacket7101.Exclude 956 5369 :=
  high l l' (slender q)
end DivisorBox
end Iris71.Geo
end
end
