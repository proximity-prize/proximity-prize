import ProximityPrize.SubmissionLower.Sky042
import ProximityPrize.SubmissionLower.Sky038
import ProximityPrize.SubmissionLower.Sky034

set_option Elab.async true

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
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
def weakHalf : ℚ := 459572016649 / 155633657340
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
  change 3/4 * intrinsic F + (planeB F:ℚ)*88024 / (4*((262359:ℕ)+1:ℚ)) = _
  norm_num [B];ring
theorem second_eq (F : R) : secondPane.rate F = 3/4*intrinsic F + planeA F/(4*A) := by
  rw [Pane.rate,seed_wt]
  change 3/4 * intrinsic F + (planeA F:ℚ)*88024 / (4*((3042399:ℕ)+1:ℚ)) = _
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
    (hx : (1 ≤ planeX F ∧ 17 ≤ planeB F) ∨ (2 ≤ planeX F ∧ 13 ≤ planeB F) ∨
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
    d.eyesAll l h',d.eyesBoth l h',d.eyesS l h',d.eyesT l h'⟩
  push_cast;field_simp
theorem first_survey (d : Supply g w₀ Γ h U₁) (lo : 931 ≤ h) (hi : h ≤ 5349) :
    Survey ((scale_first lo hi).net g w₀ Γ) (3*h*17281) (3*h*1000) Dual.E₁ params880 d.first :=
  survey d (scale_first lo hi) d.pattern_first recipe880
theorem second_survey (d : Supply g w₀ Γ h U₁) (lo : 1486 ≤ h) (hi : h ≤ 5349) :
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticPlane71 -/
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
theorem static_plane_count (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hs : Γ' ⊆ Γ)
    (hn : F ≠ 0) (hw : degreeOf 2 F = 0) (hf : Fixed F) (hd : planeX F < p7000)
    (hz : ∀ z ∈ Γ', aeval (point g w₀ z) F = 0) :
    (Γ'.card:ℚ) ≤ 546000*(planeX F:ℚ)^2 := by
  obtain ⟨H,q⟩ := Flow.choose_lift hn
  obtain ⟨Q,hQ⟩ := q.four hf.2
  have he : Q ≠ 0 := by intro hh;rw [hh,map_zero] at hQ;exact q.live hQ.symm
  have hc := q.fourCap hQ le_rfl hw hf.1
  obtain ⟨M,D,hm,hD⟩ := pk.presentation
  apply static_lower_count M D (hm.symm ▸ ht.low) (hm.symm ▸ ht.high) hd he hc hs
  intro z h'
  rw [eval_static M D hD w₀ z (Koala7000.StaticDiff.isZFree_of_hasCap4 hc),hQ]
  exact q.zeros _ _ _ (hz z h')
end Iris71.Geo
end
end

/- IrisGeoStaticSlice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ J : Ideal R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h : ℕ} {m n : ℚ}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem fixed_cut (c : Ω) : v 3-MvPolynomial.C c ∈ S := by
  rw [S_varied]
  apply sub_mem (varied_var _)
  rw [show MvPolynomial.C c = algebraMap Ω R c from rfl,Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (varied_good _).1
theorem static_width (hb : SpanBudget C m n) (h : Parent Z₀ false) (hf : PairFull Z₀)
    (hl : Z₀ ≤ C) (hi : ¬ PairFull C) (hz : On G s C Γ) (hr : Clear C G s Γ)
    (hn : Γ.Nonempty) :
    ∃ f : PairRing, fromPair f ≠ 0 ∧ fromPair f ∈ C ∧
      (planeX (fromPair f):ℚ) ≤ mixed C [B₁,S] := by
  obtain ⟨z,hz'⟩ := hn
  let u : R := v 3-MvPolynomial.C (point G s z 3)
  have hu : u ∉ C := hb.seed _
  obtain ⟨L,hL⟩ := proper_cut hb.prime hu (show dim C = 1+1 from hb.size)
  let e := aeval (R:=Ω) (point G s z)
  obtain ⟨J,hJ,hj⟩ := div_hit hL hb.prime hb.size hu (RingHom.ker_isPrime e)
    (fun _ hm => hz z hz' _ hm) (by rw [RingHom.mem_ker];simp [e,u])
  obtain ⟨hp,hc,he,hd⟩ := hL.has J hJ
  have hg := hc hb.graph
  have hs : ¬ Nonconstant J 3 := fun hh => hh _ he
  have hv := hr J hp hd hc hs hg z hz' (fun _ hm => hj hm)
  obtain ⟨f,hn,hf',hw⟩ := pair_equation hp hd hv
  have ha := component_cut hb.prime hb.size hu hp hd hc he
    (proper1 (frame_good 1 1)) rfl S_good (fixed_cut _)
  rw [swap2 hb.size.le S_good (frame_good ..)] at ha
  rw [← static_slice h hf hb.prime hl hi hp hd hc hg hs] at hf'
  exact ⟨f,hn,hf',hw.trans ha⟩
theorem static_paid {h₀ : ℕ} (hb : SpanBudget C m n) (h : Parent Z₀ false) (hf : PairFull Z₀)
    (hl : Z₀ ≤ C) (hi : ¬ PairFull C) (hz : On G s C Γ) (hr : Clear C G s Γ)
    (pk : Packet G s t h₀) (ht : Tuning P h₀) (hΓ : Γ ⊆ t) (hm : m ≤ 20000) :
    (Γ.card:ℚ) ≤ curveRate m * mixed C [B₂,S] := by
  have hs := positive2 hb.size.le (frame_good 2 2) S_good
  have hm₀ := (hb.lower.trans hb.value).trans hb.order
  rcases Γ.eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero,curveRate];positivity
  obtain ⟨f,hn,he',hw⟩ := static_width hb h hf hl hi hz hr he
  have h₁ := hw.trans hb.jet
  have h₂ : 2*(planeX (fromPair f):ℚ) ≤ mixed C [B₂,S] :=
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℚ) ≤ 2)).trans
      (jet_index (proper1 S_good) hb.size.le)
  have hd : planeX (fromPair f) < p7000 := by
    exact_mod_cast ((h₁.trans hm).trans_lt (show (20000:ℚ) < p7000 by norm_num [p7000]))
  apply (static_plane_count pk ht hΓ hn (pair_excludes f 2 le_rfl)
    ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ hd
    (fun z h' => hz z h' _ he')).trans
  unfold curveRate
  linarith only [mul_le_mul h₁ h₂ (by positivity) hm₀]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectPayment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ J : Ideal R} {P : Phase} {s : K} {F : R}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {k u l g η : ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem graph_vertical (h : Parent Z₀ false) (hf : PairFull Z₀)
    (hp : C.IsPrime) (hd : dim C = 2) (hl : Z₀ ≤ C) (he : pEquation ∈ C)
    (hs : ¬ Nonconstant C 3) (hz : On G s C Γ) :
    (Γ.card:ℚ) ≤ mixed C [B₂,B₁] := by
  have hi : PairFull C := by
    by_contra hi
    have hh := static_drop h hf hp hl hi
    rw [fixed_dimension hp he hs,hd] at hh
    norm_num at hh
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  have hv (z : K) (hx : z ∈ Γ) : point G s z 3 = c := by
    have hh := hz z hx _ hc
    simpa only [map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] using hh
  have ht : Γ.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
    seed_injective G s ((hv x hx).trans (hv y hy).symm))
  have ht' : (Γ.card:ℚ) ≤ 1 := by exact_mod_cast ht
  linarith only [ht',hi.width hp hd,jet_index (proper1 (frame_good 1 1)) hd.le]
def ParentProbe (Z₀ : Ideal R) (F : R) :=
  0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ Z₀
theorem graph_paid (q : PlaneLaw Z₀ F d) (hp : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hx : 1 ≤ planeX F) (ha : planeA F < p7000) (hb : 1 ≤ planeB F)
    (hg : degreeG Z₀ = g) (h₁ : g ≤ 3400) (hj : degreeJ Z₀ ≤ 300000)
    (h₂ : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000) (hp' : ParentProbe Z₀ F)
    (pk : Packet G s t h) (ht : Tuning P h) (hc : Frame P η) (hΓ : Γ ⊆ t)
    (hz : On G s Z₀ Γ) (hr : Clear Z₀ G s Γ)
    (hf : Fare P (depthM Z₀) (depthN Z₀) g (planeX F) (planeY F) k u l) :
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate (depthM Z₀)) (graphArea Z₀) := by
  obtain ⟨L,hL⟩ := proper_cut hp.prime (graph_proper hp.seeds) (show dim Z₀ = 2+1 from hp.size)
  have hfee := ((graph_fee hp.size).trans hg).le
  have hd := depth_order hp.size
  have h₀ := (Nat.cast_nonneg _).trans (depth_height q)
  have hpos := hf.prices hd (h₀.trans ((Dual.slope.le_fee hd).trans hfee))
  have hpos' := (reciprocal_eighth k).trans hpos.2.2
  have hpos'' := (reciprocal_nn k).trans hpos'
  have hw : 0 ≤ curveRate (depthM Z₀) := mul_nonneg (by norm_num) (h₀.trans hd)
  have hm := (depth_global q hp.size (hg.le.trans h₁)).trans (show (3400:ℚ)/θ ≤ 20000 by norm_num [θ])
  have hx' : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  have ha' : 0 ≤ planeHeight F := by unfold planeHeight;positivity
  apply graph_charge hL hp.prime hp.size hp.seeds hz hx' (Nat.cast_nonneg _) ha'
    hpos.2.1 hpos'' hw
  intro C hC Γ' hsub h'
  obtain ⟨hc',hl,he,hs⟩ := hL.has C hC
  have hvac := row_vacant (k:=k) (y:=planeY F) hs.le hx' (Nat.cast_nonneg _) ha'
    hpos.2.1 hpos'' hw
  by_cases hs' : Nonconstant C 3
  · have hb' := graph_span hL hp.prime hp.size hp.seeds hC hs'
      (le_refl _) (show mixed Z₀ [B₂,S,T] ≤ 2*depthM Z₀ by unfold depthM;linarith) hd
    have hr' := hr.weaken hl hsub
    by_cases hi : PairFull C
    · have hu := regular_choice q hp hv hj h₂ hc' hs hs' hl hi he hp'
      obtain ⟨H,Q,b,hX,hY,hA⟩ := law_choice q hp hl hb' (hg.le.trans h₁) ha hi hu
      exact b.charge h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
    have hu := static_paid hb' hp (moving_full q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
    exact ((mul_le_mul_of_nonneg_left hu (reciprocal_nn k)).trans
      (le_add_of_nonneg_left (mul_nonneg hpos'' (positive2 hs.le (frame_good ..) (frame_good ..))))).trans hvac
  have hu := graph_vertical hp (moving_full q hb) hc' hs hl he hs' h'
  exact ((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
    (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn k)
      (mul_nonneg hw (positive2 hs.le (frame_good ..) S_good))))).trans hvac
end Iris71.Geo.Flow
end
end

/- IrisGeoRidge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {f : JetRing} {a b : ℕ}
local notation "v" => MvPolynomial.X
structure Ridge (Z₀ J : Ideal R) : Prop where
  prime : J.IsPrime
  dim_one : dim J = 1
  parent : Z₀ ≤ J
  graph : pEquation ∈ J
  seed : ¬ Nonconstant J 3
  value : ¬ Nonconstant J 0
  slope : ¬ Nonconstant J 1
def ridgeEval (a b : Ω) : JetRing →ₐ[Ω] Polynomial Ω :=
  aeval ![Polynomial.C a,Polynomial.C b,Polynomial.X]
theorem ridge_deriv (a b : Ω) (f : JetRing) :
    ridgeEval a b (pderiv 2 f) = (ridgeEval a b f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [pderiv_C,map_zero,ridgeEval,aeval_C]
    exact (Polynomial.derivative_C).symm
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
      map_mul,Polynomial.derivative_mul]
    have hh : ridgeEval a b (pderiv 2 (v i)) = (ridgeEval a b (v i)).derivative := by
      fin_cases i <;> simp [pderiv_X,ridgeEval]
    rw [hh];ring
theorem Ridge.third (q : Ridge Z₀ J) : Nonconstant J 2 := by
  obtain ⟨i,hi⟩ := some_varies q.prime (by rw [q.dim_one];decide)
  fin_cases i
  · exact (q.value hi).elim
  · exact (q.slope hi).elim
  · exact hi
  · exact (q.seed hi).elim
  exact (graph_fourth q.graph q.seed hi).elim
theorem Ridge.cut (q : Ridge Z₀ J) (hf : JetLaw Z₀ f b a) :
    pderiv 2 f ∈ jetIdeal J := by
  let : J.IsPrime := q.prime
  let φ := geomPoint J
  have hφ (x : R) : x ∈ J ↔ φ x = 0 := by
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (fun I => x ∈ I) (ker_geomPoint J).symm)
  obtain ⟨u,hu⟩ := not_forall_not.mp q.value
  obtain ⟨w,hw⟩ := not_forall_not.mp q.slope
  rw [hφ,map_sub,sub_eq_zero] at hu hw
  let ψ := Polynomial.aeval (R:=Ω) (φ (v 2))
  have hh : φ.comp fromJet = ψ.comp (ridgeEval u w) := by
    ext i
    unfold ψ
    rw [AlgHom.comp_apply,fromJet,rename_X,AlgHom.comp_apply,ridgeEval,aeval_X]
    fin_cases i
    · change φ (v 0) = Polynomial.aeval _ (Polynomial.C u)
      rw [Polynomial.aeval_C]
      exact hu.trans (φ.commutes u)
    · change φ (v 1) = Polynomial.aeval _ (Polynomial.C w)
      rw [Polynomial.aeval_C]
      exact hw.trans (φ.commutes w)
    change φ (v 2) = Polynomial.aeval _ Polynomial.X
    rw [Polynomial.aeval_X]
  have he (g : JetRing) : g ∈ jetIdeal J ↔ ridgeEval u w g = 0 := by
    change fromJet g ∈ J ↔ _
    rw [hφ,show φ (fromJet g) = ψ (ridgeEval u w g) from DFunLike.congr_fun hh g]
    exact ⟨transcendental_iff.mp (coordinate_trans hφ q.third) _,fun h => by rw [h,map_zero]⟩
  rw [he,ridge_deriv,(he _).mp (q.parent hf.mem),map_zero]
end Iris71.Geo.Flow
end
end

/- IrisGeoRidgeArea -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
variable {Z₀ J : Ideal R} {f : JetRing} {a b d : ℕ} {F : R} {W : Ideal JetRing}
local notation "std" => standard (Fin 3) Ω
theorem jet_width (f : JetRing) : planeX (fromJet f) = f.totalDegree := by
  rw [planeX,jet_weight,wt,totalDegree]
  apply Finset.sup_congr rfl
  intro m hm
  change m 0+m 1+m 2 = m.degree
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_succ,Fin.sum_univ_two]
  exact add_assoc _ _ _
theorem static_width_bound (f : JetRing) :
    Link.c θ*f.totalDegree ≤ staticFee slots (fromJet f) := by
  rw [staticFee,area_formula,← jet_width,planeX]
  apply le_add_of_le_of_nonneg
  · exact le_of_eq (by norm_num [Link.c,θ])
  positivity
theorem jet_size (hf : JetLaw Z₀ f b a) (hi : 0 < degreeI Z₀) :
    (f.totalDegree:ℚ) ≤ degreeI Z₀ / Link.c θ := by
  have hp : 0 < b := by
    by_contra! hb
    rw [hf.degreeI_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
    exact lt_irrefl _ hi
  apply (le_div_iff₀ (Link.c_pos Dual.slope)).mpr
  rw [mul_comm,hf.degreeI_eq]
  exact (static_width_bound f).trans (le_mul_of_one_le_left (area_pos ..) (by exact_mod_cast hp))
theorem last_positive (hf : JetLaw Z₀ f b a) (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F) :
    0 < degreeOf 2 f := by
  by_contra! h₀
  have hw : degreeOf 2 (fromJet f) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) f) = 0
    rw [degreeOf_rename_of_injective jet_inj]
    exact Nat.eq_zero_of_le_zero h₀
  have hh := var_dvd 4 ((q.test _ hw).mp hf.mem) hf.prime.ne_zero
  rw [(fixed_jet f).2] at hh
  exact (not_le_of_gt hb) hh
theorem static_partial (hf : JetLaw Z₀ f b a) (hw : 0 < degreeOf 2 f)
    (hd : f.totalDegree < p7000) : pderiv 2 f ∉ jetIdeal Z₀ ∧ (pderiv 2 f).totalDegree ≤ f.totalDegree := by
  have hn : pderiv 2 f ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (nat_ne hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
  have ht := partial_smaller hn
  rw [hf.equation,Ideal.mem_span_singleton]
  exact ⟨fun h => ht.not_ge (totalDegree_le_of_dvd_of_isDomain h hn),ht.le⟩
theorem jet_line_pos (hp : W.IsPrime) (hd : dim W = 1) : 1 ≤ mixed W [std] := by
  have hh := deg_positive hp.ne_top (standard_good (Fin 3) Ω) (standard_ample _ _)
  rw [deg,hd,List.replicate_succ,List.replicate_zero,mixed] at hh
  have ht : 0 < symbol W [std] := by exact_mod_cast hh
  unfold mixed
  exact_mod_cast (show 1 ≤ symbol W [std] by omega)
theorem static_area (h : Parent Z₀ false) (hf : JetLaw Z₀ f b a) :
    mixed (jetIdeal Z₀) [std,std] = f.totalDegree := by
  have ht := ordinary_deg (jetIdeal Z₀)
  have hd : dim (jetIdeal Z₀) = 2 := h.jets
  have hn : f ≠ 0 := fun e => hf.prime.ne_zero (by rw [e,map_zero])
  rw [deg,hd,List.replicate_succ,List.replicate_succ,List.replicate_zero,hf.equation,
    affineDegree_span_singleton hn] at ht
  rw [hf.equation];exact ht
theorem static_lines {L : List (Ideal JetRing)} (h : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hL : Divisor (jetIdeal Z₀) (pderiv 2 f) 1 L) (ht : (pderiv 2 f).totalDegree ≤ f.totalDegree) :
    (L.map (fun W => mixed W [std])).sum ≤ (f.totalDegree:ℚ)^2 := by
  have hd : dim (jetIdeal Z₀) = 2 := h.jets
  have hv := standard_good (Fin 3) Ω
  have hl : ProperList [std] := by simpa [ProperList] using hv
  have hm : pderiv 2 f ∈ std^f.totalDegree := by
    rw [standard_pow,mem_restrictTotalDegree];exact ht
  have hh := hL.globals [std] _ hl rfl (hv.pow _) hm
  rw [mixed_pow hl hd.le hv,static_area h hf,← sq] at hh
  exact hh
end Iris71.Geo.Flow
end
end

/- IrisGeoRidgeCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {Z₀ J J' : Ideal R} {f : JetRing} {a b : ℕ}
variable {G : Decoders} {s x y : K} {Γ t : Finset K} {h : ℕ} {P : Phase}
local notation "std" => standard (Fin 3) Ω
local notation "v" => MvPolynomial.X
def ridgeSamples (Z₀ : Ideal R) (G : Decoders) (s : K) (Γ : Finset K) : Finset K :=
  Γ.filter (fun z => ∃ J, Ridge Z₀ J ∧ atPrime G s J z)
def ridgeOn (Z₀ : Ideal R) (G : Decoders) (s : K) (Γ : Finset K) (W : Ideal JetRing) : Finset K :=
  Γ.filter (fun z => ∃ J, Ridge Z₀ J ∧ atPrime G s J z ∧ jetIdeal J = W)
theorem clear_rest (Z₀ : Ideal R) (G : Decoders) (s : K) (Γ : Finset K) :
    Clear Z₀ G s (Γ \ ridgeSamples Z₀ G s Γ) := by
  intro J hj hd hl hs he z hz ha
  by_contra! hn
  exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,J,
    ⟨hj,hd,hl,he,hs,hn.1,hn.2⟩,ha⟩)
theorem Ridge.common (q : Ridge Z₀ J) (hx : atPrime G s J x) (hy : atPrime G s J' y)
    (he : jetIdeal J = jetIdeal J') : point G s x 0 = point G s y 0 := by
  obtain ⟨c,hc⟩ := not_forall_not.mp q.value
  have hh : v 0 - MvPolynomial.C c ∈ jetIdeal J := by
    rw [jetIdeal,Ideal.mem_comap,map_sub,rename_X,rename_C];exact hc
  rw [he,jetIdeal,Ideal.mem_comap,map_sub,rename_X,rename_C] at hh
  have hv := hx _ hc
  have hw := hy _ hh
  simp only [map_sub,aeval_X,aeval_C,sub_eq_zero] at hv hw
  exact hv.trans hw.symm
theorem ridge_single (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t)
    (Z₀ : Ideal R) (W : Ideal JetRing) : (ridgeOn Z₀ G s Γ W).card ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := pk.input ht.low ht.high
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx₀,J,q,hx₁,hx₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy₀,J',_,hy₁,hy₂⟩ := Finset.mem_filter.mp hy
  have hh := q.common hx₁ hy₁ (hx₂.trans hy₂.symm)
  exact Quartz71.Curve.decoder_inj hp Quartz71.Curve.value (hΓ hx₀) (hΓ hy₀)
    ((algebraMap BaseField Ω).injective hh)
theorem ridge_bound (hp : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hw : 0 < degreeOf 2 f) (hd : f.totalDegree < p7000)
    (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    ((ridgeSamples Z₀ G s Γ).card:ℚ) ≤ (f.totalDegree:ℚ)^2 := by
  obtain ⟨hn,hm⟩ := static_partial hf hw hd
  have hd₀ : dim (jetIdeal Z₀) = 1+1 := hp.jets
  obtain ⟨L,hL⟩ := proper_cut (hp.prime.comap fromJet) hn hd₀
  apply le_trans _ (static_lines hp hf hL hm)
  rw [← one_mul ((ridgeSamples Z₀ G s Γ).card:ℚ)]
  apply list_count (f:=ridgeOn Z₀ G s Γ) _ zero_le_one
  · intro W hW
    obtain ⟨hw,_,_,hd'⟩ := hL.has W hW
    rw [one_mul]
    exact le_trans (by exact_mod_cast ridge_single pk ht hΓ Z₀ W) (jet_line_pos hw hd')
  intro z hz
  obtain ⟨hz',J,q,hj⟩ := Finset.mem_filter.mp hz
  have hi := (fixed_dimension q.prime q.graph q.seed).trans q.dim_one
  exact ⟨jetIdeal J,hL.full _ (q.prime.comap fromJet) (fun _ h => q.parent h)
    (q.cut hf) hi,Finset.mem_filter.mpr ⟨hz',J,q,hj,rfl⟩⟩
theorem clear_samples (hp : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hw : 0 < degreeOf 2 f) (hi : 0 < degreeI Z₀) (hu : degreeI Z₀ ≤ 18000)
    (pk : Packet G s t h) (ht : Tuning P h) (hΓ : Γ ⊆ t) :
    ∃ Γ' ⊆ Γ, Clear Z₀ G s Γ' ∧
      (Γ.card:ℚ) ≤ (Γ':Finset K).card + (degreeI Z₀ / Link.c θ)^2 := by
  have hj := jet_size hf hi
  have hd : f.totalDegree < p7000 := by
    have he := hj.trans (div_le_div_of_nonneg_right hu (Link.c_pos Dual.slope).le)
    exact_mod_cast he.trans_lt (show (18000:ℚ)/Link.c θ < p7000 by norm_num [Link.c,θ,p7000])
  have hh := (ridge_bound hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
  refine ⟨_,Finset.sdiff_subset,clear_rest Z₀ G s Γ,?_⟩
  have ha : ridgeSamples Z₀ G s Γ ⊆ Γ := Finset.filter_subset _ _
  have he := congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add (le_refl _) hh)
end Iris71.Geo.Flow
end
end

/- IrisGeoDebit -/
section
namespace Iris71.Geo
open Iris71.Dual
def debit (ρ : Entry) : ℚ :=
  550000*(ρ.G/θ)^2 + (ρ.I/Link.c θ)^2 + 4*(ρ.R/Link.c θ)^2 +
    12*(Census.p*ρ.I+ρ.R)/(2*Plane.a θ) + 100000000*(ρ.G+ρ.H+ρ.J)
end Iris71.Geo
end

/- AtlasInside71 -/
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
variable [Infinite F]
variable {g : ℚ}
omit [Fintype σ] [Fintype τ] [Infinite F] in
theorem height_anti (hu : 0 < Λ) (N : Net K σ) (π : A →ₐ[K] B) (h : J ≤ P) :
    height N π Λ P ≤ height N π Λ J :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (N.anti (Ideal.comap_mono h))) hu.le
theorem Clocked.inside (H : Clocked N π D Λ) (hW : 0 < W) (hD : Good D)
    (hp : P.IsPrime) (hd : dim P = j) (hj : j ≤ n) (hdim : Fintype.card τ = n)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ W n (L i) (z i) (q i) (k i) (low i))
    (hc : ∀ i ∈ U, ∃ m : ℕ, ∃ Q : Probe N π (L i) n m,
      q i * W / Λ^(n-k i) * m ≤ deg (L i) D ∧ g ≤ Q.T.mass j P)
    (hh' : ∀ i ∈ U, ∀ u < n, k i ≤ u → z i ≤ low i (u+1))
    (hy : ∀ i ∈ U, low i n ≤ height N π Λ P) (ha : ∀ i ∈ U, z i ≤ a) :
    (∑ i ∈ U, rise a (z i) (low i) (q i) (k i) j) * W / Λ^(n-j) * g ≤ deg P D := by
  choose m Q hm using fun i : U => hc i i.property
  have hr := make_route (U:=U.attach) (z:=fun i => z i) (low:=fun i => low i) Q H.unit hW hD H.cap
    (fun i _ k _ h => Subtype.ext (hn i i.property k k.property h))
    (fun i _ => (hh i i.property).ceiling)
    (by
      intro i _ J hJ hlt hs
      rcases hs.lt_or_eq with hs|hs
      · exact (hh i i.property).depth J hJ hlt hs
      have he := prime_eq_of_dim (show (⊥ : Ideal B).IsPrime from inferInstance) hJ.ne_top bot_le
        (by rw [dim_zero_ideal,hdim,hs])
      rw [hs,←he]
      exact (hy i i.property).trans (height_anti H.unit N π bot_le))
  have hu : BaseRates U.attach (fun i => (Q i).T) D Λ W n
      (fun i => z i) (fun i => low i) (fun i => q i) (fun i => k i) := by
    refine ⟨fun i _ => (hh i i.property).nonneg,?_,?_,fun i _ => hh' i i.property⟩
    · intro i _;rw [(Q i).center];exact (hh i i.property).size
    intro i _
    rw [(Q i).center]
    have ht := (Q i).bound
    rw [(hh i i.property).size] at ht
    refine le_trans (mul_le_mul_of_nonneg_left ht ?_) (hm i).1
    exact div_nonneg (mul_nonneg (hh i i.property).nonneg hW.le) (pow_pos H.unit _).le
  rw [← Finset.sum_attach,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
  refine le_trans ?_ (hr.cut hp hd hj (hu.rates (fun i _ => ha i i.property)))
  apply sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hm i).2 (div_nonneg (mul_nonneg
    (hu.gain_nonneg hi (ha i i.property) hj) hW.le) (pow_pos H.unit _).le)
end Atlas71.Multi
end
end

/- AtlasSingle71 -/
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
variable [Infinite F]
variable {g : ℚ}
theorem Clocked.single (H : Clocked N π D Λ) (hD : Good D) (hE : Good E)
    (hp : P.IsPrime) (hd : dim P = j+1) (hm : (0:ℚ) < m)
    (hg : 0 ≤ g) (hy : 0 ≤ x) (ha : a+x ≤ height N π Λ P)
    (hn : Set.InjOn L U) (hh : ∀ i ∈ U, dim (L i) = j)
    (hc : ∀ i ∈ U, ∃ Q : Probe N π (L i) n m, g ≤ Q.T.mass (j+1) P)
    (ht : ∀ i ∈ U, height N π Λ (L i) ≤ a)
    (he : ∀ i ∈ U, q i = deg (L i) E) :
    (∑ i ∈ U, q i) * x * Λ * g ≤ mixed P (D :: List.replicate j E) * m := by
  choose Q hQ using fun i : U => hc i i.property
  let t := N.top (P.comap π)
  have hbound := N.top_le (P.comap π)
  obtain ⟨f,hf,h₀⟩ := N.witness hp le_rfl
  have hfi : π f ∈ panel N π t := change_enlarged F hf
  obtain ⟨S,hS⟩ := proper_cut hp h₀ hd
  have hsz := fun I hI => (hS.has I hI).2.2.2
  have htot : fee E S ≤ mixed P (D :: List.replicate j E) := by
    rw [fee_eq hsz]
    exact hS.globals _ D (ProperList.replicate hE j) (List.length_replicate ..) hD (H.cap t hbound hfi)
  rw [← div_le_iff₀ hm,← Finset.sum_attach,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,
    div_eq_mul_inv,Finset.sum_mul]
  refine le_trans (collect (T:=fun i : U => (Q i).T) (v:=fun i => q i/(m:ℚ)) hE
    (fun I hI => ⟨(hS.has I hI).1,hsz I hI⟩) ?_ ?_ ?_ ?_) htot
  · intro i _
    rw [(Q i).center]
    exact hh i i.property
  · intro i _ k _ h
    dsimp only at h
    rw [(Q i).center,(Q k).center] at h
    exact Subtype.ext (hn i.property k.property h)
  · intro i _
    rw [(Q i).center]
    have hb := (Q i).bound
    rw [hh i i.property] at hb
    rw [he i i.property]
    exact (mul_le_mul_of_nonneg_left hb (div_nonneg (deg_nonneg hE _) hm.le)).trans
      (div_mul_cancel₀ _ hm.ne').le
  intro i _
  have hn' : 0 ≤ q i := by rw [he i i.property];exact deg_nonneg hE _
  have hg' : x*Λ ≤ ((t-N.top ((L i).comap π):ℕ):ℚ) := by
    rw [← le_div_iff₀ H.unit]
    have hu := division_gap H.unit ha (ht i i.property)
    rw [add_sub_cancel_left] at hu
    exact hu
  have hb := hS.germs (Q i).T _ ((Q i).level _ hbound _ hfi)
  rw [show q i*x*Λ*g*(m:ℚ)⁻¹ = q i/m * (x*Λ*g) by ring]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul hg' (hQ i) hg (Nat.cast_nonneg _)).trans hb)
    (div_nonneg hn' hm.le)
end Atlas71.Multi
end
end

/- AtlasFamily71 -/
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
theorem cash_eq (hr : 0 ≤ r) (hk : k ≤ 1) :
    rise (z+r) (baseTime z b k) (childFloor (z+r) z s r) x k 2 = share b k r x := by
  interval_cases k <;> simp [rise,baseTime,childFloor,min_eq_right (show z ≤ z+r by linarith),share]
    <;> ring
theorem W_positive : (0:ℚ) < p.W := by
  rw [p.W_expr]
  have := p.β_pos
  have := Dual.V_pos
  positivity
theorem mass_positive (hs : ScaleEq G C E) (axis : Bool) :
    (0:ℚ) < normal2 axis G C := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have hg := hs.large
  cases axis <;> simp only [normal2,Bool.false_eq_true,if_false,if_true,Nat.cast_mul,hs.ratio] <;> positivity
theorem inside (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 ≤ s) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hF : Clocked N p.π p.D (unitC C))
    (hP : Parent P axis) (ha : z+r ≤ age N C P)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b r)
    (hh : ∀ i ∈ U₀, P ≤ M i) :
    (∑ i ∈ U₀, p.payment E b r (M i) (d₀ i)) ≤ p.actual E axis P / (E*Dual.V) := by
  have hi := p.ind hP.prime hP.seeds
  have hd : dim (p.image P) = 2 := Nat.succ.inj ((p.dimension hP.prime hi).trans hP.size)
  have hz (i : ι) : baseTime z b (d₀ i) ≤ z := by unfold baseTime;split <;> linarith
  have he := hF.inside (W:=p.W) (a:=z+r) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    (z:=fun i => baseTime z b (d₀ i)) (low:=fun _ => childFloor (z+r) z s r)
    (g:=normal2 axis G C) p.W_positive (padded_good ..) (p.prime hP.prime hi) hd
    (by decide) (Fintype.card_fin _) (p.child_compare hn hp)
    (fun i h => p.site_child q hs (hp i h) (ht i h) (z+r))
    (by
      intro i h
      obtain ⟨Q,hQ⟩ := p.child_probe q (hp i h)
      exact ⟨_,Q,(p.weight_child hs (hp i h)).le,p.parent_mass q hP (hp i h) (hh i h) hQ⟩)
    (by
      intro i h j hj _
      apply (hz i).trans
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by
      intro i h
      rw [p.height_eq hP.prime hi]
      exact ha) (fun i _ => (hz i).trans (by linarith))
  have hfix : (∑ i ∈ U₀, rise (z+r) (baseTime z b (d₀ i)) (childFloor (z+r) z s r)
      (p.cost E (M i) (d₀ i)) (d₀ i) 2) = ∑ i ∈ U₀, p.payment E b r (M i) (d₀ i) :=
    sum_congr rfl (fun i h => cash_eq hr (hp i h).small)
  rw [hfix,←p.weight_parent hs hP] at he
  exact (le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (pow_pos hs.fac 2)).mp
    (le_of_mul_le_mul_right he (mass_positive hs axis))) p.W_positive)
end Pane
end Iris71.Geo
end
end

/- AtlasStated71 -/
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
def live (I : Finset κ) (M : κ → Ideal R) := I.filter fun i => M i ≠ ⊥
structure Stated (N : Net Ω (Fin 5)) (C : ℕ) (E s : ℚ)
    (P : Ideal R) (axis : Bool) (ρ : Entry) : Prop where
  basic : ρ.Basic
  zero : P = ⊥ → ρ.family = .base ∧ ρ.G = 0 ∧ ρ.H = 0 ∧ ρ.J = 0
  parent : P ≠ ⊥ → Parent P axis
  early : P ≠ ⊥ → Early N C P (val 250000) s ρ.t
  degree : P ≠ ⊥ → ρ.G = baseLens.bill E axis P
  height : P ≠ ⊥ → ρ.H = firstPane.actual E axis P
  reverse : P ≠ ⊥ → ρ.J = secondPane.actual E axis P
  front : ρ.G/2 ≤ ρ.H
  required : ρ.family ≠ .base → smallFront*ρ.H ≤ ρ.N ∧ smallBack*ρ.J ≤ ρ.N
  kind : Classified ρ.family P
structure Board (N : Net Ω (Fin 5)) (C : ℕ) (E s : ℚ)
    (U₀ : Finset κ) (M : κ → Ideal R) (ax : κ → Bool) (u : κ → Entry) : Prop where
  has : ∀ i ∈ U₀, Stated N C E s (M i) (ax i) (u i)
  inj : Set.InjOn M (live U₀ M)
theorem extend_coarse {S₀ : ℚ} (h : CoarseSource rows z s S₀ B₀ w t)
    (he : ∀ i ∈ B₀, w i = count i) (hz : ∀ i ∈ U₀, i ∉ B₀ → count i = 0)
    (hn : ∀ i ∈ U₀, 0 ≤ count i) : CoarseSource rows z s S₀ U₀ count t := by
  refine ⟨hn,h.start,h.gap,?_⟩
  intro I hI hm i hi hr ht
  have hsum (g : κ → ℚ) : (∑ j ∈ I ∩ B₀, w j*g j) = ∑ j ∈ I, count j*g j := by
    refine Eq.trans (sum_congr rfl (g:=fun j => count j*g j) (fun j hj => ?_)) ?_
    · rw [he j (mem_inter.mp hj).2]
    exact sum_subset inter_subset_left (by
      intro j hj hn'
      rw [hz j (hI hj) (fun h => hn' (mem_inter.mpr ⟨hj,h⟩)),zero_mul])
  have hw : 0 < ∑ j ∈ I ∩ B₀, w j := by
    have he' := hsum (fun _ => 1)
    simp only [mul_one] at he'
    rwa [he']
  obtain ⟨P,hP⟩ := h.layer _ inter_subset_right hw i hi hr ht
  refine ⟨P,?_⟩
  unfold parentDebit at *
  rw [hsum] at hP
  exact hP
theorem Board.coarse (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab) (l : Pane)
    (hF : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hw : ∀ i ∈ U₀, 0 ≤ w i)
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → w i = l.actual E (ax i) (M i))
    (hz : ∀ i ∈ U₀, M i = ⊥ → w i = 0) :
    CoarseSource tab (val 250000) (val p.gap) (p.G.E*p.G.V) U₀ w (fun i => (u i).t) := by
  rw [ss.recipe.G.heavy,ss.recipe.G.volume]
  have hp (i) (hi : i ∈ live U₀ M) := h.has i (mem_filter.mp hi).1
  have hn (i) (hi : i ∈ live U₀ M) : M i ≠ ⊥ := (mem_filter.mp hi).2
  have hc := l.coarse (f:=ax) (t:=fun i => (u i).t) ss.weights ss.scale (Dual.val_nn _)
    ss.recipe.gap hF h.inj (fun i hi => (hp i hi).parent (hn i hi))
    (fun i hi => (hp i hi).early (hn i hi)) (fun i hi => (hp i hi).basic.time)
  refine extend_coarse hc (fun i hi => (ha i (mem_filter.mp hi).1 (hn i hi)).symm) ?_ hw
  exact fun i hi h' => hz i hi (by by_contra hn;exact h' (mem_filter.mpr ⟨hi,hn⟩))
end Iris71.Geo
end
end

/- AtlasSurfaceN71 -/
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
local instance : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
theorem Surface.degree_base (hj : Surface J) :
    deg (J.map (generic slots Ω)) baseBox = surfaceN J := by
  have hd := generic_dimension slots hj.prime (independent_slots hj.seeds)
  rw [hj.size,Fintype.card_fin] at hd
  rw [deg,show dim (J.map (generic slots Ω)) = 0 by omega,List.replicate_zero]
  exact (mixed_slots hj.prime hj.seeds (l:=[]) (by simp [ProperList]) hj.size.le).symm
theorem count_cancel (hs : ScaleEq G C E) (h :
    x*r*unitC C*normal2 axis G C ≤ 88024*degreeG P * ((C*C*G:ℕ):ℚ)) :
    x*r ≤ multiplier axis E * degreeG P := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have hm := Pane.mass_positive hs axis
  apply le_of_mul_le_mul_right _ (show 0 < unitC C*normal2 axis G C from mul_pos hs.fac hm)
  rw [←mul_assoc]
  refine h.trans_eq ?_
  push_cast
  rw [hs.ratio,Atlas71.Physical.factor]
  linear_combination -(88024*C*degreeG P)*hs.mass axis
theorem Survey.surfaceN_bound (ss : Survey N G C E p tab)
    (hp : Parent P axis) (hj : Surface J) (h₀ : 0 ≤ r) (ht : z+r ≤ age N C P)
    (hu : age N C J ≤ z) (he : P ≤ J) :
    surfaceN J * r ≤ multiplier axis E * degreeG P := by
  let π := generic slots Ω
  have hP := baseLens.prime hp
  have hdim : dim (P.map π) = 0+1 := baseLens.dim_eq hp
  have hp' := baseLens.center hp
  have hJ := generic_prime slots hj.prime (independent_slots hj.seeds)
  have hd := generic_dimension slots hj.prime (independent_slots hj.seeds)
  rw [hj.size,Fintype.card_fin] at hd
  have hc : dim (J.map π) = 0 := by unfold π;omega
  have ht' : z+r ≤ height N π (unitC C) (P.map π) := by
    change z+r ≤ height N baseLens.π _ (baseLens.image P)
    rw [height,hp'];exact ht
  have hu' : height N π (unitC C) (J.map π) ≤ z := by
    rw [height,show (J.map π).comap π = J from hJ.2]; exact hu
  have q := ss.weights
  have hx := q.two (restricted slots Ω) hJ.1 (by rw [hJ.2];exact hj.light)
    (by rw [hJ.2,hj.size];decide) (r:=2) (n:=3) (by rw [hJ.2,hj.size];exact congrArg (·+2) hc) rfl
  rw [hJ.2,hj.size,show 3-2=1 by decide,pow_one] at hx
  obtain ⟨Q,hQ⟩ := hx
  have hr := hQ (P.map π) hP (Ideal.map_mono he)
    (by change dim ((baseLens.image P).comap baseLens.π) = _;rw [hp',hp.size,hdim]) (by omega)
  change ∀ a, NormalFloor ((baseLens.image P).comap baseLens.π) N.w
    (dim (P.map π)+2) a → (a:ℚ) ≤ Q.T.mass (dim (P.map π)) (P.map π) at hr
  rw [hp',hdim] at hr
  have hm := hr _ (q.floor hp)
  have hG : (0:ℚ) < G := ss.scale.ratio.symm ▸ mul_pos ss.scale.large (Nat.cast_pos.mpr ss.scale.pos)
  have hC := q.pos
  have h := ss.base.clock.single (U:=univ (α:=Unit)) (L:=fun _ => J.map π) (q:=fun _ => surfaceN J)
    (m:=C*C*G) (E:=baseBox) (n:=3) (padded_good ..) (padded_good ..)
    hP hdim (by push_cast;positivity) (Pane.mass_positive ss.scale axis).le h₀ ht'
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hc) (fun _ _ => ⟨Q,hm⟩)
    (fun _ _ => hu') (fun _ _ => hj.degree_base.symm)
  have h' := degree_base hp
  rw [deg,show dim (P.map (generic slots Ω)) = 0+1 from hdim] at h'
  apply count_cancel ss.scale
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul,List.replicate_zero] using
    h.trans_eq (congrArg (fun x : ℚ => x * ((C*C*G:ℕ):ℚ)) h')
end Iris71.Geo
end
end

/- AtlasAmplify71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "Gm" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m R r D' W' : ℕ}
variable {τ F : Type} [Field F] [Algebra K F]
local notation "B" => MvPolynomial τ F
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {P Q : Ideal (MvPolynomial τ F)}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable {y z : MvPolynomial τ F}
variable {α' β' : (τ →₀ ℕ) → ℕ}
theorem amplify_num (h : R*D < r*(D'+1)) (hq : r*(D+m) < q) :
    (q*R/r+1)*D+m < q*(D'+1) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=r)
  calc
    _ = (r*(q*R/r))*D + r*(D+m) := by ring
    _ < (q*R)*D + q := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)) hq
    _ = q*(R*D+1) := by ring
    _ ≤ q*(r*(D'+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
theorem amplify_choose (hp : 1 < p) (ha : R*D < r*(D'+1)) (hb : R*W < r*(W'+1))
    (m : ℕ) : ∃ n k : ℕ, (p^n-1)*R < k*r ∧ k*D+m < p^n*(D'+1) ∧ k*W+m < p^n*(W'+1) := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at ha;omega
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (r*(D+m)) (r*(W+m))) hp
  refine ⟨n,p^n*R/r+1,?_,amplify_num ha ((le_max_left _ _).trans_lt hn),
    amplify_num hb ((le_max_right _ _).trans_lt hn)⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_right R (Nat.sub_le _ _))
  exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
theorem wt_unit_mul (hz : IsUnit g) (α : (σ →₀ ℕ) → ℕ) (f : A) : wt α (f*g) ≤ wt α f := by
  obtain ⟨c,_,rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hz
  apply Finset.sup_le
  intro a ha
  rw [mem_support_iff,mul_comm,coeff_C_mul] at ha
  exact le_sup (f:=α) (mem_support_iff.mpr (right_ne_zero_of_mul ha))
theorem Restriction.clear_pow (hπ : Restriction π) (hq : 0 < q) (x : B) :
    ∃ a b : A, π a = x * (π b)^q ∧ IsUnit (π b) := by
  obtain ⟨a,b,he,hu⟩ := hπ.2 x
  refine ⟨a*b^(q-1),b,?_,hu⟩
  rw [map_mul,he,map_pow,mul_assoc,← pow_succ',Nat.sub_add_cancel hq]
variable [Fintype σ] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
variable {ι : Type} [Fintype ι] [Fintype τ]
variable {e : (τ ⊕ ι) ≃ σ}
local notation "π₀" => generic e K
local notation "F₀" => Param K ι
theorem Solves.bound (hw : ∀ i, 0 < w i) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ))
    (ha : ∀ a b, α' (a+b) = α' a + α' b) (hb : ∀ a b, β' (a+b) = β' a + β' b)
    {P : Ideal (MvPolynomial τ (Param K ι))}
    (hc : ChartAt (generic e K).toRingHom (branch δ w) P)
    (hl : (p^n-1)*∑ i ∈ uᶜ, w i < t)
    (hf : covered α' β' D W (orderIdeal (generic e K).toRingHom (branch δ w) hc t) (π₀ (f^(p^n))))
    (hα : D < p^n*(D'+1)) (hβ : W < p^n*(W'+1)) :
    ∃ z b : A, f*b-z ∈ RingHom.ker δ ∧ IsUnit (π₀ b) ∧
      wt α' (π₀ z) ≤ D' ∧ wt β' (π₀ z) ≤ W' := by
  obtain ⟨x,hx,hu,hv⟩ := hf
  obtain ⟨a,b,he,hh⟩ := (restricted e K).clear_pow (pow_pos (Fact.out : Nat.Prime p).pos n) x
  have ho : WOrd w (atImage δ) (original L ((f*b)^(p^n)-a)) t := by
    apply order_back (restricted e K) hw hc
    rw [map_sub,mul_pow,map_mul,map_pow (generic e K) b,he,← sub_mul]
    exact Ideal.mul_mem_right _ _ hx
  have hd₁ := (wt_unit_mul (hh.pow (p^n)) α' x).trans hu
  have hd₂ := (wt_unit_mul (hh.pow (p^n)) β' x).trans hv
  rw [← he,wt_generic] at hd₁ hd₂
  have ke : ∀ d a, keep e (d+a) = keep e d + keep e a := by intros;ext;simp
  obtain ⟨z,hz,h₁,h₂⟩ := h.extract hw hd
    (α:=fun d => α' (keep e d)) (β:=fun d => β' (keep e d))
    (fun a b => by rw [ke,ha]) (fun a b => by rw [ke,hb]) ho hl
    (hd₁.trans_lt hα) (hd₂.trans_lt hβ)
  exact ⟨z,b,hz,hh,by rwa [wt_generic],by rwa [wt_generic]⟩
end Atlas71.Multi
end
end

/- AtlasCartier71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "Gm" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m R r D' W' : ℕ}
variable {τ F : Type} [Field F] [Algebra K F]
local notation "B" => MvPolynomial τ F
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {P Q : Ideal (MvPolynomial τ F)}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable {y z : MvPolynomial τ F}
variable {α' β' : (τ →₀ ℕ) → ℕ}
variable [Fintype σ] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
variable {ι : Type} [Fintype ι] [Fintype τ]
variable {e : (τ ⊕ ι) ≃ σ}
local notation "π₀" => generic e K
local notation "F₀" => Param K ι
variable {N : Net K σ}
omit [Fintype σ] [Fintype τ] [Fintype ι] [Fact p.Prime] [IsAlgClosed K] [CharP K p] in
theorem Restriction.covered (hπ : Restriction π)
    (h : ∀ f : A, ∃ z b : A, f*b-z ∈ P.comap π ∧ IsUnit (π b) ∧
      wt α' (π z) ≤ D' ∧ wt β' (π z) ≤ W') (x : B) : covered α' β' D' W' P x := by
  obtain ⟨f,b,he,hb⟩ := hπ.2 x
  obtain ⟨z,c,hz,hc,h₁,h₂⟩ := h f
  obtain ⟨a,ha⟩ : ∃ a : B, (π b * π c) * a = 1 := isUnit_iff_exists_inv.mp (hb.mul hc)
  have hu : IsUnit a := isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans ha⟩
  refine ⟨π z * a,?_,(wt_unit_mul hu _ _).trans h₁,(wt_unit_mul hu _ _).trans h₂⟩
  have hh := P.mul_mem_right a (show π (f*c-z) ∈ P from hz)
  rw [map_sub,map_mul,he,sub_mul,mul_assoc x, mul_assoc x,ha,mul_one] at hh
  exact hh
theorem Net.cartier (N : Net K σ) (hv : N.Valid p) (ht : t ≤ N.T)
    (ha : ∀ a b, α' (a+b) = α' a + α' b) (hb : ∀ a b, β' (a+b) = β' a + β' b)
    (hs : ∀ f ∈ N.V t, wt α' (π₀ f) ≤ D ∧ wt β' (π₀ f) ≤ W)
    {P : Ideal (MvPolynomial τ (Param K ι))} (hp : P.IsPrime) (h₀ : dim P = 0)
    (he : RingHom.ker δ = P.comap π₀)
    (h : Solves δ N.w u) (hd : u.card = dim (RingHom.ker δ))
    (hi : ∀ M : Ideal A, M.IsPrime → M < RingHom.ker δ → t ≤ N.top M)
    (hα : (∑ i ∈ uᶜ, N.w i)*D < (t-N.top (RingHom.ker δ))*(D'+1))
    (hβ : (∑ i ∈ uᶜ, N.w i)*W < (t-N.top (RingHom.ker δ))*(W'+1))
    (x : MvPolynomial τ F₀) : covered α' β' D' W' P x := by
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hπ := restricted e K
  have hc := hπ.chart N.bound hp he
  have hh := N.pinned hπ (P:=P) (t:=t) (by rwa [← he])
  obtain ⟨m,hm⟩ := lift_pin ha hb (D:=D) (W:=W) (by rintro _ ⟨f,hf,rfl⟩;exact hs f hf) hp h₀ hh
  obtain ⟨n,k,hk,hu,hw⟩ := amplify_choose (Fact.out : Nat.Prime p).one_lt hα hβ m
  let l := k*(t-N.top (RingHom.ker δ))
  have hl := sup_le (order_power hc (N.order_image hc hv ht) k) (order_depth hc l)
  apply hπ.covered _ x
  rw [← he]
  intro f
  apply h.bound N.bound hd ha hb hc hk _ hu hw
  obtain ⟨z,hz,h₁,h₂⟩ := hm k l (π₀ (f^(p^n)))
  exact ⟨z,hl hz,h₁,h₂⟩
end Atlas71.Multi
end
end

/- AtlasCartFrame71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {J : Ideal R} {N : Net Ω (Fin 5)} {G C d w j : ℕ}
variable {g : Decoders} {b : K} {Γ : Finset K} {h a e : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E] [IsScalarTower Ω (Generic 2) E]
variable {f : R →ₐ[Ω] E}
abbrev Jet3 := MvPolynomial (Fin 3) (Generic 2)
abbrev cartEval (f : R →ₐ[Ω] E) := aeval (R:=Generic 2)
    ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)]
theorem Fibre2.jet_map (hf : Fibre2 J f) (x : R) : cartEval f (generic slots Ω x) = f x := by
  have he : ((cartEval f).restrictScalars Ω).comp (generic slots Ω) = f := by
    ext i : 1
    rw [AlgHom.comp_apply,AlgHom.restrictScalars_apply]
    obtain ⟨i,rfl⟩ := slots.surjective i
    cases i with
    | inl i =>
      rw [generic_left,cartEval,MvPolynomial.aeval_X]
      fin_cases i <;> rfl
    | inr i =>
      change cartEval f (generic slots Ω (seedPoly slots Ω i)) = f (seedPoly slots Ω i)
      rw [generic_right,AlgHom.commutes,hf.seed]
  exact DFunLike.congr_fun he x
theorem Fibre2.frame_span (hf : Fibre2 J f)
    (hc : ∀ x : Jet3, covered (jetF threeSlots) (idxF threeSlots) d w
       (J.map (generic slots Ω)) x) :
    Submodule.span (Generic 2) (f '' (frame d w : Set R)) = ⊤ := by
  let U := Submodule.span (Generic 2) (f '' (frame d w : Set R))
  have hl : liftSystem (Generic 2) (generic slots Ω) (frame d w) ≤
      U.comap (cartEval f).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change cartEval f (generic slots Ω y) ∈ U
    rw [hf.jet_map]
    exact Submodule.subset_span ⟨y,hy,rfl⟩
  rw [frame,alignBoth.box_eq] at hl
  refine top_unique (fun y _ => ?_)
  obtain ⟨x,rfl⟩ := hf.full y
  obtain ⟨z,hz,h₁,h₂⟩ := hc x
  have hk : cartEval f x = cartEval f z := by
    rw [Height.generic_kernel slots hf.vanish hf.jet_map,RingHom.mem_ker,map_sub,sub_eq_zero] at hz
    exact hz
  change cartEval f x ∈ U
  rw [hk]
  exact hl ((box_mem threeSlots).mpr ⟨h₁,h₂,fun i => Fin.elim0 i⟩)
theorem cart_prune {σ K L : Type} [Field K] [Field L] [Algebra K L]
    [Fintype σ] [dec : DecidableEq σ] {δ : MvPolynomial σ K →ₐ[K] L} {u : Finset σ} {w : σ → ℕ}
    {i : σ} {f : MvPolynomial σ K} (S : Solves δ w u) (hw : ∀ j, 0 < w j)
    (hf : f ∈ RingHom.ker δ) (h₁ : MvPolynomial.pderiv i f ∉ RingHom.ker δ)
    (h₂ : ∀ j ∉ u, MvPolynomial.pderiv j f = 0) : Solves δ w (u.erase i) := by
  have he : dec = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [he]; exact S.remove hw hf h₁ h₂
theorem Surface.normal_cost (hJ : Surface J) (q : Weigh N G C) :
    letI := hJ.prime
    ∃ u, Solves (geomPoint J) N.w u ∧ u.card = dim (RingHom.ker (geomPoint J)) ∧
      ∑ i ∈ uᶜ, N.w i ≤ G+2*C := by
  let := hJ.prime
  have hc : jetPlaces.card = 3 := by simp [jetPlaces]
  have hd : dim (RingHom.ker (geomPoint J)) = 2 := by rw [ker_geomPoint,hJ.size]
  obtain ⟨f,hf,i,hi,h₁,h₂⟩ := next_coord p7000 (RingHom.ker_isPrime (geomPoint J)) jetPlaces
    (by rw [hd,hc];decide)
  refine ⟨_,cart_prune (q.solves hJ.prime hJ.light) N.bound hf h₁ h₂,?_,?_⟩
  · rw [hd,card_erase_of_mem hi,hc]
  have hs : (jetPlaces.erase i)ᶜ = insert i ({3,4} : Finset (Fin 5)) := by
    ext k
    simp [jetPlaces]
    grind
  rw [hs,sum_insert (by simp [jetPlaces] at hi; simp;grind),sum_pair (by decide),q.first,q.second]
  have := q.high i
  omega
end Iris71.Geo
end
end

/- AtlasCartReading71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {J : Ideal R} {N : Net Ω (Fin 5)} {G C d w j : ℕ}
variable {g : Decoders} {b : K} {Γ : Finset K} {h a e : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E] [IsScalarTower Ω (Generic 2) E]
variable {f : R →ₐ[Ω] E}
variable {D : ℚ}
theorem cart_floors {r B : ℕ} (hB : 0 < B) (hD : 1 ≤ D)
    (hc : (B:ℚ)*88024 ≤ (r:ℚ)*D) :
    ∃ d w : ℕ, 1 ≤ d ∧ (d:ℚ) ≤ D ∧ 88024*(w:ℚ) ≤ 28896*D ∧
    B*88021 < r*(d+1) ∧ B*28892 < r*(w+1) := by
  have hr : 0 < (r:ℚ) := by
    by_contra! hn
    have : 0 < (B:ℚ) := by exact_mod_cast hB
    linarith only [hc,this,mul_nonpos_of_nonpos_of_nonneg hn (by linarith : 0 ≤ D)]
  refine ⟨⌊D⌋₊,⌊28896*D/88024⌋₊,Nat.le_floor (by simpa using hD),
    Nat.floor_le (by linarith),?_,?_,?_⟩
  · have h := Nat.floor_le (show 0 ≤ 28896*D/88024 by linarith)
    linarith only [h]
  · have h := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one D) hr
    have hu : (B:ℚ)*88021 < (r:ℚ)*(⌊D⌋₊+1:ℚ) := by linarith only [h,hc,Nat.cast_nonneg (α:=ℚ) B]
    exact_mod_cast hu
  · have h := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (28896*D/88024)) hr
    have hu : (B:ℚ)*28892 < (r:ℚ)*(⌊28896*D/88024⌋₊+1:ℚ) := by
      linarith only [h,hc,Nat.cast_nonneg (α:=ℚ) B]
    exact_mod_cast hu
theorem Surface.represent (hJ : Surface J) (q : Weigh N G C) (ht : j ≤ N.T)
    (hs : N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hi : ∀ M : Ideal R, M.IsPrime → M < J → j ≤ N.top M)
    (hα : (G+2*C)*88021 < (j-N.top J)*(d+1))
    (hβ : (G+2*C)*28892 < (j-N.top J)*(w+1)) :
    ∀ x : Jet3, covered (jetF threeSlots) (idxF threeSlots) d w (J.map (generic slots Ω)) x := by
  let := hJ.prime
  obtain ⟨u,hu,hd,hc⟩ := hJ.normal_cost q
  have de : (instDecidableEqFin 5) = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [de] at hc
  obtain ⟨hp,he⟩ := generic_prime slots hJ.prime (independent_slots hJ.seeds)
  have h₀ := Height.generic_zero slots hJ.prime (independent_slots hJ.seeds) (by simp [hJ.size])
  have hδ : RingHom.ker (geomPoint J) = (J.map (generic slots Ω)).comap (generic slots Ω) := by
    rw [ker_geomPoint,he]
  refine N.cartier q.valid ht (jetF_add threeSlots) (idxF_add threeSlots) (D:=88021) (W:=28892)
    ?_ hp h₀ hδ hu hd ?_ ?_ ?_
  · intro f hf
    have hz := (box_mem threeSlots).mp (alignBoth.box_le hs (change_mem (Generic 2) (generic slots Ω) hf))
    exact ⟨hz.1,hz.2.1⟩
  · rwa [ker_geomPoint]
  · rw [ker_geomPoint]
    exact (Nat.mul_le_mul_right _ hc).trans_lt hα
  · rw [ker_geomPoint]
    exact (Nat.mul_le_mul_right _ hc).trans_lt hβ
theorem Surface.reading (hJ : Surface J) (q : Weigh N G C) (ht : j ≤ N.T)
    (hs : N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hi : ∀ M : Ideal R, M.IsPrime → M < J → j ≤ N.top M)
    (hD : 1 ≤ D) (hc : ((G+2*C:ℕ):ℚ)*88024 ≤ ((j-N.top J:ℕ):ℚ)*D) :
    Reading J D := by
  have hB : 0 < G+2*C := by have := q.pos;omega
  obtain ⟨d,w,h₁,hd,hw,hα,hβ⟩ := cart_floors hB hD hc
  exact ⟨fun _ _ _ _ _ _ _ hf =>
    ⟨d,w,h₁,hd,hw,hf.frame_span (hJ.represent q ht hs hi hα hβ)⟩⟩
end Iris71.Geo
end
end
end
