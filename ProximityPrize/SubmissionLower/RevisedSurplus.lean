import ProximityPrize.SubmissionLower.RevisedCash
import ProximityPrize.SubmissionLower.RevisedPartition
import ProximityPrize.SubmissionLower.RevisedTotals
import ProximityPrize.SubmissionLower.RevisedEdges
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedUniform
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
theorem Late.threeJets (hl : Late N C z P 1 τ) (q : Weigh N G C) :
    Nonempty (Probe N whole P 5 (normal5 1 G C 1)) := by
  let := hl.prime.comap whole
  obtain ⟨v,hv,hsize,_⟩ := Solves.complete p7000
    (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _ => q.high i)
    (by rw [ker_geomPoint];change dim P ≤ _;simp [hl.dimP])
  rw [ker_geomPoint] at hsize
  have hh : v.card = 1 := hsize.trans hl.dimP
  obtain ⟨i,he⟩ := card_eq_one.mp hh
  refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _ => q.high i) hsize.ge
    (r:=0) rfl (Fintype.card_fin _) ?_
  rw [hsize,Nat.sub_self,pow_zero,mul_one,he]
  exact scale_one q i
variable {j₁ i₁ : Bin} {cost e h : ℕ} {D : Settlement.Frame}
theorem uniform (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5)
    (hl : ∀ i ∈ A₀, Late N C D.gate i d median)
    (hp : ∀ i ∈ A₀, Nonempty (Probe N whole i 5 (normal5 b₁ G C d))) :
    (∑ i ∈ A₀, area5 i d) ≤ house*D.slope^(5-d-b₁)*D.blend (markAt d) / width5 D.cut d median := by
  have hg : D.cut < D.gate := (Settlement.Frame.ordered s).2.1
  have hc : median < D.cut := by
    rw [show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]]
    exact s.2.2.1.trans s.2.2.2.1
  have hz := hc.trans hg
  have ht := s.2.2.2.2.1
  have hv := mark_le hz hd
  have hn : 0 ≤ markAt d := by
    have h₀ := lastAt_pos.le
    have h₁ := h₀.trans last_lt.le
    interval_cases d <;> first | exact le_rfl | exact h₀ | exact h₁
  have hh := Focus.offset (L:=id) (U:=A₀) (b₀:=D.gate) (x₀:=markAt d)
    (z:=fun _ => markAt d) (q:=fun i => fiveCost b₁ D.slope i d)
    (k:=fun _ => d) (y₀:=fun _ => stair D.gate median)
    (ℓ:=fun i => fiveCost b₁ D.slope i d * width5 D.gate d median) (fun _ => 0) ss.five
    (fun i hi j hj h => prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
      (by rw [(hl i hi).dimP,(hl j hj).dimP]))
    (fun a _ i hi => (hl i hi).site ss.scale hb (hp i hi) a)
    (fun _ ha _ _ => reach hz hd le_rfl ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ j _ _ hj => under hz hz.le j hj)
    (fun _ _ => Or.inl rfl) hn hv
    (fun i _ => mul_nonneg (fiveCost_nn s.1) (width5_pos hz le_rfl d).le)
    (fun _ _ => le_rfl) ht hm
    (fun a ha i _ => by rw [mul_zero,add_zero];exact (stair_eq hz hd hz.le ha _).le)
  simp only [sum_const_zero,mul_zero,add_zero,fiveCost,←sum_mul,←sum_div] at hh
  have hx : 0 < D.mass-D.gate+1673/10000*(D.gate-markAt d) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))
  have hu := (le_div_iff₀ hx).mpr (by rw [mul_comm]; exact hh :
      ((∑ i ∈ A₀,area5 i d)/(house*D.slope^(5-d-b₁))*width5 D.gate d median) *
        (D.mass-D.gate+1673/10000*(D.gate-markAt d)) ≤ 1673/10000)
  have hw : width5 D.cut d median ≤ width5 D.gate d median := by
    have hp := lastAt_pos
    have hq := hp.trans last_lt
    have hr := hq.trans begin_lt
    have h₁ := sub_pos.mpr last_lt
    have h₂ := sub_pos.mpr (last_lt.trans begin_lt)
    have h₃ := sub_pos.mpr begin_lt
    interval_cases d <;> simp only [width5] <;>
      apply mul_le_mul_of_nonneg_left <;> first | positivity | linarith only [hg]
  apply (le_div_iff₀ (width5_pos hc le_rfl _)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hw (sum_nonneg (fun i _ => area5_nn i d)))
  rw [div_mul_eq_mul_div] at hu
  rw [mul_comm (house*_)]
  exact (div_le_iff₀ (mul_pos house_pos (pow_pos s.1 _))).mp hu

theorem line_limit (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hl : ∀ i ∈ A₀, Late N C D.gate i 1 median) :
    (∑ i ∈ A₀, area5 i 1) ≤ D.lines := by
  have hh := uniform ss s hm (by decide : 1 ≤ 2) (by decide : 1+1 ≤ 5) hl
    (fun i hi => (hl i hi).threeJets ss.weights)
  simp only [width5,markAt,show lastAt = Settlement.last by norm_num [lastAt,Settlement.last],
    show beginAt = Settlement.start by norm_num [beginAt,Settlement.start,value,rat],
    show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]] at hh
  exact hh

theorem surface_limit (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hl : ∀ i ∈ A₀, Late N C D.gate i 2 median) :
    (∑ i ∈ A₀, area5 i 2) ≤ D.surfaces := by
  have hh := uniform ss s hm (by decide : 2 ≤ 2) (by decide : 2+0 ≤ 5) hl
    (fun i hi => (hl i hi).raw ss.weights (by decide))
  simp only [width5,markAt,
    show beginAt = Settlement.start by norm_num [beginAt,Settlement.start,value,rat],
    show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]] at hh
  exact hh
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedUniform

section AgMerge_RevisedTrace
set_option autoImplicit false
/- AtlasTrace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
def seedCap (a : ℕ) : Fin 2 → ℕ := ![a,0]
structure Trace (g : Decoders) (w₀ : K) (Γ : Finset K) (k d w a : ℕ) (q : ℚ) where
  e : (Fin 3 ⊕ Fin k) ≃ Fin (3+k)
  b : Fin k → ℕ
  pos : ∀ i, 0 < b i
  J : Ideal (MvPolynomial (Fin (3+k)) Ω)
  prime : J.IsPrime
  size : dim J = 1
  x : K → Fin (3+k) → Ω
  inj : Set.InjOn x ↑Γ
  on : ∀ z ∈ Γ, x z ∈ MvPolynomial.zeroLocus Ω J
  bound : mixed J [boxSpace e Ω d w b] ≤ q
  lift : ∀ {n F}, F ∈ tile slots d w (seedCap a) n →
    ∃ f, f ∈ tile e d w b n ∧ ∀ z, eval (x z) f = eval (point g w₀ z) F
namespace Trace
variable (tr : Trace g w₀ Γ k d w₁ a₁ q)
include tr
theorem proper (hs : Γ' ⊆ Γ) (hF : Bound Q₁ d w₁ (seedCap a₁))
    (hz : ∀ z ∈ Γ', eval (physicalPoint g w₀ z) Q₁ = 0)
    (hv : ∃ z ∈ Γ, eval (physicalPoint g w₀ z) Q₁ ≠ 0) : (Γ'.card:ℚ) ≤ q := by
  have h : includeRaw Q₁ ∈ tile slots d w₁ (seedCap a₁) 1 := by
    simpa [tile] using bound_raw.mp hF
  obtain ⟨f,hf,he⟩ := tr.lift h
  have he' (z : K) : aeval (tr.x z) f =
      algebraMap BaseField Ω (eval (physicalPoint g w₀ z) Q₁) := by
    rw [MvPolynomial.aeval_eq_eval,he,←MvPolynomial.aeval_eq_eval,raw_eval]
  have hn : f ∉ tr.J := by
    intro hh
    obtain ⟨z,hz',hv⟩ := hv
    have h₀ := tr.on z hz' f hh
    exact hv ((map_eq_zero_iff _ (algebraMap BaseField Ω).injective).mp ((he' z).symm.trans h₀))
  have hh := Height.point_cut (u:=Γ'.attach) (z:=fun z => tr.x z) tr.prime tr.size.le
    (box_good tr.e Ω d w₁ tr.b) hn (by simpa [tile] using hf)
    (fun i j h => Subtype.ext (tr.inj (hs i.property) (hs j.property) h))
    (fun z _ a ha => tr.on z (hs z.property) a ha)
    (fun z _ => by rw [he',hz _ z.property,map_zero])
  simpa using hh.trans tr.bound
end Trace
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTracePrice71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
namespace Trace
variable (tr : Trace g w₀ Γ k d w₁ a₁ q)
include tr
theorem doubled {F : R} (hF : F ∈ tile slots (2*d) (2*w₁) (fun i => 2*seedCap a₁ i) n) :
    ∃ f, f ∈ tile tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) n ∧
      ∀ z, eval (tr.x z) f = eval (point g w₀ z) F := by
  simp only [tile,←mul_assoc] at hF ⊢
  exact tr.lift (n:=n*2) hF
theorem regular (hw : 1 ≤ w₁) (hd : w₁ ≤ d) (hm : w₁ = 2*m)
    (hs : Γ' ⊆ Γ) (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5460) (hΓ : Γ ⊆ Δ)
    (hF : Bound Q₁ d w₁ (seedCap a₁))
    (hz : ∀ z ∈ Γ', eval (physicalPoint g w₀ z) Q₁ = 0)
    (hv : ∀ z ∈ Γ', eval (physicalPoint g w₀ z) (pderiv 2 Q₁) ≠ 0) :
    (Γ'.card:ℚ) ≤ 262700*q := by
  have hx : ∀ z ∈ Γ', aeval (point g w₀ z) (includeRaw Q₁) = 0 :=
    fun z h => by rw [raw_eval,hz z h,map_zero]
  have hr : ∀ z ∈ Γ', eval (point g w₀ z) (includeRaw (implicitMotor Q₁).B) ≠ 0 := by
    intro z h
    apply (implicit_sep _).mpr
    rw [includeRaw,MvPolynomial.pderiv_map]
    change aeval (point g w₀ z) (includeRaw (pderiv 2 Q₁)) ≠ 0
    rw [raw_eval,ne_eq,map_eq_zero_iff _ (algebraMap BaseField Ω).injective]
    exact hv z h
  have hc := implicit_reads72 hx hr
  have hd' := implicit_speed hF hw hd
  obtain ⟨A₀,hA,he⟩ := tr.doubled hd'.tile_B
  choose G₀ hg he' using fun i => tr.doubled (hd'.tile_G i)
  have hu : Ruling.Tuned.Coverage tr.J tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) :=
    Ruling.Tuned.Coverage.of_coordinates hd'.positive (hd'.positive.trans hd'.range)
      (fun i => .inl (Nat.mul_pos (by decide) (tr.pos i)))
  have h₁ : (Γ'.card:ℚ) ≤ 65675^1 * mixed tr.J (List.replicate 1
      (tile tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) 2)) := by
    refine hu.price hd'.range hA (fun i _ => hg i) pk hh (hs.trans hΓ) ?_ ?_
      (tr.inj.mono (Finset.coe_subset.mpr hs)) tr.prime le_rfl tr.size
      (fun z h => tr.on z (hs h))
    · intro z h i hi
      rw [he,he']
      exact hc z h i hi
    intro z h
    rw [he];exact hr z h
  have h₂ : tile tr.e (2*d) (2*w₁) (fun i => 2*tr.b i) 2 =
      boxSpace tr.e Ω d w₁ tr.b ^ 4 := by
    subst w₁
    rw [tile,box_power_eq tr.e (by omega : 2*m ≤ d)]
    simp only [←mul_assoc]
    rfl
  rw [List.replicate_one,h₂,mixed_pow (l:=[]) (by simp [ProperList]) tr.size.le (box_good ..)] at h₁
  norm_num at h₁
  linarith only [tr.bound,h₁]
end Trace
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceGrant71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
def grantSize (d m a : ℕ) := (m+1)^2*(d-m+1)*(a+1)
def Grant (g : Decoders) (w₀ : K) (Γ : Finset K) (d w a : ℕ) (H : Raw) : Prop :=
  H ≠ 0 ∧ Bound H d w (seedCap a) ∧ ∀ z ∈ Γ, eval (physicalPoint g w₀ z) H = 0
theorem obtain_grant (g : Decoders) (w₀ : K) (hd : 2*m ≤ d)
    (hc : Γ.card < grantSize d m a₁) :
    ∃ H : Raw, Grant g w₀ Γ d (2*m) a₁ H := by
  let D₀ := boxSpace slots BaseField d (2*m) (seedCap a₁)
  let T₀ : D₀ →ₗ[BaseField] (Γ → BaseField) := LinearMap.pi fun z =>
    (aeval (R:=BaseField) (physicalPoint g w₀ z)).toLinearMap.comp D₀.subtype
  have hm := boxSpace_rank slots BaseField hd (seedCap a₁) 1
  rw [pow_one] at hm
  have he : Module.finrank BaseField D₀ = grantSize d m a₁ := by
    simpa [seedCap,grantSize,Fin.prod_univ_two,D₀] using hm
  by_contra! hn
  have hi : Function.Injective T₀ := by
    apply (injective_iff_map_eq_zero T₀).mpr
    intro H hH
    apply Subtype.ext
    by_contra ht
    refine hn H ⟨ht,H.property,fun z hz => ?_⟩
    rw [←MvPolynomial.aeval_eq_eval]
    exact congrFun hH ⟨z,hz⟩
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  rw [he] at h₁
  simp only [Module.finrank_pi,Fintype.card_coe] at h₁
  omega
theorem Trace.grant (tr : Trace g w₀ Γ k d w₁ a₁ q) (hd : 2*m ≤ d) (hw : 2*m ≤ w₁)
    (hq : 0 ≤ q) (hn : q+1 < grantSize d m a₁) (hc : q < Γ.card) :
    ∃ H : Raw, Grant g w₀ Γ d (2*m) a₁ H := by
  have h₀ : ⌊q⌋₊+1 ≤ Γ.card := Nat.succ_le_of_lt (Nat.floor_lt hq |>.mpr hc)
  have h₁ : ⌊q⌋₊+1 < grantSize d m a₁ := by
    exact_mod_cast (add_le_add_left (Nat.floor_le hq) (1:ℚ)).trans_lt hn
  obtain ⟨δ,hδ,hδ'⟩ := Finset.exists_subset_card_eq h₀
  obtain ⟨H,hH,hB,hz⟩ := obtain_grant g w₀ hd (Γ:=δ) (a₁:=a₁) (by omega)
  refine ⟨H,hH,hB,?_⟩
  by_contra! he
  have hk := tr.proper hδ (hB.mono_idx hw) hz he
  rw [hδ',Nat.cast_add,Nat.cast_one] at hk
  exact (Nat.lt_floor_add_one q).not_ge hk
theorem Grant.least (hG : ∃ H : Raw, Grant g w₀ Γ d w₁ a₁ H) :
    ∃ H : Raw, Grant g w₀ Γ d w₁ a₁ H ∧
      ∀ F : Raw, Grant g w₀ Γ d w₁ a₁ F → H.totalDegree ≤ F.totalDegree := by
  let Z₁ := fun n => ∃ H : Raw, Grant g w₀ Γ d w₁ a₁ H ∧ H.totalDegree = n
  have hex : ∃ n, Z₁ n := by obtain ⟨H,h⟩ := hG;exact ⟨_,H,h,rfl⟩
  obtain ⟨H,hH,hn⟩ := Nat.find_spec hex
  exact ⟨H,hH,fun F hF => hn.le.trans (Nat.find_min' hex ⟨F,hF,rfl⟩)⟩
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceSeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem Grant.seed_only (hG : Grant g w₀ Γ d w₁ a₁ Q₁)
    (h₀ : degreeOf 0 Q₁ = 0) (h₁ : degreeOf 1 Q₁ = 0) (h₂ : degreeOf 2 Q₁ = 0) :
    Γ.card ≤ a₁ := by
  have hb : Bound Q₁ 0 0 (seedCap a₁) := by
    apply bound_iff.mpr
    intro e he
    have hx := degreeOf_le_iff.mp h₀.le _ he
    have hy := degreeOf_le_iff.mp h₁.le _ he
    have hz := degreeOf_le_iff.mp h₂.le _ he
    exact ⟨by omega,by omega,(bound_iff.mp hG.2.1 e he).2.2⟩
  have he : includeRaw Q₁ ∈ (varied Ω (MvPolynomial.X 3:R))^a₁ := by
    rw [←S_varied,S,seeds_pow]
    have hh : (fun i : Fin 2 => a₁*(![1,0] i)) = seedCap a₁ := by
      funext i;fin_cases i <;> simp [seedCap]
    rw [hh]
    exact bound_raw.mp hb
  let π := Polynomial.aeval (R:=Ω) (MvPolynomial.X 3:R)
  let W := (Polynomial.degreeLE Ω a₁).map π.toLinearMap
  have hh : (varied Ω (MvPolynomial.X 3:R))^a₁ ≤ W := by
    apply Height.varied_le
    intro i hi
    exact ⟨Polynomial.X^i,Polynomial.mem_degreeLE.mpr (by simpa using hi),Polynomial.aeval_X_pow _⟩
  obtain ⟨f,hf,hf'⟩ := hh he
  change Polynomial.aeval (MvPolynomial.X 3:R) f = includeRaw Q₁ at hf'
  have hn : f ≠ 0 := by
    intro h
    rw [h,map_zero] at hf'
    exact hG.1 (raw_injective (hf'.symm.trans (map_zero _).symm))
  have hc : Γ.image (fun z => point g w₀ z 3) ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot]
    have hv := congrArg (aeval (R:=Ω) (point g w₀ z)) hf'
    rw [←Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X,raw_eval,hG.2.2 _ hz,map_zero] at hv
    simpa only [Polynomial.coe_aeval_eq_eval] using hv
  have hc' := Finset.card_le_card hc
  rw [Finset.card_image_of_injective _ (seed_injective g w₀)] at hc'
  exact hc'.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hf))))
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceTurn71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem raw_partial (h : Bound Q₁ d w₁ (seedCap a₁)) (j : Fin 5) :
    Bound (pderiv j Q₁) d w₁ (seedCap a₁) := by
  apply bound_iff.mpr
  intro e he
  obtain ⟨h₀,h₁,h₂,h₃⟩ := bound_iff.mp h _ (support_partial he)
  simp only [Finsupp.add_apply] at *
  exact ⟨by omega,by omega,by omega,by omega⟩
theorem Grant.usable (h : Grant g w₀ Γ d w₁ a₁ Q₁)
    (hm : ∀ F : Raw, Grant g w₀ Γ d w₁ a₁ F → Q₁.totalDegree ≤ F.totalDegree)
    (hd : d < p7000) (hj : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) (hv : degreeOf i₀ Q₁ ≠ 0) :
    ∃ z ∈ Γ, eval (physicalPoint g w₀ z) (pderiv i₀ Q₁) ≠ 0 := by
  have hx : degreeOf i₀ Q₁ < p7000 := by
    apply lt_of_le_of_lt _ hd
    apply degreeOf_le_iff.mpr
    intro e he
    have ht := (bound_iff.mp h.2.1 _ he).1
    rcases hj with rfl | rfl | rfl <;> omega
  have hn : pderiv i₀ Q₁ ≠ 0 := by
    apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
    rw [Ne,CharP.cast_eq_zero_iff BaseField p7000]
    exact fun hh => hx.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hh)
  by_contra! hh
  exact (partial_smaller hn).not_ge (hm _ ⟨hn,raw_partial h.2.1 _,hh⟩)
theorem drift_steps (hv : degreeOf 1 Q₁ = 0) (hw : degreeOf 2 Q₁ = 0) :
    degreeOf 2 (Flow.move Q₁) = 0 ∧ pderiv 1 (Flow.move Q₁) = pderiv 0 Q₁ := by
  have hd {F : Raw} (h : degreeOf 1 F = 0) : pderiv 1 F = 0 :=
    MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm h)
  have hx (j : Fin 5) : degreeOf j (pderivX Q₁) ≤ degreeOf j Q₁ :=
    degreeOf_le_iff.mpr fun _ h => degreeOf_le_iff.mp le_rfl _ (support_pderivX_subset Q₁ h)
  rw [Flow.move,Flow.slope,hd hv,mul_zero,mul_zero,add_zero,Flow.drift]
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply (MvPolynomial.degreeOf_add_le _ _ _).trans
    apply max_le ((hx _).trans hw.le)
    apply (MvPolynomial.degreeOf_mul_le _ _ _).trans
    have hh := (deriv_degree 2 0 Q₁).trans hw.le
    simpa [MvPolynomial.degreeOf_X] using hh
  rw [map_add,hd (Nat.eq_zero_of_le_zero ((hx _).trans hv.le)),MvPolynomial.pderiv_mul,
    hd (Nat.eq_zero_of_le_zero ((deriv_degree 1 0 Q₁).trans hv.le)),pderiv_X_self]
  simp
theorem doubled_nonzero {z : K} (h : eval (physicalPoint g w₀ z) Q₁ ≠ 0) :
    eval (physicalPoint g w₀ z) (2*Q₁) ≠ 0 := by
  have hn : ((2:ℕ):BaseField) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff BaseField p7000]
    decide
  rw [map_mul,map_ofNat]
  exact mul_ne_zero (by simpa using hn) h
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceMotion71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem Grant.use_move (hG : Grant g w₀ Γ d w₁ a₁ Q₁) (hv : degreeOf 2 Q₁ = 0)
    (z : K) (hz : z ∈ Γ) : eval (physicalPoint g w₀ z) (Flow.move Q₁) = 0 := by
  rw [move_eval _ _ _ _ hv,hG.2.2 _ hz,dX_zero]
theorem grant_motion (hg : ∃ Q : Raw, Grant g w₀ Γ d w₁ a₁ Q)
    (hc : a₁ < Γ.card) (hd : d < p7000) :
    ∃ F : Raw, Bound F d (w₁+2) (seedCap a₁) ∧
      (∀ z ∈ Γ, eval (physicalPoint g w₀ z) F = 0) ∧
      ∃ z ∈ Γ, eval (physicalPoint g w₀ z) (pderiv 2 F) ≠ 0 := by
  obtain ⟨H,hH,hm⟩ := Grant.least hg
  by_cases hw : degreeOf 2 H = 0
  · by_cases hv : degreeOf 1 H = 0
    · have h₀ : degreeOf 0 H ≠ 0 := fun e => hc.not_ge (hH.seed_only e hv hw)
      obtain ⟨z,hz,hz'⟩ := hH.usable hm hd (.inl rfl) h₀
      obtain ⟨hu,hv'⟩ := drift_steps hv hw
      refine ⟨Flow.move (Flow.move H),hH.2.1.move.move,fun i hi => ?_,z,hz,?_⟩
      · rw [move_eval _ _ _ _ hu,hH.use_move hw _ hi,dX_zero]
      rw [active_slope hu,Flow.slope,hv']
      exact doubled_nonzero hz'
    obtain ⟨z,hz,hz'⟩ := hH.usable hm hd (.inr (.inl rfl)) hv
    refine ⟨Flow.move H,hH.2.1.move.mono_idx (by omega),hH.use_move hw,z,hz,?_⟩
    rw [active_slope hw,Flow.slope]
    exact doubled_nonzero hz'
  exact ⟨H,hH.2.1.mono_idx (by omega),hH.2.2,hH.usable hm hd (.inr (.inr rfl)) hw⟩
theorem Trace.payment (tr : Trace g w₀ Γ k d (2*m+2) a₁ q)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5460) (hΓ : Γ ⊆ Δ)
    (hd : 2*m+2 ≤ d) (hl : d < p7000) (hq : 0 ≤ q)
    (hn : q+1 < grantSize d m a₁) (hc : a₁ < Γ.card) :
    (Γ.card:ℚ) ≤ 262701*q := by
  by_cases ht : (Γ.card:ℚ) ≤ q
  · linarith
  obtain ⟨H,hH,hz,hv⟩ := grant_motion (tr.grant (m:=m) (by omega) (by omega) hq hn (lt_of_not_ge ht)) hc hl
  let δ := Γ.filter (fun z => eval (physicalPoint g w₀ z) (pderiv 2 H) = 0)
  have hs : δ ⊆ Γ := Finset.filter_subset ..
  have h₁ := tr.proper hs (raw_partial hH 2) (fun z h => (mem_filter.mp h).2) hv
  have h₂ := tr.regular (by omega) hd (by omega : 2*m+2=2*(m+1))
    (Finset.sdiff_subset (s:=Γ) (t:=δ)) pk hh hΓ hH
    (fun i hi => hz i (mem_sdiff.mp hi).1)
    (fun i hi he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩))
  have he : ((Γ \ δ).card:ℚ) + δ.card = Γ.card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  linarith only [h₁,h₂,he]
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
theorem jet_trace (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) :
    Nonempty (Trace g w₀ Γ 0 11003 3612 0 (11003*jetMass P)) := by
  refine ⟨threeSlots,(fun _ => 0),fun i => Fin.elim0 i,jetIdeal P,hp.comap _,hd,
    jets g w₀,Ruling.Tuned.jets_inj pk hs,?_,?_,?_⟩
  · intro z h' f hf
    rw [MvPolynomial.aeval_eq_eval,jets_eval,← MvPolynomial.aeval_eq_eval]
    exact hz z h' (fromJet f) hf
  · let D := boxSpace threeSlots Ω 11003 3612 (fun _ => 0)
    have hd' : Good D := box_good ..
    have he : D^8 = jetBox := by
      unfold D jetBox paddedBox
      rw [show 3612=2*1806 from rfl,box_power_eq threeSlots (by decide : 2*1806 ≤ 11003)]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [jetMass,←he,deg_pow hd',hd,deg,hd,List.replicate_one]
    exact le_of_eq (by simp only [D]; norm_num; ring)
  intro n F hF
  obtain ⟨f,hf,rfl⟩ := pull_jet (d:=11003) (w:=3612) (n:=n) hF
  exact ⟨f,hf,fun z => jets_eval ..⟩
theorem jet_count (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5460) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) (hc : jetMass P ≤ 2600000) :
    (Γ.card:ℚ) ≤ 2890499103 * jetMass P := by
  have hx := jetMass_nn P
  rcases Γ.eq_empty_or_nonempty with rfl | h₀
  · simp only [card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) hx
  obtain ⟨tr⟩ := jet_trace pk hs hp hd hz
  have hm : 11003*jetMass P+1 < grantSize 11003 1805 0 := by
    norm_num [grantSize];linarith only [hc]
  have hu := Trace.payment (m:=1805) tr pk hh hs (by decide) (by decide)
    (mul_nonneg (by norm_num) hx) hm (card_pos.mpr h₀)
  linarith only [hu,hx]

/-- On the forward side the larger edge bound requires more interpolation slots.
Here the fourth power of the test box is the full jet box. -/
theorem jet_trace_four (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) :
    Nonempty (Trace g w₀ Γ 0 22006 7224 0 (22006*jetMass P)) := by
  refine ⟨threeSlots,(fun _ => 0),fun i => Fin.elim0 i,jetIdeal P,hp.comap _,hd,
    jets g w₀,Ruling.Tuned.jets_inj pk hs,?_,?_,?_⟩
  · intro z h' f hf
    rw [MvPolynomial.aeval_eq_eval,jets_eval,← MvPolynomial.aeval_eq_eval]
    exact hz z h' (fromJet f) hf
  · let D := boxSpace threeSlots Ω 22006 7224 (fun _ => 0)
    have hd' : Good D := box_good ..
    have he : D^4 = jetBox := by
      unfold D jetBox paddedBox
      rw [show 7224=2*3612 from rfl,box_power_eq threeSlots (by decide : 2*3612 ≤ 22006)]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [jetMass,←he,deg_pow hd',hd,deg,hd,List.replicate_one]
    exact le_of_eq (by simp only [D]; norm_num; ring)
  intro n F hF
  obtain ⟨f,hf,rfl⟩ := pull_jet (d:=22006) (w:=7224) (n:=n) hF
  exact ⟨f,hf,fun z => jets_eval ..⟩
theorem jet_count_four (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5460) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim (jetIdeal P) = 1) (hz : On g w₀ P Γ) (hc : jetMass P ≤ 3160590) :
    (Γ.card:ℚ) ≤ 5780998206 * jetMass P := by
  have hx := jetMass_nn P
  rcases Γ.eq_empty_or_nonempty with rfl | h₀
  · simp only [card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) hx
  obtain ⟨tr⟩ := jet_trace_four pk hs hp hd hz
  have hm : 22006*jetMass P+1 < grantSize 22006 3611 0 := by
    norm_num [grantSize];linarith only [hc]
  have hu := Trace.payment (m:=3611) tr pk hh hs (by decide) (by decide)
    (mul_nonneg (by norm_num) hx) hm (card_pos.mpr h₀)
  linarith only [hu,hx]
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedTrace

section AgMerge_RevisedBroad
set_option autoImplicit false
/- AtlasTraceFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last
variable {m₀ : Fin 4 →₀ ℕ}
theorem cast_mem (f : Ring4) (d w a : ℕ) :
    incl Ω 4 f ∈ boxSpace slots Ω d w (seedCap a) ↔
    f ∈ boxSpace fourSlots Ω d w (fun _ => a) := by
  rw [incl,boxSpace,boxSpace,MvPolynomial.mem_restrictSupport_iff,MvPolynomial.mem_restrictSupport_iff,
    MvPolynomial.support_rename_of_injective (Fin.castSucc_injective _)]
  have hh (m : Fin 4 →₀ ℕ) : Finsupp.mapDomain Fin.castSucc m ∈ box slots d w (seedCap a) ↔
      m ∈ box fourSlots d w (fun _ => a) := by
    let r := Finsupp.mapDomain Fin.castSucc m
    have h₀ : r 0 = m 0 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 0
    have h₁ : r 1 = m 1 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 1
    have h₂ : r 2 = m 2 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 2
    have h₃ : r 3 = m 3 := Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 3
    have h₄ : r 4 = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨i,h⟩;fin_cases i <;> contradiction)
    change (r 0+r 1+r 2 ≤ d ∧ r 1+2*r 2 ≤ w ∧ _) ↔
      (m 0+m 1+m 2 ≤ d ∧ m 1+2*m 2 ≤ w ∧ _)
    rw [h₀,h₁,h₂]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · intro hs i
      fin_cases i
      exact h₃.ge.trans (hs 0)
    intro hs i
    fin_cases i
    · exact h₃.le.trans (hs 0)
    exact h₄.le
  constructor
  · exact fun h m hm => (hh m).mp (h (mem_image.mpr ⟨m,hm,rfl⟩))
  intro h m hm
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  exact (hh t).mpr (h ht)
theorem lift_cast (hf : F ∈ tile slots d w₁ (seedCap a₁) n) :
    ∃ f, f ∈ tile fourSlots d w₁ (fun _ => a₁) n ∧ incl Ω 4 f = F := by
  have he : (fun i => n * seedCap a₁ i) = seedCap (n*a₁) := by
    funext i;fin_cases i <;> simp [seedCap]
  rw [tile,he] at hf
  have hx := ((box_mem slots).mp hf).2.2 1
  rw [seed_wt] at hx
  have h₀ : degreeOf 4 F = 0 := Nat.eq_zero_of_le_zero hx
  have hh : ∃ f : Ring4, incl Ω 4 f = F := by
    apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 4)
    intro i hi
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi h₀).elim
  obtain ⟨f,rfl⟩ := hh
  exact ⟨f,(cast_mem f _ _ _).mp hf,rfl⟩
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasTraceCounts71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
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
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable {d₀ w₁ a₁ m : ℕ} {Q₁ Q₂ : Raw} {q : ℚ} {I₁ : Finset K}
open Atlas71.Last
theorem trace_area (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne i₀ P) = 2) (hs : i₀ = 3 ∨ i₀ = 4) :
    jetMass P ≤ edgeCost (segment i₀) P 1 := by
  have hu : Good (segment i₀) := varied_good _
  have hh := seed_deg hp (by rw [hd,ht]) (hd.trans hi.symm) hs (n:=1) (.inl rfl)
  rw [ht,List.replicate_one,Nat.cast_one,one_mul] at hh
  have hv : Good stageBox := padded_good ..
  have hx := mixed_mono (I:=P) (l:=[segment i₀]) (by simpa [ProperList] using hu)
    hd.le jet_good hv jet_wide
  rw [mixed_perm (repeat_pair jet_good hu) hd.le (List.Perm.swap ..),
      mixed_perm (repeat_pair hv hu) hd.le (List.Perm.swap ..)] at hx
  rw [jetMass,ht,edgeCost,List.replicate_one]
  exact div_le_div_of_nonneg_right (hh.trans hx) (by positivity)
theorem trace_reverse (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne 3 P) ≠ 2) :
    dim (base (n:=4) P) = 1 ∧ 14448/88024 ≤ edgeCost T P 1 := by
  have hm := jet_steps hp 3
  obtain h|h := select_seed hp (by omega)
  · omega
  have he := trace_area hp hd ht (i₀:=4) (by omega) (.inr rfl)
  rw [segment,←T_varied] at he
  have hx := jetMass_floor hp
  rw [ht,pow_one] at hx
  rw [←first_base]
  exact ⟨by omega,hx.trans he⟩
theorem larger_room {d m a₁ n r : ℕ} (hd : 2*m+2 ≤ d)
    (h₀ : n*d ≤ 88024) (h₁ : n*(2*m+2) ≤ 28896) (h₂ : n*a₁ ≤ 3120000+r) :
    carry (incl Ω 4) ((boxSpace fourSlots Ω d (2*m+2) (fun _ => a₁))^n) ≤ stageBox * S^r := by
  rw [full_face,mul_right_comm _ (T^276800),mul_assoc «Y»,←pow_add,←seedBox]
  rw [show 2*m+2 = 2*(m+1) by omega,box_power_eq fourSlots (by omega : 2*(m+1) ≤ d)]
  rintro _ ⟨f,hf,rfl⟩
  have hh := (cast_mem f _ _ _).mpr (show f ∈ boxSpace fourSlots Ω (n*d) (n*(2*(m+1)))
    (fun _ => n*a₁) from hf)
  apply box_incl slots _ _ _ hh
  · exact h₀
  · rw [show 2*(m+1) = 2*m+2 by omega];exact h₁
  intro i
  fin_cases i
  · exact h₂
  exact Nat.zero_le _

theorem broad_bound (hp : P.IsPrime) (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1)
    {U : Submodule Ω Ring4} (hu' : Good U) {u r : ℕ} (hr : carry (incl Ω 4) (U^u) ≤ stageBox * S^r)
    (hn : 0 < u) {q : ℚ} (hy : 88024 * edgeCost T P 1 +
      (r:ℚ) * (88024/276800) * edgeCost S P 1 ≤ (u:ℚ) * q) :
    mixed (base P) [U] ≤ q := by
  have hl : ProperList [U^u] := by
    simpa [ProperList] using hu'.pow u
  have hh := cylinder_bound (n:=4) hp (by rw [hb,hd]) hl (by simp [hb])
  rw [List.map_cons,List.map_nil,mixed_pow (l:=[]) (by simp [ProperList]) hb.le hu',
    show ray Ω 4 = T from T_varied.symm] at hh
  have hv := carry_good (incl Ω 4) (hu'.pow u)
  have hu : Good stageBox := padded_good ..
  have step (r : ℕ) (h : carry (incl Ω 4) (U^u) ≤ stageBox*S^r) :
      mixed P [T,carry (incl Ω 4) (U^u)] ≤ mixed P [T,stageBox] + r * mixed P [S,T] := by
    have h₁ := mixed_mono (I:=P) (l:=[T]) (by simpa [ProperList] using T_good)
      hd.le hv (hu.mul (S_good.pow r)) h
    rw [mixed_perm (repeat_pair hv T_good) hd.le (List.Perm.swap ..),
        mixed_plus (J:=P) (L:=[T]) (by simpa [ProperList] using T_good) hd.le hu S_good r,
        mixed_perm (repeat_pair hu T_good) hd.le (List.Perm.swap ..)] at h₁
    exact h₁
  have h₁ := step r hr
  have h₂ := mixed_nonneg (I:=P) (repeat_pair (jet_good.mul (S_good.pow 3120000)) S_good) hd.le
  have h₃ : 276800 * mixed P [S,T] ≤ mixed P [S,stageBox] := by
    rw [mixed_perm (repeat_pair S_good T_good) hd.le (List.Perm.swap ..),
      mixed_perm (repeat_pair S_good hu) hd.le (List.Perm.swap ..),full_face,
      mixed_plus (J:=P) (L:=[S]) (by simpa [ProperList] using S_good) hd.le
        (jet_good.mul (S_good.pow 3120000)) T_good 276800]
    push_cast
    linarith only [h₂]
  simp only [edgeCost,List.replicate_one] at hy
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < u by exact_mod_cast hn)
  linarith only [hh,h₁,hy,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) r)]

theorem broad_local (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5460) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (hb : dim (base (n:=4) P) = 1) (hz : On g w₀ P Γ)
    (u m d a₁ r : ℕ) (q : ℚ) (hd' : 2*m+2 ≤ d) (hc : d < p7000)
    (h₀ : u*d ≤ 88024) (h₁ : u*(2*m+2) ≤ 28896) (h₂ : u*a₁ ≤ 3120000+r)
    (ha : 0 < a₁) (hn : 0 < u) (hi : a₁ < Γ.card)
    (hy : 88024 * edgeCost T P 1 + (r:ℚ)*(88024/276800)*edgeCost S P 1 ≤ (u:ℚ)*q)
    (hx : 0 ≤ q) (hm : q+1 < grantSize d m a₁) :
    (Γ.card:ℚ) ≤ 262701*q := by
  have bound := broad_bound hp hd hb (box_good ..) (larger_room hd' h₀ h₁ h₂) hn hy
  suffices Nonempty (Trace g w₀ Γ 1 d (2*m+2) a₁ q) by
    exact Trace.payment this.some pk hh hs hd' hc hx hm hi
  refine ⟨fourSlots,(fun _ => a₁),fun i => ha,base (n:=4) P,hp.comap _,hb,
    fun z => point g w₀ z ∘ Fin.castSucc,?_,?_,bound,?_⟩
  · intro z _ y _ he
    exact seed_injective g w₀ (congrFun he 3)
  · intro z h f hf
    rw [MvPolynomial.aeval_eq_eval,←MvPolynomial.eval_rename,←MvPolynomial.aeval_eq_eval]
    exact hz z h _ hf
  intro n F hF
  obtain ⟨f,hf,rfl⟩ := lift_cast hF
  exact ⟨f,hf,fun z => (MvPolynomial.eval_rename ..).symm⟩
set_option maxHeartbeats 4500000 in
theorem broad_fee (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hh : h ≤ 5460) (hs : Γ ⊆ Δ) (hp : P.IsPrime)
    (hd : dim P = 2) (ht : dim (jetIdeal P) = 1) (hi : dim (removeOne 3 P) ≠ 2)
    (hz : On g w₀ P Γ) (hc : edgeCost T P 1 ≤ 31717083) :
    (Γ.card:ℚ) ≤ 14860000000 * edgeCost S P 1 + 29300000 * edgeCost T P 1 := by
  have h₂ := edge_nn (d:=1) S_good hd
  obtain ⟨hb,h₀⟩ := trace_reverse hp hd ht hi
  by_cases hΓ : 200000 < Γ.card
  case neg =>
    have h₃ : (Γ.card:ℚ) ≤ 200000 := by exact_mod_cast (not_lt.mp hΓ)
    linarith only [h₃,h₀,h₂]
  have step (u m d a₁ r : ℕ) (q : ℚ) := broad_local pk hh hs hp hd hb hz u m d a₁ r q
  by_cases hR : 4059763*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 258 55 341 12023 0 (341179/1000*edgeCost T P 1+0*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 4059763*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 1646126*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 535 26 164 82467 40999845 (164531/1000*edgeCost T P 1+24371*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 1646126*edgeCost T P 1 := (lt_of_not_ge hR).le
  by_cases hR : 937527*edgeCost T P 1 ≤ 1000000000*edgeCost S P 1
  · have hv := step 687 20 128 126755 83960685 (128129/1000*edgeCost T P 1+38865*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
    linarith only [hv,h₀,h₂,hR]
  have hL : 1000000000*edgeCost S P 1 ≤ 937527*edgeCost T P 1 := (lt_of_not_ge hR).le
  have hv := step 790 17 111 163979 126423410 (111423/1000*edgeCost T P 1+50891*edgeCost S P 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
        (by push_cast; linarith only [h₀,h₂]) (by linarith only [h₀,h₂])
        (by norm_num [grantSize]; linarith only [hc,h₀,hL])
  linarith only [hv,h₀,h₂]
theorem trace_forward (hp : P.IsPrime) (hd : dim P = 2) (ht : dim (jetIdeal P) = 1)
    (hi : dim (removeOne 3 P) = 2) : jetMass P ≤ edgeCost S P 1 := by
  have he := trace_area hp hd ht hi (.inl rfl)
  rwa [segment,←S_varied] at he
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedBroad

section AgMerge_RevisedDropped
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {h : ℕ} {J : Ideal R}
structure Interval (z τ μ E : ℚ) : Prop where
  live : 0 ≤ τ
  order : τ < z
  limit : ∃ m, z < m ∧ m < μ ∧
    house*E^2*(1673/10000) ≤ 40000000 * (m-z+1673/10000*(z-τ)) * (z-τ)

theorem Quick.small (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows)
    (sd : Interval z τ (value M) E) : area5 P 3 ≤ 40000000 := by
  obtain ⟨hs,hg,m,hz,hu,hc⟩ := sd
  have hh := speed (I₀:={P}) (J₀:=∅) ss hs hg.le hz hu
    (by simpa using hf) (by simp)
  simp only [sum_singleton,sum_empty,mul_zero,add_zero,fiveCost] at hh
  have hp := house_pos
  have he := ss.scale.large
  have ht := sub_pos.mpr hg
  have hm := sub_pos.mpr hz
  have hv : 0 < (m-z+1673/10000*(z-τ)) * (z-τ) := by positivity
  apply le_of_mul_le_mul_left _ hv
  have h₀ : house * E ^ (5-3-divLevel P) ≤ house * E^2 := by
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    unfold divLevel
    split
    · simp only [show 5-3-1=1 from rfl,pow_one]
      have hh := ss.scale.ratio
      have h₁ : 1 ≤ E := by
        have hw : C ≤ G := by
          have h₀ := ss.weights.high 3
          rw [ss.weights.first] at h₀
          exact h₀
        have h₀ : (C:ℚ) ≤ G := by exact_mod_cast hw
        rw [hh] at h₀
        have hpos : (0:ℚ) < C := by exact_mod_cast ss.scale.pos
        nlinarith only [hpos,h₀]
      nlinarith
    exact le_rfl
  have hpos : 0 < house * E ^ (5-3-divLevel P) := by positivity
  rw [show area5 P 3/(house*E^(5-3-divLevel P))*(z-τ) =
    area5 P 3*(z-τ)/(house*E^(5-3-divLevel P)) by ring,←mul_div_assoc] at hh
  have h₁ := (div_le_iff₀ hpos).mp hh
  linarith only [h₁,hc,mul_le_mul_of_nonneg_right h₀ (by norm_num : (0:ℚ) ≤ 1673/10000)]
theorem Quick.axis_light (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hd : dim (jetIdeal P) = 3) : TwoLight P := by
  by_contra hn
  have h := jet_cost hf.prime hn (hf.dimP.trans hd.symm)
  rw [jetMass_top hf.prime hd,hf.dimP] at h
  have he := h.trans (hf.small ss sd)
  norm_num [p7000,Dual.V] at he
theorem Quick.linked_light (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hd : dim (jetIdeal P) = 2) : OneLight P := by
  by_contra hn
  have h := double_seed_price hf.prime hf.dimP hd hn
  have he := (mul_le_mul_of_nonneg_left (jetMass_floor hf.prime)
    (mul_nonneg (mul_nonneg (by norm_num) (show 0 ≤ Settlement.B by norm_num [Settlement.B])) (Nat.cast_nonneg _))).trans
    (h.trans (hf.small ss sd))
  norm_num [hd,p7000,Settlement.B] at he
theorem Quick.is_parent (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hs : seedIdeal P = ⊥) (hv : Nonconstant P 0) (hd : dim (jetIdeal P) ≠ 1) :
    ∃ axis, Parent P axis := by
  have hh := jet_dimension hf.prime
  have he := hf.dimP
  have : dim (jetIdeal P) = 2 ∨ dim (jetIdeal P) = 3 := by omega
  rcases this with h | h
  · exact ⟨false,hf.prime,he,hs,hv,h,hf.linked_light ss sd h⟩
  exact ⟨true,hf.prime,he,hs,hv,h,hf.axis_light ss sd h⟩
theorem Quick.nograph (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hs : Nonconstant P 3) (hm : P ≤ stamp g w₀ z₀) : pEquation ∉ P := by
  intro he
  have h₀ : area5 P 3 ≤ 42468807 := by
    exact (hf.small ss sd).trans (by norm_num)
  have h := graph_minimum (d:=2) hf.prime hf.dimP hs he hm
  have hh := (mul_le_mul_of_nonneg_left h (show 0 ≤ Settlement.B by norm_num [Settlement.B])).trans
    ((edge_t hf.dimP).trans h₀)
  norm_num [p7000,Settlement.B] at hh
theorem Quick.dependent_count (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (hi : seedIdeal P ≠ ⊥) (hs : Nonconstant P 3) (hz : On g w₀ P Γ) :
    (Γ.card:ℚ) ≤ 371882391 * area5 P 3 := by
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · simpa using mul_nonneg (show (0:ℚ) ≤ 371882391 by norm_num)
      ((show (0:ℚ) ≤ (14448/88024)^3 by positivity).trans (area5_floor hf.prime hf.dimP))
  have he := hf.nograph ss sd hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hh := surface_charge hf.prime hf.dimP hi he hz
  have hl := (edge_three hf.prime hf.dimP hs).1
  have ht := edge_t (d:=2) hf.dimP
  norm_num [p7000,Settlement.A,Settlement.B] at hh hl ht
  linarith only [hh,hl,ht,Nat.cast_nonneg (α:=ℚ) Γ.card]
theorem mass_two_extra (hp : P.IsPrime) (hd : dim P = 3) (ht : dim (jetIdeal P) = 1) :
    jetMass P ≤ degreeG P := by
  have hm := jet_steps hp 3
  rw [first_base] at hm
  have hb : dim (base (n:=4) P) = 2 := by have := base_step (n:=4) hp;omega
  have he : base (n:=3) (base (n:=4) P) = jetIdeal P := by rw [←first_base,extra_base]
  have hp' : (base (n:=4) P).IsPrime := hp.comap _
  have h₁ := cylinder_bound (n:=3) hp' (by rw [he,hb,ht])
    (l:=[jetBox]) (by simpa [ProperList] using jet_box_good) (by rw [he,ht];rfl)
  rw [he,List.map_cons,List.map_nil] at h₁
  have hl : ProperList [ray Ω 3,carry (incl Ω 3) jetBox] := by
    apply ProperList.cons
    · simpa [ProperList] using carry_good (incl Ω 3) jet_box_good
    exact varied_good _
  have h₂ := cylinder_bound (n:=4) hp (by rw [hd,hb]) hl (by rw [hb];rfl)
  have hs := carry_ray 3
  rw [projectVar_s,segment,←S_varied] at hs
  have hy := carry_jet 3
  rw [projectVar_s] at hy
  rw [List.map_cons,List.map_cons,List.map_nil,hs,hy,show ray Ω 4 = T from T_varied.symm] at h₂
  have hv : mixed P [T,S,«Y»] = mixed P [«Y»,S,T] :=
    mixed_perm ((repeat_pair S_good jet_good).cons T_good) hd.le
      (((List.Perm.swap «Y» S []).cons T).trans ((List.Perm.swap «Y» T [S]).trans
        ((List.Perm.swap S T []).cons «Y»)))
  rw [jetMass,ht,deg,ht,List.replicate_one,pow_one,degreeG,←hv]
  exact div_le_div_of_nonneg_right (h₁.trans h₂) (by norm_num)
theorem Quick.jet_min (hf : Quick N C z τ P) (ht : dim (jetIdeal P) = 1) (hs : Nonconstant P 3) :
    600 * jetMass P ≤ area5 P 3 := by
  have h := mass_two_extra hf.prime hf.dimP ht
  obtain ⟨h₁,h₂⟩ := edge_three hf.prime hf.dimP hs
  norm_num [Settlement.A,Settlement.B] at h₁ h₂
  linarith only [h₁,h₂,h,jetMass_nn P]
theorem two_one (hv : TwoLight P) : OneLight P := by
  by_contra hn
  obtain ⟨F,hF,H,_,hh⟩ := hv
  obtain ⟨h₀,h₁⟩ := one_free hn hF
  exact hh (P.sub_mem (P.mul_mem_right _ h₀) (P.mul_mem_right _ h₁))

theorem fixed_at_zero (hz : On g w₀ P Γ) (hu : ¬ Nonconstant P 0)
    (p : Ruling.Tuned.Agreement g w₀ Δ h) (hΓ : Γ ⊆ Δ) :
    (Γ.card:ℚ) ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := p
  obtain ⟨c,hc⟩ := not_forall_not.mp hu
  have he (z) (hx : z ∈ Γ) : point g w₀ z 0 = c := by
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hz z hx _ hc
  suffices Γ.card ≤ 1 by exact_mod_cast this
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact hp.inj (hΓ hx) (hΓ hy) (Ruling.Tuned.embed_injective ((he x hx).trans (he y hy).symm))
theorem Quick.others (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (sd : Interval z τ (value M) E)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ)
    (hb : ¬ ∃ axis, Parent P axis) : (Γ.card:ℚ) ≤ extra3 P := by
  have h₀ := area5_floor hf.prime hf.dimP
  have h₁ : 0 ≤ area5 P 3 := by linarith only [h₀]
  have h₂ : 6700000 * area5 P 3 ≤ extra3 P := by
    unfold extra3
    split <;> linarith only [h₁]
  have h₃ : 1 ≤ extra3 P := by linarith only [h₀,h₂]
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₃
  by_cases ha : Nonconstant P 3
  case neg => exact (single_s hz ha).trans h₃
  by_cases hj : dim (jetIdeal P) = 1
  · have h₄ := hf.jet_min hj ha
    have h₅ := hf.small ss sd
    have h₆ := jet_count pk ht.high hs hf.prime hj hz (by linarith only [h₄,h₅])
    linarith only [h₄,h₆,h₁,h₂]
  have hn : seedIdeal P ≠ ⊥ := fun he => hb (hf.is_parent ss sd he hv hj)
  have h₄ := hf.dependent_count ss sd hn ha hz
  have ho : OneLight P := by
    have hl := jet_dimension hf.prime
    have hd := hf.dimP
    have he : dim (jetIdeal P) = 2 ∨ dim (jetIdeal P) = 3 := by omega
    exact he.elim (hf.linked_light ss sd) (fun h => two_one (hf.axis_light ss sd h))
  rw [extra3,if_pos ho]
  linarith only [h₁,h₄]
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedDropped

section AgMerge_RevisedLines
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {j₁ i₁ : Bin} {cost e h : ℕ} {D : Settlement.Frame}
theorem jet_low_dim (hp : P.IsPrime) (hv : Nonconstant P 0) (hm : P ≤ stamp g w₀ z₀) :
    1 ≤ dim (jetIdeal P) := by
  have ht : (jetIdeal P).IsPrime := hp.comap _
  have hs : (jetIdeal (stamp g w₀ z₀)).IsPrime := (stamp_prime ..).comap _
  by_contra! hd
  have he := prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by omega)
  let f : JetRing := MvPolynomial.X 0 - MvPolynomial.C (point g w₀ z₀ 0)
  have hw (D₀ : Ideal R) : f ∈ jetIdeal D₀ ↔ shiftCoord 0 (point g w₀ z₀) ∈ D₀ := by
    rw [jetIdeal,Ideal.mem_comap]
    unfold f
    rw [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
    rfl
  exact hv _ ((hw P).mp (he.symm ▸ (hw _).mpr (shiftCoord_in _ _)))
theorem Late.line_others (hl : Late N C D.gate P 1 median) (ss : WindowSurvey N G C D.slope rows)
    (s : D.safe cost) (hm : D.mass < value M) (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hs : Γ ⊆ Δ)
    (hz : On g w₀ P Γ) (hb : ¬ Line P) : (Γ.card:ℚ) ≤ 61/10 * area5 P 1 := by
  have h₀ := area5_floor hl.prime hl.dimP
  have h₁ : 1 ≤ 61/10 * area5 P 1 := by linarith only [h₀]
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₁
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₁
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₁
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₁
  have hn : ¬TwoLight P := fun h => hb ⟨hl.prime,hl.dimP,hv,h₃,h₄,h⟩
  have hv' := jet_low_dim hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h => hz z hz' _ h)
  have hd := le_antisymm ((jet_dimension hl.prime).1.trans hl.dimP.le) hv'
  have hu := jet_cost hl.prime hn (hl.dimP.trans hd.symm)
  rw [hl.dimP] at hu
  have h₂ : area5 P 1 ≤ 4600000000000 := by
    have hh := line_limit (A₀:={P}) ss s hm (by simpa using hl)
    simp only [sum_singleton] at hh
    obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := s
    norm_num [Settlement.scale] at hs
    linarith only [hh,hs]
  norm_num [p7000] at hu
  have hc := jet_count pk ht.high hs hl.prime hd hz (by linarith only [hu,h₂])
  linarith only [h₀,hu,hc]
theorem Assignment.lines (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (ss : WindowSurvey N G C (e/1000) rows) (s : (Settlement.mkFrame M e i₁ j₁).safe cost)
    (pk : Ruling.Tuned.Agreement g w₀ Γ h) (ht : Span72 h) :
    ((failsLine Γ cut).card:ℚ) ≤ 28/1000*Settlement.scale := by
  let D := Settlement.mkFrame M e i₁ j₁
  have hgate : median < D.gate := by
    rw [show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]]
    exact s.2.2.1.trans (Settlement.Frame.ordered s).2.2.1
  have hm := Settlement.Frame.mass_upper s
  let B₀ := failsLine Γ cut
  let R₀ := B₀.image cut
  have hh (P) (hP : P ∈ R₀) : Late N C D.gate P 1 median ∧ ¬Line P := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hd,hb⟩ := mem_filter.mp hz
    have h := (sel.has z hz).late hgate (by omega)
    rw [hd] at h
    exact ⟨h,hb⟩
  have hl := line_limit (A₀:=R₀) ss s hm (fun i hi => (hh i hi).1)
  rw [←fiber_sum (I₀:=R₀) B₀ cut (fun i hi => mem_image_of_mem _ hi)]
  have hs : B₀ ⊆ Γ := Finset.filter_subset ..
  calc
    _ ≤ ∑ i ∈ R₀, 61/10 * area5 i 1 := sum_le_sum fun i hi =>
      (hh i hi).1.line_others ss s hm pk ht (fun _ hz => hs (fiber_mem.mp hz).1)
        (sel.fiber_on hs) (hh i hi).2
    _ ≤ _ := by
      rw [←mul_sum]
      obtain ⟨_,_,_,_,_,_,_,_,_,hs,_⟩ := s
      exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans hs
end Iris71.Certificate.Corridor.Section
end
end
end AgMerge_RevisedLines

set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {h : ℕ} {D : Settlement.Frame}
theorem still_static (hp : P.IsPrime) (hd : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ) (hx : jetMass P < 11)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 250590000000000000 = Δ.card) (ht : Span72 h) :
    (Γ.card:ℚ) ≤ Ruling.Tuned.trimRate 83960 * jetMass P ^ 3 := by
  obtain ⟨f,hf,he⟩ := prime_view hp jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  change Prime (fromJet f) at hf
  change jetIdeal P = Ideal.span {f} at he
  have hv : fromJet f ∈ P := by
    change f ∈ jetIdeal P
    rw [he];exact Ideal.mem_span_singleton_self _
  have hnz : f ≠ 0 := fun h => hf.ne_zero (by rw [h,map_zero])
  have hh : jetMass P = staticFee slots (fromJet f) := by
    rw [jetMass,deg,hd,he,List.replicate_succ,List.replicate_one,jet_area_eq hnz];ring
  rw [hh] at hx ⊢
  exact Ruling.Tuned.static_tuned pk hn ht hf (fixed_jet f) hx hs (fun z h => hz z h _ hv)

theorem defective (hp : P.IsPrime) (hd : dim P = 2) (hm : ¬ TwoLight P)
    (hj : dim (jetIdeal P) = 2)
    (hz : On g w₀ P Γ) (hs : Γ ⊆ Δ)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (hn : 250590000000000000 = Δ.card) (ht : Span72 h)
    (h₁ : area5 P 2 ≤ D.surfaces) (h₂ : D.surfaces < 11*Settlement.p) :
    (Γ.card:ℚ) ≤ D.rate * area5 P 2 := by
  have hm' := jet_cost hp hm (hd.trans hj.symm)
  rw [hd] at hm'
  have hx := jetMass_nn P
  have hp₀ : 0 < Settlement.p := by norm_num [Settlement.p]
  have he : jetMass P ≤ D.surfaces/Settlement.p := by
    apply (le_div_iff₀ hp₀).mpr
    rw [mul_comm]
    exact hm'.trans h₁
  have hy : jetMass P < 11 := he.trans_lt ((div_lt_iff₀ hp₀).mpr h₂)
  have hv := still_static hp hj hz hs hy pk hn ht
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hx
  rw [←pow_succ] at hb
  have hr : 155/100000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p ≤ D.rate :=
    le_max_right _ _
  have hc : Ruling.Tuned.trimRate 83960 ≤ 155/100000*Settlement.scale := by
    norm_num [Ruling.Tuned.trimRate,Dual.V,Settlement.scale]
  calc
    _ ≤ _ := hv
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num [Settlement.scale] : (0:ℚ) ≤ 155/100000*Settlement.scale)
    _ = (155/100000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p)*(Settlement.p*jetMass P) := by field_simp
    _ ≤ _ := mul_le_mul hr hm' (mul_nonneg hp₀.le hx)
      ((show (0:ℚ) ≤ 14175 by norm_num).trans (le_max_left _ _))

def includeSide (P : Ideal R) : Prop := Nonconstant P 3 ∧ Nonconstant P 4 ∧ OneLight P
def bothFees (J : Ideal R) := 14860000000 * edgeCost S J 1 + 29300000 * edgeCost T J 1
def budgetSide (D : Settlement.Frame) (J : Ideal R) :=
  D.rate * area5 J 2 + if includeSide J then bothFees J else 0

theorem surplus (hp : P.IsPrime) (hd : dim P = 2)
    (pk : Ruling.Tuned.Agreement g w₀ Δ h) (ht : Span72 h) (hn : 250590000000000000 = Δ.card)
    (hs : Γ ⊆ Δ) (hz : On g w₀ P Γ) (hb : ¬ Surface P)
    (ha : area5 P 2 ≤ D.surfaces) (hc : D.surfaces < 11*Settlement.p)
    (h₅ : includeSide P → edgeCost S P 1 ≤ 2813875)
    (h₆ : includeSide P → edgeCost T P 1 ≤ 31717083) :
    (Γ.card:ℚ) ≤ budgetSide D P := by
  have h₀ := area5_floor hp hd
  have h₃' := area5_nn P 2
  have ht' := edge_nn (d:=1) T_good hd
  have hs' := edge_nn (d:=1) S_good hd
  have h₁ : D.rate * area5 P 2 ≤ budgetSide D P := by
    apply le_add_of_nonneg_right
    split
    · unfold bothFees; positivity
    exact le_rfl
  have h₄' : 14175 * area5 P 2 ≤ D.rate * area5 P 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) h₃'
  have h₂ : 1 ≤ budgetSide D P := by norm_num at h₀; linarith only [h₀,h₁,h₄']
  rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
  · exact le_trans (by simp) h₂
  by_cases hv : Nonconstant P 0
  case neg => exact (fixed_at_zero hz hv pk hs).trans h₂
  by_cases h₃ : Nonconstant P 3
  case neg => exact (single_s hz h₃).trans h₂
  by_cases h₄ : Nonconstant P 4
  case neg => exact (single_t hz h₄).trans h₂
  have hh₀ : P ≤ stamp g w₀ z := fun _ h => hz z hz' _ h
  have he := jet_low_dim hp hv hh₀
  have hj := (jet_dimension hp).1.trans hd.le
  by_cases hh : TwoLight P
  · have hi : includeSide P := ⟨h₃,h₄,two_one hh⟩
    have h₇ : seedIdeal P ≠ ⊥ := fun h => hb ⟨hp,hd,h,hv,hh⟩
    have hf : pEquation ∉ P := by
      intro he
      have hx := (graph_minimum (d:=1) hp hd h₃ he hh₀).trans (h₆ hi)
      norm_num [p7000] at hx
    have hu := edge_charge (d:=1) hp hd h₇ hf hz
    rw [budgetSide,if_pos hi,bothFees]
    norm_num [p7000] at hu
    linarith only [hu,ht',hs',h₄',h₃']
  by_cases hf : dim (jetIdeal P) = 2
  · exact (defective hp hd hh hf hz hs pk hn ht ha hc).trans h₁
  have h₈ : dim (jetIdeal P) = 1 := by omega
  by_cases hL : OneLight P
  case neg =>
    have hy := seed_price (n:=p7000) hp (by rw [hd,h₈]) (.inr ⟨rfl,hL⟩)
    rw [hd] at hy
    norm_num [p7000,Settlement.B] at hy
    norm_num [Settlement.p] at hc
    have ht' := jet_count pk ht.high hs hp h₈ hz (by linarith only [ha,hc,hy])
    linarith only [hy,ht',h₄',h₁,h₃']
  have hi : includeSide P := ⟨h₃,h₄,hL⟩
  rw [budgetSide,if_pos hi,bothFees]
  by_cases hI : dim (removeOne 3 P) = 2
  · have hv' := trace_forward hp hd h₈ hI
    have hu := jet_count_four pk ht.high hs hp h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
    linarith only [hu,h₄',h₃',hv',ht',hs']
  have hu := broad_fee pk ht.high hs hp hd h₈ hI hz (h₆ hi)
  linarith only [hu,h₄',h₃']
end Iris71.Certificate.Corridor.Section
end
end
