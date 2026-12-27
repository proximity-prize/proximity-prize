import ProximityPrize.SubmissionLower.Sky065
import ProximityPrize.SubmissionLower.SkyStart
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option linter.unusedSectionVars false
/- IrisDual -/
section
namespace Iris71.Dual
open Certificate Certificate.Data Data Finset
universe u v
variable {κ : Type v} {ι : Type u} {I : Finset ι} {r : ι → Entry} {Q : ℚ}
theorem bound1080 {i : ℕ} (hi : i < 3) :
    Bound second params1080 catalog1080 (bin1080 i) 21000000000 := by
  interval_cases i
  · exact Plan1080_0.bound0
  · exact Plan1080_0.bound1
  · exact Plan1080_0.bound2
theorem Sources.bound1080 {L : Layers (val params1080.mass)}
    (h : Sources κ params1080 second catalog1080 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 210000/1000 := by
  obtain ⟨i,hi,hs,hv⟩ := select1080.{u,v,u,v,u,v,u,v,u} h.pressure
  apply (h.sum_bound hs hv (Dual.bound1080 hi)).trans
  norm_num [val,rat,unit]
end Iris71.Dual
end


/- AtlasTotal71 -/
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
open Iris71.Certificate.Data Iris71.Dual.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
theorem accounted_second {tab : Layers (val params1080.mass)} (ss : Survey N G C Dual.E₂ params1080 tab)
    (hh : Accounted N C Dual.E₂ params1080 tab Dual.second catalog1080 Γ (3500/100*Census.scale))
    (hc : 250500000000000000 = Γ.card) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.sources ss hi hl ht (hp.pressure ss.left)).bound1080
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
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
def Clear (p : Certificate.Parameters) (n : ℕ) : Prop :=
  ∀ {N : Net Ω (Fin 5)} {G C : ℕ} {Γ : Finset K} {tab : Layers (Dual.val p.mass)},
    Survey N G C Dual.E₁ p tab →
    Accounted N C Dual.E₁ p tab Dual.first catalog880 Γ (n/100000000*Census.scale) →
    250500000000000000 = Γ.card →
    Shadow N C (Certificate.shadowEdge (Dual.val p.gap)) (Certificate.shadowRate (Dual.val p.gap)) → False

theorem first_complete (laws : Laws params880 Dual.first catalog880 Dual.E₁) (sl : Slender)
    (billWide : Clear paramsWide 1253020176) (bill880 : Clear params880 1029795410) (billBase : Clear paramsBase 1024210244) (pk : Packet g w₀ Γ h)
    (d : Supply g w₀ Γ h U₁) (lo : 980 ≤ h) (hi : h ≤ 5433) (hm : h ≤ 1514)
    (hc : 250500000000000000 = Γ.card) : False := by
  have ht := tuning_first lo hm
  obtain ⟨hq,hp⟩ := laws pk ht (Or.inl le_rfl)
  rcases high_or_shadow d (scale_first lo hi) d.pattern_first (z:=gate paramsWide)
      (by norm_num [gate,start,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat]) (by decide)
    with th|hShWide
  · have hv : DivCost ((scale_first lo hi).net g w₀ Γ) (3*h*1000) paramsWide g w₀ Γ (424120176/100000000) := by
      exact priced th hq rfl (by norm_num [paramsWide,params880,cfg880G]) (sl pk lo hi false)
        (Dual.val paramsWide.mass-1/100000000)
         (by norm_num [jointPrice,Census.scale,gate,start,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (6535368/100000000) (77741251/100000000) (3573483/100000000) (807653147/100000000) (25345578/100000000) (172121451/100000000)
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsWide,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
         (by norm_num [CheapStatic,paramsWide,params880,cfg880G]) (by norm_num [Dual.E₁])
    have ss := survey d (scale_first lo hi) d.pattern_first recipeWide
    have hh := ss.account designedWide schedWide pk ht (by norm_num [Dual.first])
      (show CheapStatic paramsWide from cheap_first) (fun _ hz => (scale_first lo hi).sample hz)
      hq hp hv (τ:=1253020176/100000000) (by norm_num)
    apply billWide ss hh hc
    have h₀ : Certificate.shadowRate (Dual.val paramsWide.gap) = 0 := by
      norm_num [Certificate.shadowRate,Certificate.shadowBase,Certificate.shadowHigh,
        paramsWide,params880,Dual.val,Dual.unit,Certificate.rat]
    rw [h₀]
    intro j r d hj q
    simpa using q.four.bound
  rcases high_or_shadow d (scale_first lo hi) d.pattern_first (z:=gate params880)
      (by norm_num [gate,start,params880,Dual.val,Dual.unit,Certificate.rat]) (by decide)
    with th|hSh880
  · have hv : DivCost ((scale_first lo hi).net g w₀ Γ) (3*h*1000) params880 g w₀ Γ (200895410/100000000) := by
      exact priced th hq rfl (by norm_num [params880,cfg880G]) (sl pk lo hi false)
        (Dual.val params880.mass-1/100000000)
         (by norm_num [jointPrice,Census.scale,gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
         (12070884/100000000) (107290526/100000000) (9108999/100000000) (656363737/100000000) (36631346/100000000) (88900327/100000000)
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
         (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
         (by norm_num [CheapStatic,params880,cfg880G]) (by norm_num [Dual.E₁])
    have ss := survey d (scale_first lo hi) d.pattern_first recipe880
    have hh := ss.account designed880 sched880 pk ht (by norm_num [Dual.first])
      (show CheapStatic params880 from cheap_first) (fun _ hz => (scale_first lo hi).sample hz)
      hq hp hv (τ:=1029795410/100000000) (by norm_num)
    apply bill880 ss hh hc
    have hs : Certificate.shadowRate (Dual.val params880.gap) = 256/100 := by
      norm_num [Certificate.shadowRate,Certificate.shadowBase,Certificate.shadowHigh,
        Certificate.shadowSlope,params880,Dual.val,Dual.unit,Certificate.rat]
    have hz : Certificate.shadowEdge (Dual.val params880.gap) = gate paramsWide := by
      norm_num [Certificate.shadowEdge,Certificate.shadowGate,Certificate.shadowHigh,
        Certificate.shadowBase,Certificate.shadowTop,paramsWide,params880,params880,
        gate,start,Dual.val,Dual.unit,Certificate.rat]
    rw [hs,hz]
    exact @hShWide
  have hv : DivCost ((scale_first lo hi).net g w₀ Γ) (3*h*1000) paramsBase g w₀ Γ (195310244/100000000) := by
    have th := tight d (scale_first lo hi) d.pattern_first (z:=gate paramsBase)
      (by norm_num [gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
      (reserve_full _ (by norm_num [gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])) (by decide)
    exact priced th.priced hq rfl (by norm_num [paramsBase,cfg880G]) (sl pk lo hi true)
      (Dual.val paramsBase.mass-1/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (32137479/100000000) (129073678/100000000) (29175594/100000000) (576724690/100000000) (84050484/100000000) (115535070/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num [CheapStatic,paramsBase,cfg880G]) (by norm_num [Dual.E₁])
  have ss := survey d (scale_first lo hi) d.pattern_first recipeBase
  have hh := ss.account designedBase schedBase pk ht (by norm_num [Dual.first])
    (show CheapStatic paramsBase from cheap_first) (fun _ hz => (scale_first lo hi).sample hz)
    hq hp hv (τ:=1024210244/100000000) (by norm_num)
  apply billBase ss hh hc
  have hs : Certificate.shadowRate (Dual.val paramsBase.gap) = 256/100 := by
    norm_num [Certificate.shadowRate,Certificate.shadowBase,Certificate.shadowHigh,
      Certificate.shadowSlope,paramsBase,Dual.val,Dual.unit,Certificate.rat]
  have hz : Certificate.shadowEdge (Dual.val paramsBase.gap) = gate params880 := by
    norm_num [Certificate.shadowEdge,Certificate.shadowGate,Certificate.shadowHigh,
      Certificate.shadowBase,Certificate.shadowTop,params880,paramsBase,params880,
      gate,start,Dual.val,Dual.unit,Certificate.rat]
  rw [hs,hz]
  exact @hSh880
theorem second_cost (l : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    SecondDiv := by
  intro g w Γ h U₁ pk d lo hi
  have th := tight d (scale_second lo hi) (d.pattern_second lo) (z:=gate params1080)
    (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
    (reserve_full _ (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])) (by decide)
  exact priced th.priced (l pk (tuning_second lo hi) (Or.inr lo)).1 rfl
    (by norm_num [params1080,cfg1080G]) (sl pk (by omega) hi true) (Dual.val params1080.mass-1/100000000)
     (by norm_num [jointPrice,Census.scale,gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
     (8380655/100000000) (113862316/100000000) (6070691/100000000) (543307225/100000000) (20483426/100000000) (211287416/100000000)
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num [CheapStatic,params1080,cfg1080G]) (by norm_num [Dual.E₁])
theorem high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender)
    (billWide : Clear paramsWide 1253020176) (bill880 : Clear params880 1029795410) (billBase : Clear paramsBase 1024210244) :
    GoalPacket7101.ExcludeSea 250500000000000000 980 5433 := by
  intro r g Γ B V F a w H hc hv lo hi hlift
  obtain ⟨U,d⟩ := obtain_supply H hv lo hi hlift
  have hl : 980 ≤ B.natDegree-a := by omega
  have hu : B.natDegree-a ≤ 5433 := by omega
  have hp : Packet g w Γ (B.natDegree-a) := ⟨r,B,V,F,a,H,hv,by omega,hc,hlift⟩
  rcases lt_or_ge (B.natDegree-a) 1515 with h|h
  · exact first_complete l sl billWide bill880 billBase hp d hl hu (by omega) hc
  have ht := tuning_second h hu
  obtain ⟨hq,hp'⟩ := l' hp ht (Or.inr h)
  have ss := second_survey d h hu
  apply accounted_second ss _ hc
  exact ss.account designed1080 sched1080 hp ht (by norm_num [Dual.second])
    cheap_second (fun _ hz => (scale_second h hu).sample hz) hq hp' (second_cost l' sl hp d h hu) (by norm_num)
end DivisorBox
end Iris71.Geo
end
end
