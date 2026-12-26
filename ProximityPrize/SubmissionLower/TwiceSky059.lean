import ProximityPrize.SubmissionLower.TwiceSky065
import ProximityPrize.SubmissionLower.TwiceSkyBin1
import ProximityPrize.SubmissionLower.TwiceSkyBin2
import ProximityPrize.SubmissionLower.TwiceSkyBin3
import ProximityPrize.SubmissionLower.TwiceSkyBin4
import ProximityPrize.SubmissionLower.TwiceSkyBin5
import ProximityPrize.SubmissionLower.TwiceSkyVote0
import ProximityPrize.SubmissionLower.TwiceSkyVote1
import ProximityPrize.SubmissionLower.TwiceSkyVote2
import ProximityPrize.SubmissionLower.TwiceSkyVote3
import ProximityPrize.SubmissionLower.TwiceSkyVote4
import ProximityPrize.SubmissionLower.TwiceSkyVote5
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisSchedule -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
theorem validBin880_1 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 4530 ≤ Q) :
    (bin880 1).LinkedValid (paramsFor880 1) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_1Gbound x hQ h, fun x h => rows880_1Hbound x hQ h,
    fun x h => rows880_1Jbound x hQ h,
    fun x h m => rows880_1gbound x hQ h m, fun x h m => rows880_1hbound x hQ h m,
    fun x h m => rows880_1Bbound x h m⟩
theorem validBin880_2 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5200 ≤ Q) :
    (bin880 2).LinkedValid (paramsFor880 2) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_2Gbound x hQ h, fun x h => rows880_2Hbound x hQ h,
    fun x h => rows880_2Jbound x hQ h,
    fun x h m => rows880_2gbound x hQ h m, fun x h m => rows880_2hbound x hQ h m,
    fun x h m => rows880_2Bbound x h m⟩
theorem validBin880_3 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5840 ≤ Q) :
    (bin880 3).LinkedValid (paramsFor880 3) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_3Gbound x hQ h, fun x h => rows880_3Hbound x hQ h,
    fun x h => rows880_3Jbound x hQ h,
    fun x h m => rows880_3gbound x hQ h m, fun x h m => rows880_3hbound x hQ h m,
    fun x h m => rows880_3Bbound x h m⟩
theorem validBin880_4 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6420 ≤ Q) :
    (bin880 4).LinkedValid (paramsFor880 4) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_4Gbound x hQ h, fun x h => rows880_4Hbound x hQ h,
    fun x h => rows880_4Jbound x hQ h,
    fun x h m => rows880_4gbound x hQ h m, fun x h m => rows880_4hbound x hQ h m,
    fun x h m => rows880_4Bbound x h m⟩
theorem validBin880_5 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7090 ≤ Q) :
    (bin880 5).LinkedValid (paramsFor880 5) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rows880_5Gbound x hQ h, fun x h => rows880_5Hbound x hQ h,
    fun x h => rows880_5Jbound x hQ h,
    fun x h m => rows880_5gbound x hQ h m, fun x h m => rows880_5hbound x hQ h m,
    fun x h m => rows880_5Bbound x h m⟩
theorem select880 {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 params880.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 params880.gap) (rat 100000000 205000) Q) :
    ∃ i < 6, (bin880 i).Selected L Q ∧ (bin880 i).LinkedValid (paramsFor880 i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 4530) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,X880_0pay⟩,validBin880_0.link⟩
  rcases lt_or_ge Q (rat 200 5200) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,X880_1pay H lo1⟩,validBin880_1 lo1⟩
  rcases lt_or_ge Q (rat 200 5840) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,X880_2pay H lo2⟩,validBin880_2 lo2⟩
  rcases lt_or_ge Q (rat 200 6420) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,X880_3pay H lo3⟩,validBin880_3 lo3⟩
  rcases lt_or_ge Q (rat 200 7090) with hi|lo5
  · exact ⟨4,by decide,⟨hi.le,X880_4pay H lo4⟩,validBin880_4 lo4⟩
  exact ⟨5,by decide,⟨(cap880 H).le,X880_5pay H lo5⟩,validBin880_5 lo5⟩
theorem validBinBase_1 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 4530 ≤ Q) :
    (binBase 1).LinkedValid (paramsForBase 1) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_1Gbound x hQ h, fun x h => rowsBase_1Hbound x hQ h,
    fun x h => rowsBase_1Jbound x hQ h,
    fun x h m => rowsBase_1gbound x hQ h m, fun x h m => rowsBase_1hbound x hQ h m,
    fun x h m => rowsBase_1Bbound x h m⟩
theorem validBinBase_2 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5200 ≤ Q) :
    (binBase 2).LinkedValid (paramsForBase 2) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_2Gbound x hQ h, fun x h => rowsBase_2Hbound x hQ h,
    fun x h => rowsBase_2Jbound x hQ h,
    fun x h m => rowsBase_2gbound x hQ h m, fun x h m => rowsBase_2hbound x hQ h m,
    fun x h m => rowsBase_2Bbound x h m⟩
theorem validBinBase_3 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 5840 ≤ Q) :
    (binBase 3).LinkedValid (paramsForBase 3) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_3Gbound x hQ h, fun x h => rowsBase_3Hbound x hQ h,
    fun x h => rowsBase_3Jbound x hQ h,
    fun x h m => rowsBase_3gbound x hQ h m, fun x h m => rowsBase_3hbound x hQ h m,
    fun x h m => rowsBase_3Bbound x h m⟩
theorem validBinBase_4 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 6420 ≤ Q) :
    (binBase 4).LinkedValid (paramsForBase 4) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_4Gbound x hQ h, fun x h => rowsBase_4Hbound x hQ h,
    fun x h => rowsBase_4Jbound x hQ h,
    fun x h m => rowsBase_4gbound x hQ h m, fun x h m => rowsBase_4hbound x hQ h m,
    fun x h m => rowsBase_4Bbound x h m⟩
theorem validBinBase_5 {ι κ : Type*} {Q : ℚ} (hQ : rat 200 7090 ≤ Q) :
    (binBase 5).LinkedValid (paramsForBase 5) Q ι κ :=
  ⟨Table.ok.sound (by decide +kernel),
    fun x h => rowsBase_5Gbound x hQ h, fun x h => rowsBase_5Hbound x hQ h,
    fun x h => rowsBase_5Jbound x hQ h,
    fun x h m => rowsBase_5gbound x hQ h m, fun x h m => rowsBase_5hbound x hQ h m,
    fun x h m => rowsBase_5Bbound x h m⟩
theorem selectBase {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 paramsBase.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 paramsBase.gap) (rat 100000000 205000) Q)
    (limit : Q ≤ rat 200 7864) :
    ∃ i < 6, (binBase i).Selected L Q ∧ (binBase i).LinkedValid (paramsForBase i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 4530) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,XBase_0pay⟩,validBinBase_0.link⟩
  rcases lt_or_ge Q (rat 200 5200) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,XBase_1pay H lo1⟩,validBinBase_1 lo1⟩
  rcases lt_or_ge Q (rat 200 5840) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,XBase_2pay H lo2⟩,validBinBase_2 lo2⟩
  rcases lt_or_ge Q (rat 200 6420) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,XBase_3pay H lo3⟩,validBinBase_3 lo3⟩
  rcases lt_or_ge Q (rat 200 7090) with hi|lo5
  · exact ⟨4,by decide,⟨hi.le,XBase_4pay H lo4⟩,validBinBase_4 lo4⟩
  exact ⟨5,by decide,⟨limit,XBase_5pay H lo5⟩,validBinBase_5 lo5⟩
end Iris71.Certificate.Data
end

/- IrisDual -/
section
namespace Iris71.Dual
open Certificate Certificate.Data Data Finset
universe u v
variable {κ : Type v} {ι : Type u} {I : Finset ι} {r : ι → Entry} {Q : ℚ}
theorem bound880 {i : ℕ} (hi : i < 6) :
    Bound first (paramsFor880 i) catalog880 (bin880 i) 24132760712 := by
  interval_cases i
  · exact Plan880_0.bound0
  · exact Plan880_1.bound1
  · exact Plan880_2.bound2
  · exact Plan880_3.bound3
  · exact Plan880_4.bound4
  · exact Plan880_5.bound5
theorem boundBase {i : ℕ} (hi : i < 6) :
    Bound first (paramsForBase i) catalog880 (binBase i) 24171044531 := by
  interval_cases i
  · exact PlanBase_0.bound0
  · exact PlanBase_1.bound1
  · exact PlanBase_2.bound2
  · exact PlanBase_3.bound3
  · exact PlanBase_4.bound4
  · exact PlanBase_5.bound5
theorem bound1080 {i : ℕ} (hi : i < 3) :
    Bound second params1080 catalog1080 (bin1080 i) 21000000000 := by
  interval_cases i
  · exact Plan1080_0.bound0
  · exact Plan1080_0.bound1
  · exact Plan1080_0.bound2
theorem LinkedSources.bound880 {L : Layers (val params880.mass)}
    (h : LinkedSources κ params880 first catalog880 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 24132760712/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := select880 (ι:=ι) (κ:=κ) h.pressure
  have hh : LinkedSources κ (paramsFor880 i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.bound880 hi)).trans
  norm_num [val,rat,unit]
theorem LinkedSources.boundBase {L : Layers (val paramsBase.mass)}
    (h : LinkedSources κ paramsBase first catalog880 I r L Q) (hq : Q ≤ rat 200 7864) :
    (∑ i ∈ I, (r i).N) ≤ 24171044531/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := selectBase (ι:=ι) (κ:=κ) h.pressure hq
  have hh : LinkedSources κ (paramsForBase i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.boundBase hi)).trans
  norm_num [val,rat,unit]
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
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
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
theorem accounted_first {tab : Layers (val params880.mass)} (ss : Survey N G C Dual.E₁ params880 tab)
    (hh : Accounted N C Dual.E₁ params880 tab Dual.first catalog880 Γ (917239287/100000000*Census.scale))
    (hc : 250500000000000000 = Γ.card) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hSh : Shadow N C Certificate.shadowGate (Certificate.shadowRate (val params880.gap)) := by
    have h₀ : Certificate.shadowRate (val params880.gap) = 0 := by
      norm_num [Certificate.shadowRate,Certificate.shadowBase,params880,Dual.val,Dual.unit,Certificate.rat]
    rw [h₀]
    intro j r d hj q
    simpa using q.four.bound
  have hu := (h.linked_sources ss hi hl ht hSh hp).bound880
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem accounted_base {tab : Layers (val paramsBase.mass)} (ss : Survey N G C Dual.E₁ paramsBase tab)
    (hh : Accounted N C Dual.E₁ paramsBase tab Dual.first catalog880 Γ (878955468/100000000*Census.scale))
    (hc : 250500000000000000 = Γ.card)
    (hSh : Shadow N C Certificate.shadowGate (Certificate.shadowRate (val paramsBase.gap))) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hx := (capBase (hp.pressure ss.left)).le
  have hu := (h.linked_sources ss hi hl ht hSh hp).boundBase hx
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem accounted_second {tab : Layers (val params1080.mass)} (ss : Survey N G C Dual.E₂ params1080 tab)
    (hh : Accounted N C Dual.E₂ params1080 tab Dual.second catalog1080 Γ (3500/100*Census.scale))
    (hc : 250500000000000000 = Γ.card) : False := by
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.sources ss hi hl ht (hp.pressure ss.left)).bound1080
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem high_ranges (h₁ : FirstRange) (h₂ : SecondRange) : GoalPacket7101.ExcludeHill 250500000000000000 964 5411 := by
  intro r g Γ B V F a w H hc hv lo hi hlift
  obtain ⟨U,d⟩ := obtain_supply H hv lo hi hlift
  have hl : 964 ≤ B.natDegree-a := by omega
  have hu : B.natDegree-a ≤ 5411 := by omega
  have hp : Packet g w Γ (B.natDegree-a) := ⟨r,B,V,F,a,H,hv,by omega,hc,hlift⟩
  rcases lt_or_ge (B.natDegree-a) 1468 with h|h
  · exact accounted_first (first_survey d hl hu) (h₁ hp d hl hu (by omega)) hc
  exact accounted_second (second_survey d h hu) (h₂ hp d h hu) hc
end Iris71.Geo
end
end

/- AtlasJoin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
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
open Iris71.Dual.Data
theorem all_high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂)
    (a : FirstDiv) (b : SecondDiv) : GoalPacket7101.ExcludeHill 250500000000000000 964 5411 := by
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

/- AtlasDivJoin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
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
theorem first_cost (l : Laws params880 Dual.first catalog880 Dual.E₁) (sl : Slender) :
    FirstDiv := by
  intro g w Γ h U₁ pk d lo hi hm
  have ht := tuning_first lo hm
  obtain ⟨hq,hp⟩ := l pk ht (Or.inl le_rfl)
  rcases high_or_shadow d (scale_first lo hi) d.pattern_first (z:=gate params880)
      (by norm_num [gate,start,params880,Dual.val,Dual.unit,Certificate.rat]) (by decide)
    with th|hSh
  · exact priced th hq rfl (by norm_num [params880,cfg880G]) (sl pk lo hi)
      (Dual.val params880.mass-1/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,params880,Dual.val,Dual.unit,Certificate.rat])
       (13251815/100000000) (105390369/100000000) (10549221/100000000) (583718419/100000000) (37845515/100000000) (87175353/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params880,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num [CheapStatic,params880,cfg880G]) (by norm_num [Dual.E₁])
  exfalso
  have hv : DivCost ((scale_first lo hi).net g w Γ) (3*(h-19)*1000) paramsBase g w Γ (89455468/100000000) := by
    have th := tight d (scale_first lo hi) d.pattern_first (z:=gate paramsBase)
      (by norm_num [gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
      (reserve_full _ (by norm_num [gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])) (by decide)
    exact priced th.priced hq rfl (by norm_num [paramsBase,cfg880G]) (sl pk lo hi)
      (Dual.val paramsBase.mass-1/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (30442908/100000000) (120637164/100000000) (27740314/100000000) (530817405/100000000) (77938063/100000000) (61700000/100000000)
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,paramsBase,Dual.val,Dual.unit,Certificate.rat])
       (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
       (by norm_num [CheapStatic,paramsBase,cfg880G]) (by norm_num [Dual.E₁])
  have ss := survey d (scale_first lo hi) d.pattern_first recipeBase
  have hh := ss.account designedBase schedBase pk ht (by norm_num [Dual.first])
    (show CheapStatic paramsBase from cheap_first) (fun _ hz => (scale_first lo hi).sample hz)
    hq hp hv (τ:=878955468/100000000) (by norm_num)
  have hc : 250500000000000000 = Γ.card := by
    obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := pk
    exact hc
  apply accounted_base ss hh hc
  have hs : Certificate.shadowRate (Dual.val paramsBase.gap) = 256/100 := by
    norm_num [Certificate.shadowRate,Certificate.shadowBase,Certificate.shadowSlope,
      paramsBase,Dual.val,Dual.unit,Certificate.rat]
  have hz : Certificate.shadowGate = gate params880 := by
    norm_num [Certificate.shadowGate,Certificate.shadowHigh,params880,gate,start,
      Dual.val,Dual.unit,Certificate.rat]
  rw [hs,hz]
  exact @hSh
theorem second_cost (l : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    SecondDiv := by
  intro g w Γ h U₁ pk d lo hi
  have th := tight d (scale_second lo hi) (d.pattern_second lo) (z:=gate params1080)
    (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
    (reserve_full _ (by norm_num [gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])) (by decide)
  exact priced th.priced (l pk (tuning_second lo hi) (Or.inr lo)).1 rfl
    (by norm_num [params1080,cfg1080G]) (sl pk (by omega) hi) (Dual.val params1080.mass-1/100000000)
     (by norm_num [jointPrice,Census.scale,gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,params1080,Dual.val,Dual.unit,Certificate.rat])
     (8717231/100000000) (107363720/100000000) (6504289/100000000) (512869743/100000000) (21459256/100000000) (92091215/100000000)
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num [jointPrice,Census.scale,gate,start,stopAt,house,Dual.A,Dual.B,Dual.V,Dual.E₁,params1080,Dual.val,Dual.unit,Certificate.rat])
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num [CheapStatic,params1080,cfg1080G]) (by norm_num [Dual.E₁])
theorem high (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (sl : Slender) :
    GoalPacket7101.ExcludeHill 250500000000000000 964 5411 :=
  all_high l l' (first_cost l sl) (second_cost l' sl)
theorem high_four (l : Laws params880 Dual.first catalog880 Dual.E₁)
    (l' : Laws params1080 Dual.second catalog1080 Dual.E₂) (q : Four) : GoalPacket7101.ExcludeHill 250500000000000000 964 5411 :=
  high l l' (slender q)
end DivisorBox
end Iris71.Geo
end
end
end Twice
