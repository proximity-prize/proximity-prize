import ProximityPrize.SubmissionLower.TwiceSkyInvoice
import ProximityPrize.SubmissionLower.TwiceSkyProofTable01
set_option linter.all false
set_option Elab.async false

namespace Twice

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option linter.unusedSectionVars false
namespace Iris71.Certificate.Data
def grid880 : ℕ → Bin
  | 0 => tier880Start
  | 1 => tier880Tier01
  | 2 => tier880Tier02
  | 3 => tier880Tier03
  | 4 => tier880Tier04
  | 5 => tier880Tier05
  | _ => tier880Tier06
def cuts880 : ℕ → Cutoffs880
  | 0 => ⟨params880.U₀, params880.U₁, params880.h₀, params880.h₁, params880.B₀, params880.B₁⟩
  | 1 => ⟨5880000, 5880000, 5620000, 5620000, 5383539, 5687945⟩
  | 2 => ⟨6220000, 6220000, 5900000, 5900000, 5680000, 5873733⟩
  | 3 => ⟨6200000, 6220000, 5920000, 5940000, 5677121, 5828215⟩
  | 4 => ⟨6060000, 6080000, 5920000, 5920000, 5675474, 5840000⟩
  | 5 => ⟨6040000, 6040000, 5840000, 5840000, 5663658, 5860000⟩
  | _ => ⟨6540000, 6540000, 5820000, 5820000, 5643138, 5880000⟩
def gridParams880 (i : ℕ) : Parameters :=
  let w := cuts880 i
  { params880 with
    U₀ := w.g₀
    U₁ := w.g₁
    h₀ := w.h₀
    h₁ := w.h₁
    B₀ := w.c₀
    B₁ := w.c₁ }
theorem select880 {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 params880.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 params880.gap) (rat 100000000 205000) Q) :
    ∃ i < 7, (grid880 i).Selected L Q ∧ (grid880 i).LinkedValid (gridParams880 i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 1750) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,X880_0pay⟩,validBin880Start.link⟩
  rcases lt_or_ge Q (rat 200 4240) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,X880Tier01pay H lo1⟩,validBin880Tier01 lo1⟩
  rcases lt_or_ge Q (rat 200 4824) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,X880Tier02pay H lo2⟩,validBin880Tier02 lo2⟩
  rcases lt_or_ge Q (rat 200 5412) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,X880Tier03pay H lo3⟩,validBin880Tier03 lo3⟩
  rcases lt_or_ge Q (rat 200 5971) with hi|lo5
  · exact ⟨4,by decide,⟨hi.le,X880Tier04pay H lo4⟩,validBin880Tier04 lo4⟩
  rcases lt_or_ge Q (rat 200 6689) with hi|lo6
  · exact ⟨5,by decide,⟨hi.le,X880Tier05pay H lo5⟩,validBin880Tier05 lo5⟩
  exact ⟨6,by decide,⟨(cap880 H).le,X880Tier06pay H lo6⟩,validBin880Tier06 lo6⟩
def gridBase : ℕ → Bin
  | 0 => tierBaseStart
  | 1 => tierBaseTier01
  | 2 => tierBaseTier02
  | 3 => tierBaseTier03
  | _ => tierBaseTier04
def cutsBase : ℕ → Cutoffs880
  | 0 => ⟨paramsBase.U₀, paramsBase.U₁, paramsBase.h₀, paramsBase.h₁, paramsBase.B₀, paramsBase.B₁⟩
  | 1 => ⟨5520000, 5520000, 5400000, 5400000, 5300000, 5300000⟩
  | 2 => ⟨5800000, 5800000, 5720000, 5720000, 5580000, 5597830⟩
  | 3 => ⟨5920000, 5920000, 5740000, 5760000, 5820000, 5858821⟩
  | _ => ⟨6800000, 6800000, 5920000, 5920000, 5828215, 5849318⟩
def gridParamsBase (i : ℕ) : Parameters :=
  let w := cutsBase i
  { paramsBase with
    U₀ := w.g₀
    U₁ := w.g₁
    h₀ := w.h₀
    h₁ := w.h₁
    B₀ := w.c₀
    B₁ := w.c₁ }
theorem selectBase {ι κ : Type*} {Q : ℚ} {L : Layers (rat 100000000 paramsBase.mass)}
    (H : Pressure L (rat 100000000 250000) (rat 100000000 paramsBase.gap) (rat 100000000 205000) Q) :
    ∃ i < 5, (gridBase i).Selected L Q ∧ (gridBase i).LinkedValid (gridParamsBase i) Q ι κ := by
  rcases lt_or_ge Q (rat 200 1750) with hi|lo1
  · exact ⟨0,by decide,⟨hi.le,XBase_0pay⟩,validBinBaseStart.link⟩
  rcases lt_or_ge Q (rat 200 5378) with hi|lo2
  · exact ⟨1,by decide,⟨hi.le,XBaseTier01pay H lo1⟩,validBinBaseTier01 lo1⟩
  rcases lt_or_ge Q (rat 200 6444) with hi|lo3
  · exact ⟨2,by decide,⟨hi.le,XBaseTier02pay H lo2⟩,validBinBaseTier02 lo2⟩
  rcases lt_or_ge Q (rat 200 7352) with hi|lo4
  · exact ⟨3,by decide,⟨hi.le,XBaseTier03pay H lo3⟩,validBinBaseTier03 lo3⟩
  exact ⟨4,by decide,⟨(capBase H).le,XBaseTier04pay H lo4⟩,validBinBaseTier04 lo4⟩
end Iris71.Certificate.Data

/- IrisDual -/
section
namespace Iris71.Dual
open Certificate Certificate.Data Data Finset
universe u v
variable {κ : Type v} {ι : Type u} {I : Finset ι} {r : ι → Entry} {Q : ℚ}
theorem bound880 {i : ℕ} (hi : i < 7) :
    Bound first (gridParams880 i) catalog880 (grid880 i) 24038000000 := by
  interval_cases i
  · exact Plan880Start.bound
  · exact Plan880Tier01.bound
  · exact Plan880Tier02.bound
  · exact Plan880Tier03.bound
  · exact Plan880Tier04.bound
  · exact Plan880Tier05.bound
  · exact Plan880Tier06.bound
theorem LinkedSources.bound880 {L : Layers (val params880.mass)}
    (h : LinkedSources κ params880 first catalog880 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 24038000000/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := select880 (ι:=ι) (κ:=κ) h.pressure
  have hh : LinkedSources κ (gridParams880 i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.bound880 hi)).trans
  norm_num [val,rat,unit]
theorem boundBase {i : ℕ} (hi : i < 5) :
    Bound first (gridParamsBase i) catalog880 (gridBase i) 24026000000 := by
  interval_cases i
  · exact PlanBaseStart.bound
  · exact PlanBaseTier01.bound
  · exact PlanBaseTier02.bound
  · exact PlanBaseTier03.bound
  · exact PlanBaseTier04.bound
theorem LinkedSources.boundBase {L : Layers (val paramsBase.mass)}
    (h : LinkedSources κ paramsBase first catalog880 I r L Q) :
    (∑ i ∈ I, (r i).N) ≤ 24026000000/100000000 := by
  obtain ⟨i,hi,hs,hv⟩ := selectBase (ι:=ι) (κ:=κ) h.pressure
  have hh : LinkedSources κ (gridParamsBase i) first catalog880 I r L Q :=
    ⟨⟨h.basic,h.localBound,h.total,h.pressure,h.sG,h.sH,h.sJ,h.g,h.h,h.H,h.J⟩,
      h.moveG,h.moveH,h.moveJ,h.weakG,h.weakH⟩
  apply (hh.sum_bound hs hv (Dual.boundBase hi)).trans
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
theorem close880 : DivisorBox.Clear params880 999409995 := by
  intro N G C Γ tab ss hh hc hSh
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.linked_sources ss hi hl ht hSh hp).bound880
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
theorem closeBase : DivisorBox.Clear paramsBase 1023596157 := by
  intro N G C Γ tab ss hh hc hSh
  obtain ⟨κ,U,M,ax,u,x,h,hi,hl,ht,hp,ha⟩ := hh
  have hu := (h.linked_sources ss hi hl ht hSh hp).boundBase
  rw [←hc] at ha
  norm_num [Census.scale] at ha
  linarith only [hu,ha]
end Iris71.Geo
end
end

end Twice
