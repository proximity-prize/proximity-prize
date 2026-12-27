import ProximityPrize.SubmissionBinaryLower.AstraMark73

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1300000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
variable {v : L} {kind : TerminalSiteKind} {m : ℤ}

theorem Mark73.slope (data : A.TerminalData B r) (site : TerminalSiteAt D v kind)
    (pr : TerminalPointRows kind (data.pointNumbers v m))
    (mark : Mark73 kind (data.pointNumbers v m)) :
    let H := ext ((D.f1.map planeMap).eval (planeValue s))
    H ≠ 0 ∧ ord v H = (data.pointNumbers v m).leading + 3*kind.isNode := by
  obtain ⟨nz,h⟩ := data.slope_order v
  obtain ⟨g,f,e,_⟩ := mark.orders pr
  let n := data.pointNumbers v m
  rw [site.site_values.1] at h
  change _ = n.leading + 3*kind.isNode + n.finalSource + 4*(n.firstDirection-n.secondNumerator) at h
  dsimp only [n] at h
  rw [g,f,e,sub_zero,mul_zero,add_zero,add_zero] at h
  exact ⟨nz,h⟩

theorem Mark73.exterior (data : A.TerminalData B r) (site : TerminalSiteAt D v kind)
    (pr : TerminalPointRows kind (data.pointNumbers v m))
    (mark : Mark73 kind (data.pointNumbers v m))
    (qn : q ≠ 0) (q2 : q^2 = (D.gj 2*D.gj 1).derivative) (off : kind.isNode = 0) :
    (data.pointNumbers v m).leading = 0 := by
  let n := data.pointNumbers v m
  obtain ⟨_,_,_,_,fc,_,_,_,_,_,_,_,lo,hi,iff,wr⟩ := mark.orders pr
  by_contra bad
  have one : n.leading = 1 := by dsimp only [n]; omega
  have ml := pr.middle_lower
  have ff := pr.first_factor
  have fs := pr.first_source_simple
  have low := mark.1
  have zero : n.middle = 0 := by dsimp only [n] at one ⊢; omega
  change ord v (ext (planeMap (D.gj 2))) = 1 at one
  change ord v (ext (planeMap (D.gj 1))) - ord v (ext (planeMap Ndom)) = 0 at zero
  rw [site.site_values.1,off,sub_zero,extended_polynomial_order] at zero
  rw [extended_polynomial_order] at one
  have ab : D.gj 2*D.gj 1 ≠ 0 := by
    intro z
    rw [z,map_zero] at q2
    exact pow_ne_zero 2 qn q2
  have nz := (Polynomial.map_ne_zero_iff (jK).injective).mpr ab
  have order : rootMultiplicity v ((D.gj 2*D.gj 1).map jK) = 1 := by
    rw [Polynomial.map_mul] at nz ⊢
    rw [rootMultiplicity_mul nz]
    omega
  obtain ⟨_,h⟩ := (derivative_local_orders v _ nz).1 (by rw [order])
  have qm := (Polynomial.map_ne_zero_iff (jK).injective).mpr qn
  rw [derivative_map,← q2,Polynomial.map_pow,order,pow_two,rootMultiplicity_mul (mul_ne_zero qm qm)] at h
  change ord v (ext (planeMap q)) = _ at wr
  rw [extended_polynomial_order] at wr
  have ne := mt iff.mpr bad
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
