import ProximityPrize.SubmissionLower.Proof06
import ProximityPrize.SubmissionLower.Proof07Geometry
import ProximityPrize.SubmissionLower.Fro95Chart
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala6979.Proof07.Retained
noncomputable section
open Finset
open K1 (K)
open K1_13 (Row)
open K1_13_6 (GenericField toGeneric)
open MvPolynomial (pderiv)
open Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators

theorem right99 {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
    {D:Retained hm} (sm:Fro95.Smooth D.data) :
    ∀ i ∈ D.data.T,∃ f g:Jets GenericField,f∈D.data.P i ∧ g∈D.data.P i ∧
      pderiv 2 f*pderiv 3 g - pderiv 3 f*pderiv 2 g ∉ D.data.P i := by
  intro P hp
  let G:=D.good P hp
  have row (F:Row 4) : toGeneric F ∈ D.over P ↔ toGen F ∈ P := by
    rw [← genToGeo_comp_toGen,← Ideal.mem_comap, D.back P hp]
  have st : Proof06.Stable (Proof06.flow (toGen G.F)) P := by
    intro x hx
    obtain ⟨v,y,hv,hy,_⟩:=Proof06.clear_unit x
    have hyZ:=(row y).mpr (by rw [hy];exact P.mul_mem_left _ hx)
    have hd:=(row _).mp (G.hF_inv y hyZ)
    rw [← Proof06.flow_toGen,hy,Proof06.flow_mul _ _ _] at hd
    exact (Ideal.unit_mul_mem_iff_mem _ hv).mp
      ((P.add_mem_iff_right (P.mul_mem_left _ hx)).mp hd)
  have hs:pderiv 3 (toGen G.F) ∉ P:=by
    rw [← Proof06.sep_native]
    exact fun h => G.hF_sep ((row _).mpr h)
  exact Proof06.transverse99 (D.prime P hp) st hs ((row _).mp G.hF_mem) (sm P hp).2.2
end
end Koala6979.Proof07.Retained

