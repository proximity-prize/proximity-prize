import ProximityPrize.SubmissionBinaryLower.BandFullPureNative6411
import ProximityPrize.SubmissionBinaryLower.BandEscapePayer6411
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
namespace ProximityPrize.SubmissionBinaryLower.B6411RemainingBand
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407Table4Common
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407NativeLabelAssembly B6407ExteriorNative B6407GradedShear B6407ScaledShearPullback B6407SmallGateOrdinary
open BCHKSSubstitutionVanish
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

theorem residue {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f) (height : mixed q f.F≤40*q)
    (lo : 5454043≤f.WF) (hi : f.WF≤5519477) (geom : Geometry f)
    (failMid : ¬∀ up : Bool, 0<B6410Band1Mid.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (failUpper : ¬∀ up : Bool, 0<B6410Band1b.encodedMargin q up f.WF (count f.k 0) (count f.k 1)
       (count f.k 3) (B6407LabelAlphabet.exceptions f).card)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤26999) :
    FamilyPayment u₀ u₁ q S P Az (115000000000000000*q) ∨
    ∃ z∈S, ∃ d : NativeAt f z (P z) (Az z), ∃ s : KerD45Syzygy d.D, ∃ den : K[X][X],
      (Az z).card<1483000 ∧ s.P0≠0 ∧ IsReduced ((f.F.coeff 1).coeff 4) den ∧
      (denominator (d.D.gj 2)).natDegree=den.natDegree := by
  classical
  by_cases hb : S.card≤5706
  · left; refine ⟨S,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,Finset.subset_union_left,fun i => Fin.elim0 i,?_⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]; omega
  let d (z : K) (hz : z∈S) := Classical.choice (native z hz)
  have gap' (z : K) (hz : z∈S) := (gap z hz).2
  obtain ⟨Q,EQ,qn,qd,qh,eqc,van⟩ := B6411BandEscape.escape_equation_of_large f window.seed (by omega)
    S (by omega) P Az d geom.determinant gap'
  have ht : mixed q f.F < 106*q := by have := window.height; omega
  obtain ⟨den,ED,red,edc,stable⟩ := stable_denominator_small f (by omega) ht
  let E := EQ∪ED
  let L := S.filter fun z => (Az z).card < 1483000
  let H := S.filter fun z => 1483000 ≤ (Az z).card
  by_cases has : ∃ (z : K) (hz : z∈S), z∉E ∧ (Az z).card<1483000 ∧ ¬EscapeUZero (d z hz).D
  · obtain ⟨z,hz,fresh,small,avoid⟩ := has
    have eq := stable z (fun h => fresh (Finset.mem_union_right _ h)) _ _ (d z hz)
    have fit : 2*(d z hz).D.W_F-6*wY+2<∑ i∈(d z hz).D.Az,2*(d z hz).D.k i := by
      apply B6411BandEscape.load_of_extended_gap
      · rw [(d z hz).weight]; omega
      · rw [(d z hz).weight,(d z hz).orders,(d z hz).fitSet]; exact gap' z hz
    have det := geom.determinant
    obtain ⟨s⟩ := (native_plane_or_escape (d z hz).D (by rwa [(d z hz).weight,(d z hz).orders]) fit).resolve_left avoid
    by_cases zero : s.P0=0
    · exact Or.inl (B6411FullBandNative.payment_of_p0_zero hq f window height lo hi geom failMid failUpper S P Az native gap
        hz (d z hz) den red eq s zero)
    · exact Or.inr ⟨z,hz,d z hz,s,den,small,zero,red,eq⟩
  · left
    have ticketH : SliceTicket u₀ u₁ q H P Az (1000000000000000*q) := by
      apply B6411HighFitPrice.ticket hq H P Az
      · intro z hz; have v:= d z (Finset.mem_filter.mp hz).1
        rw [←v.message]; exact v.D.hPdeg
      · exact fun _ hz => (Finset.mem_filter.mp hz).2
      · intro z hz i hI; have v:=d z (Finset.mem_filter.mp hz).1
        rw [←v.message,←v.received i]
        exact (v.fullFits i).mp (v.fitSet.symm ▸ hI)
    let L' := L\E
    have ticketL : SliceTicket u₀ u₁ q L' P Az (1000000000000*q) := by
      apply SliceTicket.ordinary Q 1 3804 qn qd qh
      · intro z hz
        obtain ⟨hv,fresh⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨hz,small⟩ := Finset.mem_filter.mp hv
        have esc : EscapeUZero (d z hz).D := by by_contra hn; exact has ⟨z,hz,fresh,small,hn⟩
        exact van z hz (fun h => fresh (Finset.mem_union_left _ h)) esc
      · rcases hq with rfl|rfl <;> decide +kernel
    let parts (i : Fin 2) := if i=0 then H else L'
    let cost (i : Fin 2) := if i=0 then 1000000000000000*q else 1000000000000*q
    refine ⟨E,2,parts,cost,?_,?_,?_,?_⟩
    · intro i; fin_cases i
      · exact Finset.filter_subset _ _
      · exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    · intro z hz
      by_cases he : z∈E
      · exact Finset.mem_union_left _ he
      · apply Finset.mem_union_right
        by_cases sm : (Az z).card<1483000
        · exact Finset.mem_biUnion.mpr ⟨1,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hz,sm⟩,he⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hz,by omega⟩⟩
    · intro i; fin_cases i
      · exact ticketH
      · exact ticketL
    · have card : E.card≤EQ.card+ED.card := Finset.card_union_le _ _
      simp [Fin.sum_univ_two,cost]; omega
#print axioms residue
end ProximityPrize.SubmissionBinaryLower.B6411RemainingBand
