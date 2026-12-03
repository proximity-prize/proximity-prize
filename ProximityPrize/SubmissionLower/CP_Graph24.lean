import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.CP_Batch_CubicHelperFree_1e15e2c3575bdc46

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace Checkpoint.Graph24
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966
open Research6969.SpreadCatalogue (shape box nodes moment node_eq pole_cap)

private theorem exclude {h a n : ℕ} (lo : 2295≤h) (hi : h≤2328) (ap : 0<a)
    (checked : SpreadInterval.costSum shape 179720 24 a n 2295 2328 ≤ 1280963110) :
    PadeCutoff.excluded 179720 h 24 a n shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lo hi (by decide) (by decide)
    ap (by decide) (by decide) (by decide)
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ checked) _).trans_lt <;> decide +kernel

private theorem first (a : ℕ) (l : 6<a) (u : a≤10) :
    SpreadInterval.costSum shape 179720 24 a (24-10+a) 2295 2328≤1280963110 := by
  interval_cases a <;> exact ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem second (a : ℕ) (l : 13≤a) (u : a≤14) :
    SpreadInterval.costSum shape 179720 24 a 24 2295 2328≤1280963110 := by
  interval_cases a <;> exact ZSpreadFast.costSum_le_of_fast (by decide +kernel)

/-- At the new agreement, every surviving product of ordinate degree at
least 24 admits a graph of degree at most six with off-graph bound ten.
The input is the same paid terminal envelope as in the promoted prefix. -/
theorem classify {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I→L)
    (lo : 2295≤h) (hi : h≤2328) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q∈S, Parent q) (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 shape q)
    {f : Equation} (product : ProjectedProduct S f) (large : 24≤f.natDegree) :
    ∃ G:Pade.Row SeedField, G.primitive ∧ G.graphDegree≤6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 10 := by
  have width : shape.B*(131071-h) ≤ shape.m*179720 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans (by decide)
  obtain ⟨g,prod,small|graph⟩ := PadeCutoff.counted_packet (A:=179720) (e:=24) (c:=10) (amax:=6)
    (by omega) (by omega) (by change h<2130706433; omega) crt word box
    (show TerminalBanks.inside shape shape by unfold TerminalBanks.inside; decide) (by decide)
    (by decide) (by decide) (by decide) width node_eq.le pole_cap S live geo pass
    (by decide) (by decide) (fun a hl hu => exclude lo hi (by omega) (first a hl hu))
    (fun a hl hu => exclude lo hi (by omega) (second a hl hu))
  · have factor := Checkpoint.SharedAxis.divides_across_orders (r:=1) product
      (H:=1) one_ne_zero prod.primitive.ne_zero (fun q hq _ => prod.vanishes q hq)
    have dvd : f ∣ g := by simpa only [pow_one,one_mul] using factor
    exact False.elim ((large.trans (Polynomial.natDegree_le_of_dvd dvd prod.primitive.ne_zero)).not_gt small)
  · exact graph

#print axioms classify
end Checkpoint.Graph24
