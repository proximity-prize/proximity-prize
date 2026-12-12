import ProximityPrize.SubmissionBinaryLower.PM1FamilyProjection6419
import ProximityPrize.SubmissionBinaryLower.PM1FamilyCase0_6419
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableB
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM1Native
open Polynomial B6401Params B6407T4Rows B6407IntFarkas B6407Table4Common
open B6407Table4K B6407Table4NonK BetaKernel.Table
theorem exclude_from_window {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (w : Window D) (x : ℕ → ℚ) (one : x 0 = 1)
    (coord : ∀ j : Fin 49, x (684 + j.val) = pointB S K j)
    (x0 : x 673 = (D.n0 : ℚ)) (x1 : x 679 = (D.n1 : ℚ)) (x3 : x 674 = (D.n3 : ℚ))
    (base : Satisfies PM1TableCases.rows x) : False := by
  classical
  obtain ⟨c0,c1,L,hc0,hN,hd,hL,_,h1,h2,_,_⟩ := Ndom_decomp
  obtain ⟨br,hq,ho,pt,hpt,nn,n0,n1,_,n3,_,_,_,_,_,_,ub,eq⟩ :=
    geometryFromData_vector S K c0 c1 L hc0 hN hd hL h1 h2
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
      Window.lower w.upper (by simpa using w.gapLo) (by omega)
  subst pt
  have a0 : 2097152 * pointB S K 0 = x 673 := by
    change pointB S K (0 : Fin 49) = (D.n0 : ℚ) / (N : ℚ) at n0
    rw [x0, n0]
    norm_num [N] <;> ring
  have a1 : 2097152 * pointB S K 1 = x 679 := by
    change pointB S K (1 : Fin 49) = (D.n1 : ℚ) / (N : ℚ) at n1
    rw [x1, n1]
    norm_num [N] <;> ring
  have a3 : 2097152 * pointB S K 3 = x 674 := by
    change pointB S K (3 : Fin 49) = (D.n3 : ℚ) / (N : ℚ) at n3
    rw [x3, n3]
    norm_num [N] <;> ring
  obtain ⟨r,v,q,o⟩ := br
  dsimp only at hq ho
  interval_cases o
  · exact PM1TableCases.ODE0.exclude x one base (extra_0 x _ one coord nn a0 a1 a3 r v ⟨q,hq⟩ (fun row h => (ub row h).2) (fun row h => (eq row h).2))
  · exact PM1TableCases.ODE0.exclude x one base (extra_1 x _ one coord nn a0 a1 a3 r v ⟨q,hq⟩ (fun row h => (ub row h).2) (fun row h => (eq row h).2))
  · exact PM1TableCases.ODE0.exclude x one base (extra_2 x _ one coord nn a0 a1 a3 r v ⟨q,hq⟩ (fun row h => (ub row h).2) (fun row h => (eq row h).2))
  · exact PM1TableCases.ODE0.exclude x one base (extra_3 x _ one coord nn a0 a1 a3 r v ⟨q,hq⟩ (fun row h => (ub row h).2) (fun row h => (eq row h).2))
  · exact PM1TableCases.ODE0.exclude x one base (extra_4 x _ one coord nn a0 a1 a3 r v ⟨q,hq⟩ (fun row h => (ub row h).2) (fun row h => (eq row h).2))
  · exact PM1TableCases.ODE0.exclude x one base (extra_5 x _ one coord nn a0 a1 a3 r v ⟨q,hq⟩ (fun row h => (ub row h).2) (fun row h => (eq row h).2))
  · exact PM1TableCases.ODE0.exclude x one base (extra_6 x _ one coord nn a0 a1 a3 r v ⟨q,hq⟩ (fun row h => (ub row h).2) (fun row h => (eq row h).2))
end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PM1Native
