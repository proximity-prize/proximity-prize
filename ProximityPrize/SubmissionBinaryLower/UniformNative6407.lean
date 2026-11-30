import ProximityPrize.SubmissionBinaryLower.Binary6407UniformBank
import ProximityPrize.SubmissionBinaryLower.UniformEscape6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformNative
open B6401Params B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false

theorem weight (D : KerD45Data) (uniform : D.n2=N) : 5504993≤D.W_F := by
  by_cases escape : EscapeUZero D
  · exact (by decide : 5504993≤5767165).trans (B6407UniformEscape.escape_weight D uniform escape)
  · exact B6407UniformExclusion.nonescape_weight B6407UniformExclusion.bank D uniform escape

theorem count_of_uniform (D : KerD45Data) (uniform : ∀ i,D.k i=2) : D.n2=N := by
  have eq : Finset.univ.filter (fun i : BinaryIRSProfile.Index => D.k i=2) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter,uniform i,and_true]
  unfold KerD45Data.n2
  rw [eq,Finset.card_univ,BinaryIRSProfile.card_index]
  rfl

theorem exact_profile_impossible (D : KerD45Data) (uniform : ∀ i,D.k i=2)
    (weight_eq : D.W_F=5504986) : False := by
  have b := weight D (count_of_uniform D uniform)
  omega

end ProximityPrize.SubmissionBinaryLower.B6407UniformNative
