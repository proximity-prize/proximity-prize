import ProximityPrize.SubmissionLower.Z6970PlateauChunk
set_option Elab.async false
set_option autoImplicit false

namespace ExpandedPlateauSum6970

def columnChunk (f start len : ℕ) : ℤ := sumN (fun i => column f (start+i)) len


theorem one_from_columns (f : ℕ) : chunk f 1 = columnChunk f 0 ((1681-3*f)/2) := by
  rw [chunk_one]
  simp [row,columnChunk]

end ExpandedPlateauSum6970
