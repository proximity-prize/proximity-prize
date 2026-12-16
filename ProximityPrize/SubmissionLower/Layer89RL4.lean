import ProximityPrize.SubmissionLower.Band78A1_WideData
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Layer89Reg40
import ProximityPrize.SubmissionLower.Layer89Reg41
import ProximityPrize.SubmissionLower.Layer89Reg42
import ProximityPrize.SubmissionLower.Layer89Reg43
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
open Koala6978.Band78A1.WideData
namespace Reg40
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 246 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 11753⟩, ⟨121, 82644629, 13480⟩, ⟨151, 66225166, 16822⟩, ⟨183, 54644809, 19050⟩, ⟨200, 50000000, 21278⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 12591 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 341002⟩, ⟨121, 82644629, 383334⟩, ⟨151, 66225166, 429008⟩, ⟨183, 54644809, 514288⟩, ⟨200, 50000000, 588926⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 55118 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1267989⟩, ⟨121, 82644629, 1440335⟩, ⟨151, 66225166, 1711270⟩, ⟨183, 54644809, 2090932⟩, ⟨200, 50000000, 2366936⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 1132146 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 12656536⟩, ⟨121, 82644629, 14817408⟩, ⟨151, 66225166, 19447848⟩, ⟨183, 54644809, 26547856⟩, ⟨200, 50000000, 32104384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨246, 12591, 55118, 1132146⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 273 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 11753⟩, ⟨121, 82644629, 13480⟩, ⟨151, 66225166, 16822⟩, ⟨183, 54644809, 19050⟩, ⟨200, 50000000, 21278⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 7160 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 341002⟩, ⟨121, 82644629, 383334⟩, ⟨151, 66225166, 429008⟩, ⟨183, 54644809, 514288⟩, ⟨200, 50000000, 588926⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 30429 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1267989⟩, ⟨121, 82644629, 1440335⟩, ⟨151, 66225166, 1711270⟩, ⟨183, 54644809, 2090932⟩, ⟨200, 50000000, 2366936⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 315207 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 12656536⟩, ⟨121, 82644629, 14817408⟩, ⟨151, 66225166, 19447848⟩, ⟨183, 54644809, 26547856⟩, ⟨200, 50000000, 32104384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨273, 7160, 30429, 315207⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 243 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 11753⟩, ⟨121, 82644629, 13480⟩, ⟨151, 66225166, 16822⟩, ⟨183, 54644809, 19050⟩, ⟨200, 50000000, 21278⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 13022 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 341002⟩, ⟨121, 82644629, 383334⟩, ⟨151, 66225166, 429008⟩, ⟨183, 54644809, 514288⟩, ⟨200, 50000000, 588926⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 57163 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1267989⟩, ⟨121, 82644629, 1440335⟩, ⟨151, 66225166, 1711270⟩, ⟨183, 54644809, 2090932⟩, ⟨200, 50000000, 2366936⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 1200021 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 12656536⟩, ⟨121, 82644629, 14817408⟩, ⟨151, 66225166, 19447848⟩, ⟨183, 54644809, 26547856⟩, ⟨200, 50000000, 32104384⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨243, 13022, 57163, 1200021⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg40
namespace Reg41
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 191 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 6183⟩, ⟨151, 66225166, 8411⟩, ⟨183, 54644809, 11753⟩, ⟨200, 50000000, 12867⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 9932 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 117436⟩, ⟨121, 82644629, 136374⟩, ⟨151, 66225166, 170908⟩, ⟨183, 54644809, 217696⟩, ⟨200, 50000000, 250002⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 42794 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 168851⟩, ⟨121, 82644629, 287012⟩, ⟨151, 66225166, 482782⟩, ⟨183, 54644809, 744449⟩, ⟨200, 50000000, 926933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 703896 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1338402⟩, ⟨121, 82644629, 3088620⟩, ⟨151, 66225166, 6280194⟩, ⟨183, 54644809, 10604262⟩, ⟨200, 50000000, 13589928⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨191, 9932, 42794, 703896⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 219 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 6183⟩, ⟨151, 66225166, 8411⟩, ⟨183, 54644809, 11753⟩, ⟨200, 50000000, 12867⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 4347 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 117436⟩, ⟨121, 82644629, 136374⟩, ⟨151, 66225166, 170908⟩, ⟨183, 54644809, 217696⟩, ⟨200, 50000000, 250002⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 17393 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 168851⟩, ⟨121, 82644629, 287012⟩, ⟨151, 66225166, 482782⟩, ⟨183, 54644809, 744449⟩, ⟨200, 50000000, 926933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 158977 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1338402⟩, ⟨121, 82644629, 3088620⟩, ⟨151, 66225166, 6280194⟩, ⟨183, 54644809, 10604262⟩, ⟨200, 50000000, 13589928⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨219, 4347, 17393, 158977⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 188 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 6183⟩, ⟨151, 66225166, 8411⟩, ⟨183, 54644809, 11753⟩, ⟨200, 50000000, 12867⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 10383 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 117436⟩, ⟨121, 82644629, 136374⟩, ⟨151, 66225166, 170908⟩, ⟨183, 54644809, 217696⟩, ⟨200, 50000000, 250002⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 44901 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 168851⟩, ⟨121, 82644629, 287012⟩, ⟨151, 66225166, 482782⟩, ⟨183, 54644809, 744449⟩, ⟨200, 50000000, 926933⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 749170 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 1338402⟩, ⟨121, 82644629, 3088620⟩, ⟨151, 66225166, 6280194⟩, ⟨183, 54644809, 10604262⟩, ⟨200, 50000000, 13589928⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨188, 10383, 44901, 749170⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg41
namespace Reg42
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 192 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 6183⟩, ⟨151, 66225166, 8411⟩, ⟨183, 54644809, 11753⟩, ⟨200, 50000000, 13981⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 9452 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 96048⟩, ⟨121, 82644629, 112758⟩, ⟨151, 66225166, 139494⟩, ⟨183, 54644809, 179598⟩, ⟨200, 50000000, 207448⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 41106 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 135598⟩, ⟨121, 82644629, 235713⟩, ⟨151, 66225166, 410598⟩, ⟨183, 54644809, 641242⟩, ⟨200, 50000000, 807254⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 574854 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 849080⟩, ⟨121, 82644629, 2122700⟩, ⟨151, 66225166, 4160492⟩, ⟨183, 54644809, 7217180⟩, ⟨200, 50000000, 9339880⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨192, 9452, 41106, 574854⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 219 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 6183⟩, ⟨151, 66225166, 8411⟩, ⟨183, 54644809, 11753⟩, ⟨200, 50000000, 13981⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 3812 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 96048⟩, ⟨121, 82644629, 112758⟩, ⟨151, 66225166, 139494⟩, ⟨183, 54644809, 179598⟩, ⟨200, 50000000, 207448⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 15454 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 135598⟩, ⟨121, 82644629, 235713⟩, ⟨151, 66225166, 410598⟩, ⟨183, 54644809, 641242⟩, ⟨200, 50000000, 807254⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 125449 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 849080⟩, ⟨121, 82644629, 2122700⟩, ⟨151, 66225166, 4160492⟩, ⟨183, 54644809, 7217180⟩, ⟨200, 50000000, 9339880⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨219, 3812, 15454, 125449⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 189 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 6183⟩, ⟨151, 66225166, 8411⟩, ⟨183, 54644809, 11753⟩, ⟨200, 50000000, 13981⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 9910 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 96048⟩, ⟨121, 82644629, 112758⟩, ⟨151, 66225166, 139494⟩, ⟨183, 54644809, 179598⟩, ⟨200, 50000000, 207448⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 43233 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 135598⟩, ⟨121, 82644629, 235713⟩, ⟨151, 66225166, 410598⟩, ⟨183, 54644809, 641242⟩, ⟨200, 50000000, 807254⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 612192 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 849080⟩, ⟨121, 82644629, 2122700⟩, ⟨151, 66225166, 4160492⟩, ⟨183, 54644809, 7217180⟩, ⟨200, 50000000, 9339880⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨189, 9910, 43233, 612192⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg42
namespace Reg43
theorem L22_0 : Ledger u 81 200 es 0 162 (freeShape 22) 197 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 7297⟩, ⟨151, 66225166, 9525⟩, ⟨183, 54644809, 12867⟩, ⟨200, 50000000, 15095⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_1 : Ledger u 81 200 es 1 162 (freeShape 22) 8888 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 70948⟩, ⟨121, 82644629, 83202⟩, ⟨151, 66225166, 105482⟩, ⟨183, 54644809, 138902⟩, ⟨200, 50000000, 163410⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_2 : Ledger u 81 200 es 2 162 (freeShape 22) 39184 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 98633⟩, ⟨121, 82644629, 199588⟩, ⟨151, 66225166, 336026⟩, ⟨183, 54644809, 540683⟩, ⟨200, 50000000, 690006⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L22_3 : Ledger u 81 200 es 3 162 (freeShape 22) 423337 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 442050⟩, ⟨121, 82644629, 1136700⟩, ⟨151, 66225166, 2399700⟩, ⟨183, 54644809, 4294200⟩, ⟨200, 50000000, 5683500⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N22 : Four := ⟨197, 8888, 39184, 423337⟩
theorem L22 (j:Fin 4): Ledger u 81 200 es j 162 (freeShape 22) (N22.get j) := by
  fin_cases j
  · exact L22_0
  · exact L22_1
  · exact L22_2
  · exact L22_3
theorem L23_0 : Ledger u 81 200 es 0 243 (freeShape 23) 225 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 7297⟩, ⟨151, 66225166, 9525⟩, ⟨183, 54644809, 12867⟩, ⟨200, 50000000, 15095⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_1 : Ledger u 81 200 es 1 243 (freeShape 23) 3182 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 70948⟩, ⟨121, 82644629, 83202⟩, ⟨151, 66225166, 105482⟩, ⟨183, 54644809, 138902⟩, ⟨200, 50000000, 163410⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_2 : Ledger u 81 200 es 2 243 (freeShape 23) 13230 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 98633⟩, ⟨121, 82644629, 199588⟩, ⟨151, 66225166, 336026⟩, ⟨183, 54644809, 540683⟩, ⟨200, 50000000, 690006⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L23_3 : Ledger u 81 200 es 3 243 (freeShape 23) 89095 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 442050⟩, ⟨121, 82644629, 1136700⟩, ⟨151, 66225166, 2399700⟩, ⟨183, 54644809, 4294200⟩, ⟨200, 50000000, 5683500⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N23 : Four := ⟨225, 3182, 13230, 89095⟩
theorem L23 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 23) (N23.get j) := by
  fin_cases j
  · exact L23_0
  · exact L23_1
  · exact L23_2
  · exact L23_3
theorem L24_0 : Ledger u 81 200 es 0 243 (freeShape 24) 195 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 5069⟩, ⟨121, 82644629, 7297⟩, ⟨151, 66225166, 9525⟩, ⟨183, 54644809, 12867⟩, ⟨200, 50000000, 15095⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_1 : Ledger u 81 200 es 1 243 (freeShape 24) 9354 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 70948⟩, ⟨121, 82644629, 83202⟩, ⟨151, 66225166, 105482⟩, ⟨183, 54644809, 138902⟩, ⟨200, 50000000, 163410⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_2 : Ledger u 81 200 es 2 243 (freeShape 24) 41338 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 98633⟩, ⟨121, 82644629, 199588⟩, ⟨151, 66225166, 336026⟩, ⟨183, 54644809, 540683⟩, ⟨200, 50000000, 690006⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
theorem L24_3 : Ledger u 81 200 es 3 243 (freeShape 24) 451108 := by
  refine ⟨⟨10000000000, 123456791, [⟨99, 101010102, 442050⟩, ⟨121, 82644629, 1136700⟩, ⟨151, 66225166, 2399700⟩, ⟨183, 54644809, 4294200⟩, ⟨200, 50000000, 5683500⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, c99, ps99, _, _, rfl, ok99, guard99, go99, by decide, by decide⟩
  · exact ⟨by decide +kernel, c121, ps121, _, _, rfl, ok121, guard121, go121, by decide, by decide⟩
  · exact ⟨by decide +kernel, c151, ps151, _, _, rfl, ok151, guard151, go151, by decide, by decide⟩
  · exact ⟨by decide +kernel, c183, ps183, _, _, rfl, ok183, guard183, go183, by decide, by decide⟩
  · exact ⟨by decide +kernel, c200, ps200, _, _, rfl, ok200, guard200, go200, by decide, by decide⟩
def N24 : Four := ⟨195, 9354, 41338, 451108⟩
theorem L24 (j:Fin 4): Ledger u 81 200 es j 243 (freeShape 24) (N24.get j) := by
  fin_cases j
  · exact L24_0
  · exact L24_1
  · exact L24_2
  · exact L24_3
end Reg43

end Layer89
end
