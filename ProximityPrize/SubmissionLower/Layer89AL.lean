import ProximityPrize.SubmissionLower.Band78A1_WideData
import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Layer89AX0
import ProximityPrize.SubmissionLower.Layer89AX1
import ProximityPrize.SubmissionLower.Layer89AX2
import ProximityPrize.SubmissionLower.Layer89AX3
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Layer89
open Koala6978.Band78A1.Helper5
open Dir
open Koala6978.Band78A1.WideData
namespace AX0
theorem result : AxLedger u 77174 81 es 243 {bankwideFree25.shape with U:=14924} 3435 := by
  refine ⟨⟨10000000000, 123456791, [⟨90, 111111112, 168830⟩, ⟨96, 104166667, 179970⟩, ⟨120, 83333334, 202250⟩, ⟨144, 69444445, 216732⟩, ⟨168, 59523810, 234556⟩, ⟨180, 55555556, 269398⟩, ⟨198, 50505051, 331782⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps90, _, ok90,guard90,go90, by decide⟩
  · exact ⟨by decide +kernel, ps96, _, ok96,guard96,go96, by decide⟩
  · exact ⟨by decide +kernel, ps120, _, ok120,guard120,go120, by decide⟩
  · exact ⟨by decide +kernel, ps144, _, ok144,guard144,go144, by decide⟩
  · exact ⟨by decide +kernel, ps168, _, ok168,guard168,go168, by decide⟩
  · exact ⟨by decide +kernel, ps180, _, ok180,guard180,go180, by decide⟩
  · exact ⟨by decide +kernel, ps198, _, ok198,guard198,go198, by decide⟩
end AX0
namespace AX1
theorem result : AxLedger u 49945 81 es 243 {bankwideFree25.shape with U:=14924} 1935 := by
  refine ⟨⟨10000000000, 123456791, [⟨96, 104166667, 58857⟩, ⟨114, 87719299, 72225⟩, ⟨138, 72463769, 91163⟩, ⟨174, 57471265, 117899⟩, ⟨204, 49019608, 145749⟩, ⟨234, 42735043, 193651⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps96, _, ok96,guard96,go96, by decide⟩
  · exact ⟨by decide +kernel, ps114, _, ok114,guard114,go114, by decide⟩
  · exact ⟨by decide +kernel, ps138, _, ok138,guard138,go138, by decide⟩
  · exact ⟨by decide +kernel, ps174, _, ok174,guard174,go174, by decide⟩
  · exact ⟨by decide +kernel, ps204, _, ok204,guard204,go204, by decide⟩
  · exact ⟨by decide +kernel, ps234, _, ok234,guard234,go234, by decide⟩
end AX1
namespace AX2
theorem result : AxLedger u 40745 81 es 243 {bankwideFree25.shape with U:=14924} 1680 := by
  refine ⟨⟨10000000000, 123456791, [⟨102, 98039216, 51885⟩, ⟨126, 79365080, 66367⟩, ⟨156, 64102565, 88647⟩, ⟨192, 52083334, 118725⟩, ⟨228, 43859650, 164399⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps102, _, ok102,guard102,go102, by decide⟩
  · exact ⟨by decide +kernel, ps126, _, ok126,guard126,go126, by decide⟩
  · exact ⟨by decide +kernel, ps156, _, ok156,guard156,go156, by decide⟩
  · exact ⟨by decide +kernel, ps192, _, ok192,guard192,go192, by decide⟩
  · exact ⟨by decide +kernel, ps228, _, ok228,guard228,go228, by decide⟩
end AX2
namespace AX3
theorem result : AxLedger u 32945 81 es 243 {bankwideFree25.shape with U:=14924} 1455 := by
  refine ⟨⟨10000000000, 123456791, [⟨114, 87719299, 47427⟩, ⟨150, 66666667, 68593⟩, ⟨186, 53763441, 97557⟩, ⟨222, 45045046, 137661⟩]⟩, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps114, _, ok114,guard114,go114, by decide⟩
  · exact ⟨by decide +kernel, ps150, _, ok150,guard150,go150, by decide⟩
  · exact ⟨by decide +kernel, ps186, _, ok186,guard186,go186, by decide⟩
  · exact ⟨by decide +kernel, ps222, _, ok222,guard222,go222, by decide⟩
end AX3

end Layer89
end
