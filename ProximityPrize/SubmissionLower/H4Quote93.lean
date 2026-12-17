/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window suffix proof (Codex GPT-6 math/integration lanes) and
   gunjoh001's Apache-2.0 sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.H4Ledger93
/- Codex GPT-6 math lane. Tier data based on gunjoh001 8991a39f,
   Apache-2.0, via the private directional proof. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
noncomputable section
namespace Layer89.Tier93
open Dir
namespace AX93
abbrev u : Bank := ⟨⟨⟨3673,5107,1120,190000⟩,1501272122589184,18855441222971⟩,190000⟩
abbrev es : List Point := [⟨0,0,0⟩]
def ps67 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,39⟩,39,13300,176700,[2438, 2542, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,30⟩,30,16829,172900,[2433, 2517, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2669]⟩]
theorem ok67 : Entries u 67984 67 59 ps67 := by decide +kernel
theorem guard67 : ∀ e ∈ es, Guard u 67984 168448 3 ps67 e := by decide +kernel
theorem go67 : u.Fit 67 := by decide +kernel
def ps76 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,42⟩,42,13300,176700,[2442, 2562, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,33⟩,33,18512,161500,[2434, 2523, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2669]⟩]
theorem ok76 : Entries u 67984 76 59 ps76 := by decide +kernel
theorem guard76 : ∀ e ∈ es, Guard u 67984 171808 3 ps76 e := by decide +kernel
theorem go76 : u.Fit 76 := by decide +kernel
def ps85 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,45⟩,45,13300,176700,[2438, 2542, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,36⟩,36,20195,169100,[2433, 2518, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2669]⟩]
theorem ok85 : Entries u 67984 85 59 ps85 := by decide +kernel
theorem guard85 : ∀ e ∈ es, Guard u 67984 175168 3 ps85 e := by decide +kernel
theorem go85 : u.Fit 85 := by decide +kernel
def ps97 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,49⟩,49,15042,171000,[2433, 2517, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,41⟩,41,17100,172900,[2433, 2518, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2669]⟩]
theorem ok97 : Entries u 67984 97 59 ps97 := by decide +kernel
theorem guard97 : ∀ e ∈ es, Guard u 67984 180768 3 ps97 e := by decide +kernel
theorem go97 : u.Fit 97 := by decide +kernel
def ps106 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,53⟩,53,15200,174800,[2437, 2537, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,45⟩,45,17100,172900,[2435, 2527, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2669]⟩]
theorem ok106 : Entries u 67984 106 59 ps106 := by decide +kernel
theorem guard106 : ∀ e ∈ es, Guard u 67984 185248 3 ps106 e := by decide +kernel
theorem go106 : u.Fit 106 := by decide +kernel
def ps115 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,57⟩,57,16073,171000,[2433, 2517, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,49⟩,49,18717,171000,[2433, 2518, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2669]⟩]
theorem ok115 : Entries u 67984 115 59 ps115 := by decide +kernel
theorem guard115 : ∀ e ∈ es, Guard u 67984 189728 3 ps115 e := by decide +kernel
theorem go115 : u.Fit 115 := by decide +kernel
def ps124 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,62⟩,62,16677,165300,[2434, 2522, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,54⟩,54,17100,172900,[2433, 2518, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2607, 2669]⟩]
theorem ok124 : Entries u 67984 124 59 ps124 := by decide +kernel
theorem guard124 : ∀ e ∈ es, Guard u 67984 195328 3 ps124 e := by decide +kernel
theorem go124 : u.Fit 124 := by decide +kernel
def ps136 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,69⟩,69,17100,172900,[2434, 2522, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,61⟩,61,19000,171000,[2435, 2527, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2519, 2669]⟩]
theorem ok136 : Entries u 67984 136 59 ps136 := by decide +kernel
theorem guard136 : ∀ e ∈ es, Guard u 67984 203168 3 ps136 e := by decide +kernel
theorem go136 : u.Fit 136 := by decide +kernel
def ps148 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,78⟩,78,17100,172900,[2434, 2523, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,70⟩,70,19000,171000,[2438, 2542, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,0⟩,0,67984,144956,[2436, 2533, 2669]⟩]
theorem ok148 : Entries u 67984 148 59 ps148 := by decide +kernel
theorem guard148 : ∀ e ∈ es, Guard u 67984 213248 4 ps148 e := by decide +kernel
theorem go148 : u.Fit 148 := by decide +kernel
def ps160 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,88⟩,88,19000,171000,[2435, 2527, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,80⟩,80,19000,171000,[2435, 2527, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,65⟩,65,24309,155800,[2433, 2518, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,67984,144956,[2669]⟩]
theorem ok160 : Entries u 67984 160 59 ps160 := by decide +kernel
theorem guard160 : ∀ e ∈ es, Guard u 67984 275632 5 ps160 e := by decide +kernel
theorem go160 : u.Fit 160 := by decide +kernel
def ps172 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,100⟩,100,20699,169100,[2433, 2518, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,92⟩,92,20900,169100,[2437, 2537, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,77⟩,77,28500,161500,[2434, 2523, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,67984,144956,[2583, 2669]⟩]
theorem ok172 : Entries u 67984 172 59 ps172 := by decide +kernel
theorem guard172 : ∀ e ∈ es, Guard u 67984 289072 5 ps172 e := by decide +kernel
theorem go172 : u.Fit 172 := by decide +kernel
def ps184 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,116⟩,116,20900,169100,[2437, 2537, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,106⟩,106,23425,165300,[2433, 2518, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,93⟩,93,28271,161500,[2434, 2522, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,67984,144956,[2496, 2669]⟩]
theorem ok184 : Entries u 67984 184 59 ps184 := by decide +kernel
theorem guard184 : ∀ e ∈ es, Guard u 67984 306992 5 ps184 e := by decide +kernel
theorem go184 : u.Fit 184 := by decide +kernel
def ps193 : List Entry := [
  ⟨⟨0,0,0⟩,⟨1,1,129⟩,129,23219,161500,[2433, 2517, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨2,2,119⟩,119,24513,165300,[2433, 2517, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨3,3,107⟩,107,24700,165300,[2433, 2518, 2669]⟩,
  ⟨⟨0,0,0⟩,⟨4,4,0⟩,0,67984,144956,[2435, 2527, 2669]⟩]
theorem ok193 : Entries u 67984 193 59 ps193 := by decide +kernel
theorem guard193 : ∀ e ∈ es, Guard u 67984 322672 5 ps193 e := by decide +kernel
theorem go193 : u.Fit 193 := by decide +kernel
theorem result222 : AxLedger u 67984 59 es 222 ⟨2851,3962,873,18861⟩ 4191 := by
  refine ⟨⟨10000000000,169491526,[⟨67,149253732,168448⟩,⟨76,131578948,171808⟩,⟨85,117647059,175168⟩,⟨97,103092784,180768⟩,⟨106,94339623,185248⟩,⟨115,86956522,189728⟩,⟨124,80645162,195328⟩,⟨136,73529412,203168⟩,⟨148,67567568,213248⟩,⟨160,62500000,275632⟩,⟨172,58139535,289072⟩,⟨184,54347827,306992⟩,⟨193,51813472,322672⟩]⟩,by decide +kernel,?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps67, _, ok67, guard67, go67, by decide⟩
  · exact ⟨by decide +kernel, ps76, _, ok76, guard76, go76, by decide⟩
  · exact ⟨by decide +kernel, ps85, _, ok85, guard85, go85, by decide⟩
  · exact ⟨by decide +kernel, ps97, _, ok97, guard97, go97, by decide⟩
  · exact ⟨by decide +kernel, ps106, _, ok106, guard106, go106, by decide⟩
  · exact ⟨by decide +kernel, ps115, _, ok115, guard115, go115, by decide⟩
  · exact ⟨by decide +kernel, ps124, _, ok124, guard124, go124, by decide⟩
  · exact ⟨by decide +kernel, ps136, _, ok136, guard136, go136, by decide⟩
  · exact ⟨by decide +kernel, ps148, _, ok148, guard148, go148, by decide⟩
  · exact ⟨by decide +kernel, ps160, _, ok160, guard160, go160, by decide⟩
  · exact ⟨by decide +kernel, ps172, _, ok172, guard172, go172, by decide⟩
  · exact ⟨by decide +kernel, ps184, _, ok184, guard184, go184, by decide⟩
  · exact ⟨by decide +kernel, ps193, _, ok193, guard193, go193, by decide⟩
theorem result226 : AxLedger u 67984 59 es 226 ⟨2851,3962,873,20238⟩ 4193 := by
  refine ⟨⟨10000000000,169491526,[⟨67,149253732,168448⟩,⟨76,131578948,171808⟩,⟨85,117647059,175168⟩,⟨97,103092784,180768⟩,⟨106,94339623,185248⟩,⟨115,86956522,189728⟩,⟨124,80645162,195328⟩,⟨136,73529412,203168⟩,⟨148,67567568,213248⟩,⟨160,62500000,275632⟩,⟨172,58139535,289072⟩,⟨184,54347827,306992⟩,⟨193,51813472,322672⟩]⟩,by decide +kernel,?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide +kernel, ps67, _, ok67, guard67, go67, by decide⟩
  · exact ⟨by decide +kernel, ps76, _, ok76, guard76, go76, by decide⟩
  · exact ⟨by decide +kernel, ps85, _, ok85, guard85, go85, by decide⟩
  · exact ⟨by decide +kernel, ps97, _, ok97, guard97, go97, by decide⟩
  · exact ⟨by decide +kernel, ps106, _, ok106, guard106, go106, by decide⟩
  · exact ⟨by decide +kernel, ps115, _, ok115, guard115, go115, by decide⟩
  · exact ⟨by decide +kernel, ps124, _, ok124, guard124, go124, by decide⟩
  · exact ⟨by decide +kernel, ps136, _, ok136, guard136, go136, by decide⟩
  · exact ⟨by decide +kernel, ps148, _, ok148, guard148, go148, by decide⟩
  · exact ⟨by decide +kernel, ps160, _, ok160, guard160, go160, by decide⟩
  · exact ⟨by decide +kernel, ps172, _, ok172, guard172, go172, by decide⟩
  · exact ⟨by decide +kernel, ps184, _, ok184, guard184, go184, by decide⟩
  · exact ⟨by decide +kernel, ps193, _, ok193, guard193, go193, by decide⟩
#print axioms result222
#print axioms result226
end AX93
end Layer89.Tier93
end
