/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.FiveBank93

/- Finite staircase of mixed octagonal certificates at 179506.
Every selected pair can be used after discarding surplus contacts.
The two counts are the on-graph and off-graph cardinalities.
Codex GPT-6 math lane, using gunjoh001's Mix86 and Mix87 charges. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Research6966.Five93

def stairs : ℕ → List (ℕ × ℕ)
  | 1 => [(29,26),(30,25),(31,24)]
  | 2 => [(30,21),(31,20),(33,19),(34,18),(36,17),(38,16)]
  | 3 => [(31,17),(32,16),(34,15),(35,14),(38,13),(40,12),(44,11)]
  | 4 => [(32,14),(33,13),(34,12),(36,11),(38,10),(41,9),(44,8)]
  | 5 => [(33,11),(34,10),(35,9),(37,8),(40,7),(43,6),(47,5)]
  | 6 => [(34,8),(36,7),(37,6),(40,5),(42,4),(47,3),(53,2)]
  | 7 => [(34,7),(35,6),(36,5),(38,4),(40,3),(43,2),(47,1),(54,0)]
  | 8 => [(34,6),(35,5),(36,4),(37,3),(39,2),(41,1),(44,0)]
  | 9 => [(34,6),(35,5),(36,4),(37,3),(38,2),(39,1),(41,0)]
  | _ => []

def Realized (a:ℕ) : Prop := ∀ p∈stairs a, ∃ mode:ℕ, Paid mode a p.1 p.2

private theorem row_1_29 : Paid 0 1 29 26 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_1_30 : Paid 0 1 30 25 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_1_31 : Paid 0 1 31 24 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized1 : Realized 1 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨0,row_1_29⟩
  · exact ⟨0,row_1_30⟩
  · exact ⟨0,row_1_31⟩

private theorem row_2_30 : Paid 2 2 30 21 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_2_31 : Paid 2 2 31 20 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_2_33 : Paid 3 2 33 19 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_2_34 : Paid 2 2 34 18 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_2_36 : Paid 2 2 36 17 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_2_38 : Paid 2 2 38 16 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized2 : Realized 2 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,row_2_30⟩
  · exact ⟨2,row_2_31⟩
  · exact ⟨3,row_2_33⟩
  · exact ⟨2,row_2_34⟩
  · exact ⟨2,row_2_36⟩
  · exact ⟨2,row_2_38⟩

private theorem row_3_31 : Paid 2 3 31 17 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_3_32 : Paid 2 3 32 16 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_3_34 : Paid 2 3 34 15 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_3_35 : Paid 2 3 35 14 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_3_38 : Paid 2 3 38 13 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_3_40 : Paid 2 3 40 12 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_3_44 : Paid 2 3 44 11 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized3 : Realized 3 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,row_3_31⟩
  · exact ⟨2,row_3_32⟩
  · exact ⟨2,row_3_34⟩
  · exact ⟨2,row_3_35⟩
  · exact ⟨2,row_3_38⟩
  · exact ⟨2,row_3_40⟩
  · exact ⟨2,row_3_44⟩

private theorem row_4_32 : Paid 2 4 32 14 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_4_33 : Paid 2 4 33 13 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_4_34 : Paid 2 4 34 12 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_4_36 : Paid 2 4 36 11 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_4_38 : Paid 2 4 38 10 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_4_41 : Paid 2 4 41 9 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_4_44 : Paid 2 4 44 8 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized4 : Realized 4 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,row_4_32⟩
  · exact ⟨2,row_4_33⟩
  · exact ⟨2,row_4_34⟩
  · exact ⟨2,row_4_36⟩
  · exact ⟨2,row_4_38⟩
  · exact ⟨2,row_4_41⟩
  · exact ⟨2,row_4_44⟩

private theorem row_5_33 : Paid 2 5 33 11 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_5_34 : Paid 2 5 34 10 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_5_35 : Paid 2 5 35 9 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_5_37 : Paid 2 5 37 8 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_5_40 : Paid 2 5 40 7 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_5_43 : Paid 2 5 43 6 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_5_47 : Paid 2 5 47 5 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized5 : Realized 5 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,row_5_33⟩
  · exact ⟨2,row_5_34⟩
  · exact ⟨2,row_5_35⟩
  · exact ⟨2,row_5_37⟩
  · exact ⟨2,row_5_40⟩
  · exact ⟨2,row_5_43⟩
  · exact ⟨2,row_5_47⟩

private theorem row_6_34 : Paid 2 6 34 8 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_6_36 : Paid 2 6 36 7 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_6_37 : Paid 2 6 37 6 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_6_40 : Paid 2 6 40 5 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_6_42 : Paid 2 6 42 4 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_6_47 : Paid 2 6 47 3 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_6_53 : Paid 2 6 53 2 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized6 : Realized 6 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,row_6_34⟩
  · exact ⟨2,row_6_36⟩
  · exact ⟨2,row_6_37⟩
  · exact ⟨2,row_6_40⟩
  · exact ⟨2,row_6_42⟩
  · exact ⟨2,row_6_47⟩
  · exact ⟨2,row_6_53⟩

private theorem row_7_34 : Paid 2 7 34 7 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_7_35 : Paid 2 7 35 6 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_7_36 : Paid 2 7 36 5 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_7_38 : Paid 2 7 38 4 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_7_40 : Paid 2 7 40 3 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_7_43 : Paid 2 7 43 2 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_7_47 : Paid 2 7 47 1 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_7_54 : Paid 1 7 54 0 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized7 : Realized 7 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,row_7_34⟩
  · exact ⟨2,row_7_35⟩
  · exact ⟨2,row_7_36⟩
  · exact ⟨2,row_7_38⟩
  · exact ⟨2,row_7_40⟩
  · exact ⟨2,row_7_43⟩
  · exact ⟨2,row_7_47⟩
  · exact ⟨1,row_7_54⟩

private theorem row_8_34 : Paid 2 8 34 6 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_8_35 : Paid 2 8 35 5 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_8_36 : Paid 2 8 36 4 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_8_37 : Paid 2 8 37 3 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_8_39 : Paid 2 8 39 2 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_8_41 : Paid 2 8 41 1 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_8_44 : Paid 1 8 44 0 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized8 : Realized 8 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,row_8_34⟩
  · exact ⟨2,row_8_35⟩
  · exact ⟨2,row_8_36⟩
  · exact ⟨2,row_8_37⟩
  · exact ⟨2,row_8_39⟩
  · exact ⟨2,row_8_41⟩
  · exact ⟨1,row_8_44⟩

private theorem row_9_34 : Paid 2 9 34 6 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_9_35 : Paid 2 9 35 5 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_9_36 : Paid 1 9 36 4 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_9_37 : Paid 1 9 37 3 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_9_38 : Paid 1 9 38 2 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_9_39 : Paid 1 9 39 1 := ⟨by unfold Legal; decide, by decide +kernel⟩
private theorem row_9_41 : Paid 1 9 41 0 := ⟨by unfold Legal; decide, by decide +kernel⟩

private theorem realized9 : Realized 9 := by
  intro p hp
  simp only [stairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,row_9_34⟩
  · exact ⟨2,row_9_35⟩
  · exact ⟨1,row_9_36⟩
  · exact ⟨1,row_9_37⟩
  · exact ⟨1,row_9_38⟩
  · exact ⟨1,row_9_39⟩
  · exact ⟨1,row_9_41⟩

theorem realized {a:ℕ} (lo:1≤a) (hi:a≤9) : Realized a := by
  interval_cases a
  · exact realized1
  · exact realized2
  · exact realized3
  · exact realized4
  · exact realized5
  · exact realized6
  · exact realized7
  · exact realized8
  · exact realized9

#print axioms realized
end Research6966.Five93

