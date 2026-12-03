import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6971.Band2327.SpreadWide
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 530820⟩
abbrev box := SpreadCatalogue.box
def nodes : ℕ := 794969684312064
def moment : ℕ := 8121946626507

private theorem node_cap : P1_7_1.nodeRows shape ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows shape (by decide) (by decide)
  have closed : 262144*P1_7_1_2.sixPerNode (shape.m-2*shape.J) shape.J = 6*nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_cap : P1_7_1.groupedPoleMoment shape.B shape.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 4145 900 8121946626507 (by decide) (by decide +kernel)

private theorem from_fee22 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179720)
    (cost : SpreadInterval.costSum shape 179720 e a n 2326 2329 ≤ 1308343459) :
    PadeCutoff.excluded 179720 h e a n shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lower upper (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;>
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;>
    decide +kernel

private theorem case22_7_20 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 22 7 20 shape box nodes moment := by
  apply from_fee22 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case22_8_21 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 22 8 21 shape box nodes moment := by
  apply from_fee22 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case22_9_22 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 22 9 22 shape box nodes moment := by
  apply from_fee22 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case22_12_22 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 22 12 22 shape box nodes moment := by
  apply from_fee22 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case22_13_22 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 22 13 22 shape box nodes moment := by
  apply from_fee22 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

theorem classify22 {h : ℕ} {D : PoleData h}
    (lower : 2326 ≤ h) (upper : h ≤ 2329) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 22 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 9 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 9) :
      PadeCutoff.excluded 179720 h 22 a (22-9+a) shape box nodes moment := by
    interval_cases a
    · exact case22_7_20 lower upper
    · exact case22_8_21 lower upper
    · exact case22_9_22 lower upper
  have right (a : ℕ) (lo : 12 ≤ a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179720 h 22 a 22 shape box nodes moment := by
    interval_cases a
    · exact case22_12_22 lower upper
    · exact case22_13_22 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179720 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179720) (e:=22) (c:=9) (amax:=6)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem from_fee24 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179720)
    (cost : SpreadInterval.costSum shape 179720 e a n 2326 2329 ≤ 1308343459) :
    PadeCutoff.excluded 179720 h e a n shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lower upper (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;>
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;>
    decide +kernel

private theorem case24_6_21 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 24 6 21 shape box nodes moment := by
  apply from_fee24 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case24_7_22 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 24 7 22 shape box nodes moment := by
  apply from_fee24 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case24_8_23 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 24 8 23 shape box nodes moment := by
  apply from_fee24 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case24_9_24 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 24 9 24 shape box nodes moment := by
  apply from_fee24 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case24_13_24 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 24 13 24 shape box nodes moment := by
  apply from_fee24 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case24_14_24 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 24 14 24 shape box nodes moment := by
  apply from_fee24 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case24_15_24 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 24 15 24 shape box nodes moment := by
  apply from_fee24 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

theorem classify24 {h : ℕ} {D : PoleData h}
    (lower : 2326 ≤ h) (upper : h ≤ 2329) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 24 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 9 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 9) :
      PadeCutoff.excluded 179720 h 24 a (24-9+a) shape box nodes moment := by
    interval_cases a
    · exact case24_6_21 lower upper
    · exact case24_7_22 lower upper
    · exact case24_8_23 lower upper
    · exact case24_9_24 lower upper
  have right (a : ℕ) (lo : 13 ≤ a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179720 h 24 a 24 shape box nodes moment := by
    interval_cases a
    · exact case24_13_24 lower upper
    · exact case24_14_24 lower upper
    · exact case24_15_24 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179720 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179720) (e:=24) (c:=9) (amax:=5)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

/-- A stronger control for any already fixed primitive graph on the same sheets. -/
theorem tighten_nine22 {h : ℕ} {D : PoleData h}
    (lower : 2326 ≤ h) (upper : h ≤ 2329) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q∈S, Parent q) (pass : ∀ q∈S, TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {f : Equation} (project : ProjectedProduct S f) (large : 22 ≤ f.natDegree)
    {G : Pade.Row SeedField} (gp : G.primitive) {c : ℕ} (room : 9 ≤ c) (gap : 2*c < f.natDegree)
    (weak : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c) :
    Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 9 := by
  classical
  obtain ⟨H, hp, _, strong⟩ := classify22 lower upper Crt word S live geo pass project large
  obtain ⟨f', T, v, project', size, on⟩ := Pade.Native.projected_sheets S live geo
  have eq : f.natDegree = T.card := (NearTerminal.same_degree project project').trans size.symm
  let emb : SeedField →+* Pade.Native.Sep := algebraMap _ _
  have relaxed : Pade.Controls (H.map emb) (Pade.Native.sheets S) c :=
    fun t v valid => (strong t v valid).trans room
  obtain ⟨t, nz, same⟩ := Pade.unique_control (Pade.Native.sheets S) T.card c
    (by omega) ⟨T,v,rfl,on⟩ ((Pade.Row.primitive_map emb).mpr hp)
    ((Pade.Row.primitive_map emb).mpr gp) relaxed weak
  change Pade.Controls (G.map emb) (Pade.Native.sheets S) 9
  rw [same]
  exact Pade.Controls.scale strong nz

/-- A stronger control for any already fixed primitive graph on the same sheets. -/
theorem tighten_nine24 {h : ℕ} {D : PoleData h}
    (lower : 2326 ≤ h) (upper : h ≤ 2329) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q∈S, Parent q) (pass : ∀ q∈S, TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {f : Equation} (project : ProjectedProduct S f) (large : 24 ≤ f.natDegree)
    {G : Pade.Row SeedField} (gp : G.primitive) {c : ℕ} (room : 9 ≤ c) (gap : 2*c < f.natDegree)
    (weak : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c) :
    Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 9 := by
  classical
  obtain ⟨H, hp, _, strong⟩ := classify24 lower upper Crt word S live geo pass project large
  obtain ⟨f', T, v, project', size, on⟩ := Pade.Native.projected_sheets S live geo
  have eq : f.natDegree = T.card := (NearTerminal.same_degree project project').trans size.symm
  let emb : SeedField →+* Pade.Native.Sep := algebraMap _ _
  have relaxed : Pade.Controls (H.map emb) (Pade.Native.sheets S) c :=
    fun t v valid => (strong t v valid).trans room
  obtain ⟨t, nz, same⟩ := Pade.unique_control (Pade.Native.sheets S) T.card c
    (by omega) ⟨T,v,rfl,on⟩ ((Pade.Row.primitive_map emb).mpr hp)
    ((Pade.Row.primitive_map emb).mpr gp) relaxed weak
  change Pade.Controls (G.map emb) (Pade.Native.sheets S) 9
  rw [same]
  exact Pade.Controls.scale strong nz

private theorem from_fee28 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179720)
    (cost : SpreadInterval.costSum shape 179720 e a n 2326 2329 ≤ 1308343459) :
    PadeCutoff.excluded 179720 h e a n shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lower upper (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;>
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;>
    decide +kernel

private theorem case28_5_24 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 5 24 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_6_25 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 6 25 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_7_26 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 7 26 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_8_27 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 8 27 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_9_28 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 9 28 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_15_28 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 15 28 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_16_28 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 16 28 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_17_28 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 17 28 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_18_28 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 18 28 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case28_19_28 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 28 19 28 shape box nodes moment := by
  apply from_fee28 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

theorem classify28 {h : ℕ} {D : PoleData h}
    (lower : 2326 ≤ h) (upper : h ≤ 2329) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 28 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 9 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 9) :
      PadeCutoff.excluded 179720 h 28 a (28-9+a) shape box nodes moment := by
    interval_cases a
    · exact case28_5_24 lower upper
    · exact case28_6_25 lower upper
    · exact case28_7_26 lower upper
    · exact case28_8_27 lower upper
    · exact case28_9_28 lower upper
  have right (a : ℕ) (lo : 15 ≤ a) (hi : a ≤ 28-9) :
      PadeCutoff.excluded 179720 h 28 a 28 shape box nodes moment := by
    interval_cases a
    · exact case28_15_28 lower upper
    · exact case28_16_28 lower upper
    · exact case28_17_28 lower upper
    · exact case28_18_28 lower upper
    · exact case28_19_28 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179720 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179720) (e:=28) (c:=9) (amax:=4)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem from_fee37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179720)
    (cost : SpreadInterval.costSum shape 179720 e a n 2326 2329 ≤ 1308343459) :
    PadeCutoff.excluded 179720 h e a n shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lower upper (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;>
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;>
    decide +kernel

private theorem case37_4_32 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 4 32 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_5_33 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 5 33 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_6_34 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 6 34 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_7_35 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 7 35 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_8_36 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 8 36 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_9_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 9 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_19_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 19 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_20_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 20 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_21_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 21 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_22_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 22 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_23_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 23 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_24_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 24 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_25_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 25 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_26_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 26 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_27_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 27 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

private theorem case37_28_37 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 37 28 37 shape box nodes moment := by
  apply from_fee37 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

theorem classify37 {h : ℕ} {D : PoleData h}
    (lower : 2326 ≤ h) (upper : h ≤ 2329) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 37 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 3 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 9 := by
  have left (a : ℕ) (lo : 3 < a) (hi : a ≤ 9) :
      PadeCutoff.excluded 179720 h 37 a (37-9+a) shape box nodes moment := by
    interval_cases a
    · exact case37_4_32 lower upper
    · exact case37_5_33 lower upper
    · exact case37_6_34 lower upper
    · exact case37_7_35 lower upper
    · exact case37_8_36 lower upper
    · exact case37_9_37 lower upper
  have right (a : ℕ) (lo : 19 ≤ a) (hi : a ≤ 37-9) :
      PadeCutoff.excluded 179720 h 37 a 37 shape box nodes moment := by
    interval_cases a
    · exact case37_19_37 lower upper
    · exact case37_20_37 lower upper
    · exact case37_21_37 lower upper
    · exact case37_22_37 lower upper
    · exact case37_23_37 lower upper
    · exact case37_24_37 lower upper
    · exact case37_25_37 lower upper
    · exact case37_26_37 lower upper
    · exact case37_27_37 lower upper
    · exact case37_28_37 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179720 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179720) (e:=37) (c:=9) (amax:=3)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem from_fee65 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179720)
    (cost : SpreadInterval.costSum shape 179720 e a n 2326 2329 ≤ 1308343459) :
    PadeCutoff.excluded 179720 h e a n shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lower upper (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;>
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;>
    decide +kernel

private theorem case65_3_59 {h : ℕ} (lower : 2326 ≤ h) (upper : h ≤ 2329) :
    PadeCutoff.excluded 179720 h 65 3 59 shape box nodes moment := by
  apply from_fee65 lower upper _ _ _ (by decide) (by decide) (by decide)
  decide +kernel

theorem classify65 {h : ℕ} {D : PoleData h}
    (lower : 2326 ≤ h) (upper : h ≤ 2329) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179720 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 65 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 2 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 9 := by
  classical
  obtain ⟨G, gp, deg, strong⟩ :=
    classify37 lower upper Crt word S live geo pass whole ((by decide : 37 ≤ 65).trans large)
  refine ⟨G,gp,?_,strong⟩
  by_contra bad
  have eq : G.graphDegree = 3 := by omega
  obtain ⟨f', T, v, proj, size, onSheet⟩ := Pade.Native.projected_sheets S live geo
  let H := G.map (algebraMap SeedField Pade.Native.Sep)
  let on := T.filter (fun y => H.err v y = 0)
  let away := T \ on
  have miss := strong away v (by
    intro y hy
    obtain ⟨mem, out⟩ := mem_sdiff.mp hy
    exact ⟨onSheet y mem, fun zero => out (mem_filter.mpr ⟨mem,zero⟩)⟩)
  rw [Pade.Row.degree_map,eq] at miss
  have total : on.card + away.card = T.card := by
    rw [Nat.add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  have sz : 65 ≤ T.card := large.trans_eq ((NearTerminal.same_degree whole proj).trans size.symm)
  obtain ⟨kept, subset, keepSize⟩ := exists_subset_card_eq (show 59 ≤ on.card by omega)
  let emb : Pade.Native.Sep →+* K1_14_3.SeedClosure :=
    (separableClosure SeedField K1_14_3.SeedClosure).val.toRingHom
  let pts := kept.image emb
  let slope (z : K1_14_3.SeedClosure) := if t : ∃ y∈kept, emb y=z then emb (v t.choose) else 0
  have atPoint y (hy : y∈kept) : slope (emb y) = emb (v y) := by
    have t : ∃ z∈kept, emb z=emb y := ⟨y,hy,rfl⟩
    simp only [slope,dite_eq_left t,emb.injective t.choose_spec.2]
  have keptCount : pts.card = 59 := (card_image_of_injective _ emb.injective).trans keepSize
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179720 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  have price := PadeCutoff.not_excluded (h:=h) (A:=179720) (e:=65)
    (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
    (by decide) (by decide) width node_cap pole_cap geo pass whole (by decide) large pts slope
    ((H.primitive_map emb).mpr ((G.primitive_map (algebraMap SeedField Pade.Native.Sep)).mpr gp)) (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      rw [atPoint z hz]
      obtain ⟨mem, hit⟩ := mem_filter.mp (subset hz)
      refine ⟨(Pade.Native.sheets_iff ..).mp (onSheet z mem),?_⟩
      change (H.a.map emb).eval (emb z)*slope (emb z) - (H.b.map emb).eval (emb z) = 0
      rw [atPoint z hz]
      simpa only [Pade.Row.err,map_sub,map_mul,eval_map_apply,map_zero] using congrArg emb hit)
  have hd : H.graphDegree = 3 := (Pade.Row.degree_map _ _).trans eq
  apply price
  rw [Pade.Row.degree_map,hd,keptCount]
  exact case65_3_59 lower upper

end Koala6971.Band2327.SpreadWide


namespace Koala6971.Band2327.Classification
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open Research6969.TransitionClassification (agreement grade content maxGraph band lower_bound)

theorem classify {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2326≤h) (hi:h≤2329) (b:Fin 8) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (large:grade b≤f.natDegree) :
    ∃ G:Pade.Row SeedField, G.primitive ∧
      ((G.graphDegree≤maxGraph b ∧
        Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b)) ∨
       (f.natDegree = 64 ∧ G.graphDegree = 3 ∧
        Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 10)) := by
  fin_cases b
  · obtain ⟨G, p, d, c⟩ := SpreadWide.classify22 lo hi Crt word S live geo pass whole (large.trans' (by decide))
    exact ⟨G, p, Or.inl ⟨d, c⟩⟩
  · obtain ⟨G, p, d, c⟩ := SpreadWide.classify22 lo hi Crt word S live geo pass whole (large.trans' (by decide))
    exact ⟨G, p, Or.inl ⟨d, c⟩⟩
  · obtain ⟨G, p, d, c⟩ := SpreadWide.classify24 (lo.trans' (by decide)) hi Crt word S live geo pass whole (large.trans' (by decide))
    exact ⟨G, p, Or.inl ⟨d, c⟩⟩
  · obtain ⟨G, p, d, c⟩ := SpreadWide.classify28 lo hi Crt word S live geo pass whole (large.trans' (by decide))
    exact ⟨G, p, Or.inl ⟨d, c⟩⟩
  · obtain ⟨G, p, d, c⟩ := SpreadWide.classify28 lo hi Crt word S live geo pass whole (large.trans' (by decide))
    exact ⟨G, p, Or.inl ⟨d, c⟩⟩
  · obtain ⟨G, p, d, c⟩ := SpreadWide.classify37 lo hi Crt word S live geo pass whole (large.trans' (by decide))
    exact ⟨G, p, Or.inl ⟨d, c⟩⟩
  · obtain ⟨G, p, d, c⟩ := SpreadWide.classify37 lo hi Crt word S live geo pass whole (large.trans' (by decide))
    exact ⟨G, p, Or.inl ⟨d, fun t v valid => (c t v valid).trans (by decide)⟩⟩
  · by_cases h65 : 65 ≤ f.natDegree
    · obtain ⟨G, p, d, c⟩ := SpreadWide.classify65 lo hi Crt word S live geo pass whole h65
      exact ⟨G, p, Or.inl ⟨d, fun t v valid => (c t v valid).trans (by decide)⟩⟩
    · have h64 : f.natDegree = 64 := by
        have hlo : 64 ≤ f.natDegree := large.trans' (by decide)
        omega
      obtain ⟨G, p, d, c⟩ := SpreadWide.classify37 lo hi Crt word S live geo pass whole (by omega)
      by_cases d2 : G.graphDegree ≤ 2
      · exact ⟨G, p, Or.inl ⟨d2, fun t v valid => (c t v valid).trans (by decide)⟩⟩
      · exact ⟨G, p, Or.inr ⟨h64, by omega, fun t v valid => (c t v valid).trans (by decide)⟩⟩

theorem graph_above_twenty_one {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (lo:2326≤h) (hi:h≤2329) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f:Equation} (whole:ProjectedProduct S f) (large:22≤f.natDegree) :
    ∃ G:Pade.Row SeedField, G.primitive ∧
      ((G.graphDegree≤maxGraph (band f.natDegree) ∧
        Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree))) ∨
       (f.natDegree = 64 ∧ G.graphDegree = 3 ∧
        Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 10)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end
end Koala6971.Band2327.Classification
