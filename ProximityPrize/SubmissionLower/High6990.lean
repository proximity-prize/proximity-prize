import ProximityPrize.SubmissionLower.Refine6990
import ProximityPrize.SubmissionLower.Coarse6990
import ProximityPrize.SubmissionLower.Coarse52_6990
import ProximityPrize.SubmissionLower.AxisWitness89
namespace Research6966.Leaf6990
open K1_14 K1_14_3 Polynomial Finset Koala6978.Mid80
open K1_14_1 (PoleData CRTLift)
open _root_.Research6969 _root_.Lower6960
set_option maxHeartbeats 2400000

def content52 : ℕ → ℕ
  | 1 => 25
  | 2 => 21
  | 3 => 14
  | 4 => 11
  | 5 => 9
  | 6 => 7
  | _ => 0
theorem high52 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2390 ≤ h) (hi : h ≤ 2619)
    (parents : Finset Surface) (live : parents.Nonempty) (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 ⟨2978,4145,900,504000⟩ q)
    {f : Equation} (pr : ProjectedProduct parents f) (deg : 52 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
    Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) (content52 G.graphDegree) := by
  obtain ⟨G,gp,top,coarse⟩ := Coarse52_6990.classify52 lo hi Crt word parents live geo pass pr deg
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (by rw [NativeGraphMarks.slope_degree N gp]; decide)
  have pos : 1 ≤ G.graphDegree := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
  generalize eq : G.graphDegree = a at top pos
  interval_cases a
  · exact ⟨G,gp,by omega,by rw [eq]; exact coarse⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_52_2
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_52_3
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_52_4
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_52_5
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_52_6
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_52_7
    have z := ctl ∅ (fun _ => 0) (by simp)
    rw [Pade.Row.degree_map, eq] at z
    omega
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_52_8
    have z := ctl ∅ (fun _ => 0) (by simp)
    rw [Pade.Row.degree_map, eq] at z
    omega
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_52_9
    have z := ctl ∅ (fun _ => 0) (by simp)
    rw [Pade.Row.degree_map, eq] at z
    omega
#print axioms high52

def content53 : ℕ → ℕ
  | 1 => 26
  | 2 => 19
  | 3 => 14
  | 4 => 11
  | 5 => 8
  | 6 => 7
  | _ => 0
theorem high53 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2390 ≤ h) (hi : h ≤ 2619)
    (parents : Finset Surface) (live : parents.Nonempty) (geo : ∀ q ∈ parents, Parent q)
    (pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179526 ⟨2978,4145,900,504000⟩ q)
    {f : Equation} (pr : ProjectedProduct parents f) (deg : 53 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
    Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents) (content53 G.graphDegree) := by
  obtain ⟨G,gp,top,coarse⟩ := Coarse6990.classify53 lo hi Crt word parents live geo pass pr deg
  obtain ⟨N⟩ := PadeNativeQuotient.exists_native gp
  obtain ⟨physical⟩ := HelperPhysicalModel.exists_model Crt (NativeWitnessBank.irreducible N gp)
    (by rw [NativeGraphMarks.slope_degree N gp]; decide)
  have pos : 1 ≤ G.graphDegree := (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..)
  generalize eq : G.graphDegree = a at top pos
  interval_cases a
  · exact ⟨G,gp,by omega,by rw [eq]; exact coarse⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_53_2
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_53_3
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_53_4
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_53_5
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_53_6
    exact ⟨G,gp,by omega,by rw [eq]; exact ctl⟩
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_53_7
    have z := ctl ∅ (fun _ => 0) (by simp)
    rw [Pade.Row.degree_map, eq] at z
    omega
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_53_8
    have z := ctl ∅ (fun _ => 0) (by simp)
    rw [Pade.Row.degree_map, eq] at z
    omega
  · have ctl := refine_control Crt word lo hi parents live geo pass pr deg (by decide) gp eq N physical coarse cover_53_9
    have z := ctl ∅ (fun _ => 0) (by simp)
    rw [Pade.Row.degree_map, eq] at z
    omega
#print axioms high53
end Research6966.Leaf6990
