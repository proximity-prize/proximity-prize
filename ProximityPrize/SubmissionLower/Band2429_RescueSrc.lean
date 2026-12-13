import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band2429_HelperForbid
import ProximityPrize.SubmissionLower.Band2429_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6978.Band2429.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6978.Band2429.HelperForbid (avoiding_of_tri_cover)
open scoped Classical

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

abbrev bankS2_0 (u : ℕ) : P1_7.Bank := ⟨⟨1600, 2223, 499, u⟩, 126442995712000, 690727003671⟩
theorem bankS2_0_ok (u : ℕ) : P3_7_1.BankOK (bankS2_0 u) := bank_ok 1600 2223 499 u 126442995712000 690727003671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_1 (u : ℕ) : P1_7.Bank := ⟨⟨3600, 5002, 1123, u⟩, 1438175192416256, 17671869262490⟩
theorem bankS2_1_ok (u : ℕ) : P3_7_1.BankOK (bankS2_1 u) := bank_ok 3600 5002 1123 u 1438175192416256 17671869262490 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000, 6947, 1560, u⟩, 3852256296304640, 65730411504809⟩
theorem bankS2_2_ok (u : ℕ) : P3_7_1.BankOK (bankS2_2 u) := bank_ok 5000 6947 1560 u 3852256296304640 65730411504809 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13895, 3120, u⟩, 30803662922055680, 1051303191830487⟩
theorem bankS2_3_ok (u : ℕ) : P3_7_1.BankOK (bankS2_3 u) := bank_ok 10000 13895 3120 u 30803662922055680 1051303191830487 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_4 (u : ℕ) : P1_7.Bank := ⟨⟨15000, 20842, 4680, u⟩, 103946178653061120, 5320752741464819⟩
theorem bankS2_4_ok (u : ℕ) : P3_7_1.BankOK (bankS2_4 u) := bank_ok 15000 20842 4680 u 103946178653061120 5320752741464819 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_5 (u : ℕ) : P1_7.Bank := ⟨⟨22000, 30569, 6864, u⟩, 327913853482434560, 24619394807396392⟩
theorem bankS2_5_ok (u : ℕ) : P3_7_1.BankOK (bankS2_5 u) := bank_ok 22000 30569 6864 u 327913853482434560 24619394807396392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_0 (u : ℕ) : P1_7.Bank := ⟨⟨1200, 1669, 366, u⟩, 52501327642624, 215795999824⟩
theorem bankS3_0_ok (u : ℕ) : P3_7_1.BankOK (bankS3_0 u) := bank_ok 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_1 (u : ℕ) : P1_7.Bank := ⟨⟨2500, 3476, 762, u⟩, 473522575769600, 4048449491374⟩
theorem bankS3_1_ok (u : ℕ) : P3_7_1.BankOK (bankS3_1 u) := bank_ok 2500 3476 762 u 473522575769600 4048449491374 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000, 6952, 1525, u⟩, 3786485471641600, 64730258959759⟩
theorem bankS3_2_ok (u : ℕ) : P3_7_1.BankOK (bankS3_2 u) := bank_ok 5000 6952 1525 u 3786485471641600 64730258959759 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13905, 3050, u⟩, 30277552943923200, 1035300083288116⟩
theorem bankS3_3_ok (u : ℕ) : P3_7_1.BankOK (bankS3_3 u) := bank_ok 10000 13905 3050 u 30277552943923200 1035300083288116 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_4 (u : ℕ) : P1_7.Bank := ⟨⟨18000, 25029, 5490, u⟩, 176541548665896960, 10865255917025424⟩
theorem bankS3_4_ok (u : ℕ) : P3_7_1.BankOK (bankS3_4 u) := bank_ok 18000 25029 5490 u 176541548665896960 10865255917025424 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_5 (u : ℕ) : P1_7.Bank := ⟨⟨26000, 36153, 7930, u⟩, 532003293522821120, 47293188339362755⟩
theorem bankS3_5_ok (u : ℕ) : P3_7_1.BankOK (bankS3_5 u) := bank_ok 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_a2_30_s0 : Request := ⟨bankS2_0 14304, 0, 2, 1, 299008, 30⟩
private theorem cov_a2_30_s0 : Cover (Triangular req_a2_30_s0) 2641 2487 [2492, 2510, 2563, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_0 14304).shape (Lower6960.HelperSource.cutoffCount (bankS2_0 14304).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s0 [2492, 2510, 2563, 2641] (bankS2_0_ok 14304) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s0; decide +kernel) cov_a2_30_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s1 : Request := ⟨bankS2_1 31092, 10, 2, 1, 299008, 30⟩
private theorem cov_a2_30_s1 : Cover (Triangular req_a2_30_s1) 2641 2487 [2493, 2513, 2570, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_1 31092).shape (Lower6960.HelperSource.cutoffCount (bankS2_1 31092).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s1 [2493, 2513, 2570, 2641] (bankS2_1_ok 31092) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s1; decide +kernel) cov_a2_30_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s2 : Request := ⟨bankS2_2 46527, 25, 2, 1, 299008, 30⟩
private theorem cov_a2_30_s2 : Cover (Triangular req_a2_30_s2) 2641 2487 [2491, 2505, 2545, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_2 46527).shape (Lower6960.HelperSource.cutoffCount (bankS2_2 46527).shape 179623 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s2 [2491, 2505, 2545, 2641] (bankS2_2_ok 46527) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s2; decide +kernel) cov_a2_30_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s3 : Request := ⟨bankS2_3 95952, 65, 2, 1, 299008, 30⟩
private theorem cov_a2_30_s3 : Cover (Triangular req_a2_30_s3) 2641 2487 [2490, 2501, 2532, 2619, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_3 95952).shape (Lower6960.HelperSource.cutoffCount (bankS2_3 95952).shape 179623 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s3 [2490, 2501, 2532, 2619, 2641] (bankS2_3_ok 95952) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s3; decide +kernel) cov_a2_30_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s4 : Request := ⟨bankS2_4 148968, 110, 2, 1, 299008, 30⟩
private theorem cov_a2_30_s4 : Cover (Triangular req_a2_30_s4) 2641 2487 [2489, 2498, 2523, 2593, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_4 148968).shape (Lower6960.HelperSource.cutoffCount (bankS2_4 148968).shape 179623 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s4 [2489, 2498, 2523, 2593, 2641] (bankS2_4_ok 148968) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s4; decide +kernel) cov_a2_30_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_30_s5 : Request := ⟨bankS2_5 225514, 175, 2, 1, 299008, 30⟩
private theorem cov_a2_30_s5 : Cover (Triangular req_a2_30_s5) 2641 2487 [2489, 2497, 2520, 2584, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_30_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_5 225514).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 225514).shape 179623 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_30_s5 [2489, 2497, 2520, 2584, 2641] (bankS2_5_ok 225514) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_30_s5; decide +kernel) cov_a2_30_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a2_30 : List (P1_7.Bank × ℕ) := [(bankS2_0 14304, 0), (bankS2_1 31092, 10), (bankS2_2 46527, 25), (bankS2_3 95952, 65), (bankS2_4 148968, 110), (bankS2_5 225514, 175)]
theorem avoids_a2_30 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 30 ≤ seedDegree G) :
    ∀ st ∈ stages_a2_30, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a2_30, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a2_30_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_30_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a2_31_s0 : Request := ⟨bankS2_0 13182, 0, 2, 1, 299008, 31⟩
private theorem cov_a2_31_s0 : Cover (Triangular req_a2_31_s0) 2641 2487 [2487, 2489, 2495, 2513, 2566, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_0 13182).shape (Lower6960.HelperSource.cutoffCount (bankS2_0 13182).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s0 [2487, 2489, 2495, 2513, 2566, 2641] (bankS2_0_ok 13182) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s0; decide +kernel) cov_a2_31_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s1 : Request := ⟨bankS2_1 28851, 10, 2, 1, 299008, 31⟩
private theorem cov_a2_31_s1 : Cover (Triangular req_a2_31_s1) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_1 28851).shape (Lower6960.HelperSource.cutoffCount (bankS2_1 28851).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s1 [2487, 2489, 2495, 2512, 2561, 2641] (bankS2_1_ok 28851) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s1; decide +kernel) cov_a2_31_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s2 : Request := ⟨bankS2_2 42615, 25, 2, 1, 299008, 31⟩
private theorem cov_a2_31_s2 : Cover (Triangular req_a2_31_s2) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_2 42615).shape (Lower6960.HelperSource.cutoffCount (bankS2_2 42615).shape 179623 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s2 [2487, 2489, 2495, 2512, 2560, 2641] (bankS2_2_ok 42615) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s2; decide +kernel) cov_a2_31_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s3 : Request := ⟨bankS2_3 87432, 65, 2, 1, 299008, 31⟩
private theorem cov_a2_31_s3 : Cover (Triangular req_a2_31_s3) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_3 87432).shape (Lower6960.HelperSource.cutoffCount (bankS2_3 87432).shape 179623 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s3 [2487, 2489, 2495, 2512, 2560, 2641] (bankS2_3_ok 87432) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s3; decide +kernel) cov_a2_31_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s4 : Request := ⟨bankS2_4 134706, 110, 2, 1, 299008, 31⟩
private theorem cov_a2_31_s4 : Cover (Triangular req_a2_31_s4) 2641 2487 [2487, 2489, 2495, 2512, 2559, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_4 134706).shape (Lower6960.HelperSource.cutoffCount (bankS2_4 134706).shape 179623 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s4 [2487, 2489, 2495, 2512, 2559, 2641] (bankS2_4_ok 134706) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s4; decide +kernel) cov_a2_31_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a2_31_s5 : Request := ⟨bankS2_5 202320, 175, 2, 1, 299008, 31⟩
private theorem cov_a2_31_s5 : Cover (Triangular req_a2_31_s5) 2641 2487 [2487, 2489, 2495, 2512, 2559, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a2_31_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS2_5 202320).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 202320).shape 179623 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s5 [2487, 2489, 2495, 2512, 2559, 2641] (bankS2_5_ok 202320) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a2_31_s5; decide +kernel) cov_a2_31_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a2_31 : List (P1_7.Bank × ℕ) := [(bankS2_0 13182, 0), (bankS2_1 28851, 10), (bankS2_2 42615, 25), (bankS2_3 87432, 65), (bankS2_4 134706, 110), (bankS2_5 202320, 175)]
theorem avoids_a2_31 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 2 ≤ jetDegree G) (hwt : 299008 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 31 ≤ seedDegree G) :
    ∀ st ∈ stages_a2_31, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a2_31, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a2_31_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a2_31_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_1_s0 : Request := ⟨bankS3_0 102009, 0, 3, 1, 385289, 1⟩
private theorem cov_a3_1_s0 : Cover (Triangular req_a3_1_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 102009).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 102009).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 102009) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s0; decide +kernel) cov_a3_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s1 : Request := ⟨bankS3_1 201106, 10, 3, 1, 385289, 1⟩
private theorem cov_a3_1_s1 : Cover (Triangular req_a3_1_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 201106).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 201106).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 201106) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s1; decide +kernel) cov_a3_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s2 : Request := ⟨bankS3_2 475090, 35, 3, 1, 385289, 1⟩
private theorem cov_a3_1_s2 : Cover (Triangular req_a3_1_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 475090).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 475090).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 475090) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s2; decide +kernel) cov_a3_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s3 : Request := ⟨bankS3_3 1046910, 85, 3, 1, 385289, 1⟩
private theorem cov_a3_1_s3 : Cover (Triangular req_a3_1_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 1046910).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 1046910).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 1046910) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s3; decide +kernel) cov_a3_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s4 : Request := ⟨bankS3_4 1683224, 150, 3, 1, 385289, 1⟩
private theorem cov_a3_1_s4 : Cover (Triangular req_a3_1_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1683224).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1683224).shape 179623 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 1683224) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s4; decide +kernel) cov_a3_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_1_s5 : Request := ⟨bankS3_5 2590018, 230, 3, 1, 385289, 1⟩
private theorem cov_a3_1_s5 : Cover (Triangular req_a3_1_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_1_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2590018).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2590018).shape 179623 h 230 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 2590018) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_1_s5; decide +kernel) cov_a3_1_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 102009, 0), (bankS3_1 201106, 10), (bankS3_2 475090, 35), (bankS3_3 1046910, 85), (bankS3_4 1683224, 150), (bankS3_5 2590018, 230)]
theorem avoids_a3_1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_1, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_1, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_1_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_1_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_5_s0 : Request := ⟨bankS3_0 86765, 0, 3, 1, 385289, 5⟩
private theorem cov_a3_5_s0 : Cover (Triangular req_a3_5_s0) 2641 2487 [2488, 2494, 2512, 2567, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 86765).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 86765).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s0 [2488, 2494, 2512, 2567, 2641] (bankS3_0_ok 86765) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s0; decide +kernel) cov_a3_5_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s1 : Request := ⟨bankS3_1 171100, 10, 3, 1, 385289, 5⟩
private theorem cov_a3_5_s1 : Cover (Triangular req_a3_5_s1) 2641 2487 [2488, 2494, 2512, 2564, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 171100).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 171100).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s1 [2488, 2494, 2512, 2564, 2641] (bankS3_1_ok 171100) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s1; decide +kernel) cov_a3_5_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s2 : Request := ⟨bankS3_2 404060, 35, 3, 1, 385289, 5⟩
private theorem cov_a3_5_s2 : Cover (Triangular req_a3_5_s2) 2641 2487 [2488, 2494, 2511, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 404060).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 404060).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s2 [2488, 2494, 2511, 2560, 2641] (bankS3_2_ok 404060) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s2; decide +kernel) cov_a3_5_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s3 : Request := ⟨bankS3_3 887397, 85, 3, 1, 385289, 5⟩
private theorem cov_a3_5_s3 : Cover (Triangular req_a3_5_s3) 2641 2487 [2488, 2493, 2508, 2550, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 887397).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 887397).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s3 [2488, 2493, 2508, 2550, 2641] (bankS3_3_ok 887397) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s3; decide +kernel) cov_a3_5_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s4 : Request := ⟨bankS3_4 1772079, 170, 3, 1, 385289, 5⟩
private theorem cov_a3_5_s4 : Cover (Triangular req_a3_5_s4) 2641 2487 [2487, 2490, 2499, 2524, 2595, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1772079).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1772079).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s4 [2487, 2490, 2499, 2524, 2595, 2641] (bankS3_4_ok 1772079) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s4; decide +kernel) cov_a3_5_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_5_s5 : Request := ⟨bankS3_5 2795279, 260, 3, 1, 385289, 5⟩
private theorem cov_a3_5_s5 : Cover (Triangular req_a3_5_s5) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_5_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2795279).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2795279).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_5_s5 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_5_ok 2795279) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_5_s5; decide +kernel) cov_a3_5_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_5 : List (P1_7.Bank × ℕ) := [(bankS3_0 86765, 0), (bankS3_1 171100, 10), (bankS3_2 404060, 35), (bankS3_3 887397, 85), (bankS3_4 1772079, 170), (bankS3_5 2795279, 260)]
theorem avoids_a3_5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 5 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_5, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_5, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_5_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_5_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_7_s0 : Request := ⟨bankS3_0 77247, 0, 3, 1, 385289, 7⟩
private theorem cov_a3_7_s0 : Cover (Triangular req_a3_7_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 77247).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 77247).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 77247) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s0; decide +kernel) cov_a3_7_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s1 : Request := ⟨bankS3_1 152404, 10, 3, 1, 385289, 7⟩
private theorem cov_a3_7_s1 : Cover (Triangular req_a3_7_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 152404).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 152404).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 152404) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s1; decide +kernel) cov_a3_7_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s2 : Request := ⟨bankS3_2 359834, 35, 3, 1, 385289, 7⟩
private theorem cov_a3_7_s2 : Cover (Triangular req_a3_7_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 359834).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 359834).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 359834) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s2; decide +kernel) cov_a3_7_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s3 : Request := ⟨bankS3_3 792858, 85, 3, 1, 385289, 7⟩
private theorem cov_a3_7_s3 : Cover (Triangular req_a3_7_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 792858).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 792858).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 792858) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s3; decide +kernel) cov_a3_7_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s4 : Request := ⟨bankS3_4 1587419, 170, 3, 1, 385289, 7⟩
private theorem cov_a3_7_s4 : Cover (Triangular req_a3_7_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1587419).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1587419).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 1587419) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s4; decide +kernel) cov_a3_7_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_7_s5 : Request := ⟨bankS3_5 2396486, 255, 3, 1, 385289, 7⟩
private theorem cov_a3_7_s5 : Cover (Triangular req_a3_7_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_7_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2396486).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2396486).shape 179623 h 255 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_7_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 2396486) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_7_s5; decide +kernel) cov_a3_7_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_7 : List (P1_7.Bank × ℕ) := [(bankS3_0 77247, 0), (bankS3_1 152404, 10), (bankS3_2 359834, 35), (bankS3_3 792858, 85), (bankS3_4 1587419, 170), (bankS3_5 2396486, 255)]
theorem avoids_a3_7 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 7 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_7, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_7, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_7_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_7_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_9_s0 : Request := ⟨bankS3_0 69685, 0, 3, 1, 385289, 9⟩
private theorem cov_a3_9_s0 : Cover (Triangular req_a3_9_s0) 2641 2487 [2487, 2491, 2503, 2539, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 69685).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 69685).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s0 [2487, 2491, 2503, 2539, 2641] (bankS3_0_ok 69685) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s0; decide +kernel) cov_a3_9_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s1 : Request := ⟨bankS3_1 137540, 10, 3, 1, 385289, 9⟩
private theorem cov_a3_9_s1 : Cover (Triangular req_a3_9_s1) 2641 2487 [2488, 2493, 2508, 2552, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 137540).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 137540).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s1 [2488, 2493, 2508, 2552, 2641] (bankS3_1_ok 137540) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s1; decide +kernel) cov_a3_9_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s2 : Request := ⟨bankS3_2 325109, 35, 3, 1, 385289, 9⟩
private theorem cov_a3_9_s2 : Cover (Triangular req_a3_9_s2) 2641 2487 [2488, 2493, 2508, 2551, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 325109).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 325109).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s2 [2488, 2493, 2508, 2551, 2641] (bankS3_2_ok 325109) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s2; decide +kernel) cov_a3_9_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s3 : Request := ⟨bankS3_3 714639, 85, 3, 1, 385289, 9⟩
private theorem cov_a3_9_s3 : Cover (Triangular req_a3_9_s3) 2641 2487 [2487, 2490, 2499, 2524, 2595, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 714639).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 714639).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s3 [2487, 2490, 2499, 2524, 2595, 2641] (bankS3_3_ok 714639) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s3; decide +kernel) cov_a3_9_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s4 : Request := ⟨bankS3_4 1428450, 170, 3, 1, 385289, 9⟩
private theorem cov_a3_9_s4 : Cover (Triangular req_a3_9_s4) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1428450).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1428450).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s4 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_4_ok 1428450) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s4; decide +kernel) cov_a3_9_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_9_s5 : Request := ⟨bankS3_5 2255262, 260, 3, 1, 385289, 9⟩
private theorem cov_a3_9_s5 : Cover (Triangular req_a3_9_s5) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_9_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2255262).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2255262).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s5 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_5_ok 2255262) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_9_s5; decide +kernel) cov_a3_9_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_9 : List (P1_7.Bank × ℕ) := [(bankS3_0 69685, 0), (bankS3_1 137540, 10), (bankS3_2 325109, 35), (bankS3_3 714639, 85), (bankS3_4 1428450, 170), (bankS3_5 2255262, 260)]
theorem avoids_a3_9 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 9 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_9, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_9, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_9_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_9_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_10_s0 : Request := ⟨bankS3_0 65071, 0, 3, 1, 385289, 10⟩
private theorem cov_a3_10_s0 : Cover (Triangular req_a3_10_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 65071).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 65071).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 65071) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s0; decide +kernel) cov_a3_10_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s1 : Request := ⟨bankS3_1 128478, 10, 3, 1, 385289, 10⟩
private theorem cov_a3_10_s1 : Cover (Triangular req_a3_10_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 128478).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 128478).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 128478) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s1; decide +kernel) cov_a3_10_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s2 : Request := ⟨bankS3_2 303059, 35, 3, 1, 385289, 10⟩
private theorem cov_a3_10_s2 : Cover (Triangular req_a3_10_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 303059).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 303059).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 303059) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s2; decide +kernel) cov_a3_10_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s3 : Request := ⟨bankS3_3 667537, 85, 3, 1, 385289, 10⟩
private theorem cov_a3_10_s3 : Cover (Triangular req_a3_10_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 667537).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 667537).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 667537) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s3; decide +kernel) cov_a3_10_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s4 : Request := ⟨bankS3_4 1335982, 170, 3, 1, 385289, 10⟩
private theorem cov_a3_10_s4 : Cover (Triangular req_a3_10_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1335982).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1335982).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 1335982) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s4; decide +kernel) cov_a3_10_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_10_s5 : Request := ⟨bankS3_5 2109787, 260, 3, 1, 385289, 10⟩
private theorem cov_a3_10_s5 : Cover (Triangular req_a3_10_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_10_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 2109787).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 2109787).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_10_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 2109787) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_10_s5; decide +kernel) cov_a3_10_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_10 : List (P1_7.Bank × ℕ) := [(bankS3_0 65071, 0), (bankS3_1 128478, 10), (bankS3_2 303059, 35), (bankS3_3 667537, 85), (bankS3_4 1335982, 170), (bankS3_5 2109787, 260)]
theorem avoids_a3_10 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 10 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_10, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_10, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_10_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_10_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_11_s0 : Request := ⟨bankS3_0 61570, 0, 3, 1, 385289, 11⟩
private theorem cov_a3_11_s0 : Cover (Triangular req_a3_11_s0) 2641 2487 [2487, 2491, 2503, 2539, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 61570).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 61570).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s0 [2487, 2491, 2503, 2539, 2641] (bankS3_0_ok 61570) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s0; decide +kernel) cov_a3_11_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s1 : Request := ⟨bankS3_1 121601, 10, 3, 1, 385289, 11⟩
private theorem cov_a3_11_s1 : Cover (Triangular req_a3_11_s1) 2641 2487 [2488, 2493, 2508, 2552, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 121601).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 121601).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s1 [2488, 2493, 2508, 2552, 2641] (bankS3_1_ok 121601) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s1; decide +kernel) cov_a3_11_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s2 : Request := ⟨bankS3_2 287170, 35, 3, 1, 385289, 11⟩
private theorem cov_a3_11_s2 : Cover (Triangular req_a3_11_s2) 2641 2487 [2488, 2493, 2508, 2551, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 287170).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 287170).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s2 [2488, 2493, 2508, 2551, 2641] (bankS3_2_ok 287170) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s2; decide +kernel) cov_a3_11_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s3 : Request := ⟨bankS3_3 631041, 85, 3, 1, 385289, 11⟩
private theorem cov_a3_11_s3 : Cover (Triangular req_a3_11_s3) 2641 2487 [2487, 2490, 2499, 2524, 2595, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 631041).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 631041).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s3 [2487, 2490, 2499, 2524, 2595, 2641] (bankS3_3_ok 631041) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s3; decide +kernel) cov_a3_11_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s4 : Request := ⟨bankS3_4 1260852, 170, 3, 1, 385289, 11⟩
private theorem cov_a3_11_s4 : Cover (Triangular req_a3_11_s4) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1260852).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1260852).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s4 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_4_ok 1260852) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s4; decide +kernel) cov_a3_11_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_11_s5 : Request := ⟨bankS3_5 1990025, 260, 3, 1, 385289, 11⟩
private theorem cov_a3_11_s5 : Cover (Triangular req_a3_11_s5) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_11_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1990025).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1990025).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_11_s5 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_5_ok 1990025) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_11_s5; decide +kernel) cov_a3_11_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_11 : List (P1_7.Bank × ℕ) := [(bankS3_0 61570, 0), (bankS3_1 121601, 10), (bankS3_2 287170, 35), (bankS3_3 631041, 85), (bankS3_4 1260852, 170), (bankS3_5 1990025, 260)]
theorem avoids_a3_11 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 11 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_11, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_11, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_11_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_11_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_12_s0 : Request := ⟨bankS3_0 57973, 0, 3, 1, 385289, 12⟩
private theorem cov_a3_12_s0 : Cover (Triangular req_a3_12_s0) 2641 2487 [2488, 2494, 2512, 2567, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 57973).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 57973).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s0 [2488, 2494, 2512, 2567, 2641] (bankS3_0_ok 57973) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s0; decide +kernel) cov_a3_12_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s1 : Request := ⟨bankS3_1 114524, 10, 3, 1, 385289, 12⟩
private theorem cov_a3_12_s1 : Cover (Triangular req_a3_12_s1) 2641 2487 [2488, 2494, 2512, 2564, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 114524).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 114524).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s1 [2488, 2494, 2512, 2564, 2641] (bankS3_1_ok 114524) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s1; decide +kernel) cov_a3_12_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s2 : Request := ⟨bankS3_2 269780, 35, 3, 1, 385289, 12⟩
private theorem cov_a3_12_s2 : Cover (Triangular req_a3_12_s2) 2641 2487 [2488, 2494, 2511, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 269780).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 269780).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s2 [2488, 2494, 2511, 2560, 2641] (bankS3_2_ok 269780) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s2; decide +kernel) cov_a3_12_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s3 : Request := ⟨bankS3_3 592005, 85, 3, 1, 385289, 12⟩
private theorem cov_a3_12_s3 : Cover (Triangular req_a3_12_s3) 2641 2487 [2488, 2493, 2508, 2550, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 592005).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 592005).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s3 [2488, 2493, 2508, 2550, 2641] (bankS3_3_ok 592005) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s3; decide +kernel) cov_a3_12_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s4 : Request := ⟨bankS3_4 1180977, 170, 3, 1, 385289, 12⟩
private theorem cov_a3_12_s4 : Cover (Triangular req_a3_12_s4) 2641 2487 [2487, 2490, 2499, 2524, 2595, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1180977).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1180977).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s4 [2487, 2490, 2499, 2524, 2595, 2641] (bankS3_4_ok 1180977) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s4; decide +kernel) cov_a3_12_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_12_s5 : Request := ⟨bankS3_5 1861325, 260, 3, 1, 385289, 12⟩
private theorem cov_a3_12_s5 : Cover (Triangular req_a3_12_s5) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_12_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1861325).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1861325).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s5 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_5_ok 1861325) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_12_s5; decide +kernel) cov_a3_12_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_12 : List (P1_7.Bank × ℕ) := [(bankS3_0 57973, 0), (bankS3_1 114524, 10), (bankS3_2 269780, 35), (bankS3_3 592005, 85), (bankS3_4 1180977, 170), (bankS3_5 1861325, 260)]
theorem avoids_a3_12 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_12, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_12, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_12_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_12_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_13_s0 : Request := ⟨bankS3_0 53590, 0, 3, 1, 385289, 13⟩
private theorem cov_a3_13_s0 : Cover (Triangular req_a3_13_s0) 2641 2487 [2487, 2491, 2503, 2539, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 53590).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 53590).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s0 [2487, 2491, 2503, 2539, 2641] (bankS3_0_ok 53590) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s0; decide +kernel) cov_a3_13_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s1 : Request := ⟨bankS3_1 105941, 10, 3, 1, 385289, 13⟩
private theorem cov_a3_13_s1 : Cover (Triangular req_a3_13_s1) 2641 2487 [2488, 2493, 2508, 2552, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 105941).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 105941).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s1 [2488, 2493, 2508, 2552, 2641] (bankS3_1_ok 105941) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s1; decide +kernel) cov_a3_13_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s2 : Request := ⟨bankS3_2 249795, 35, 3, 1, 385289, 13⟩
private theorem cov_a3_13_s2 : Cover (Triangular req_a3_13_s2) 2641 2487 [2488, 2493, 2508, 2551, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 249795).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 249795).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s2 [2488, 2493, 2508, 2551, 2641] (bankS3_2_ok 249795) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s2; decide +kernel) cov_a3_13_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s3 : Request := ⟨bankS3_3 548574, 85, 3, 1, 385289, 13⟩
private theorem cov_a3_13_s3 : Cover (Triangular req_a3_13_s3) 2641 2487 [2487, 2490, 2499, 2524, 2595, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 548574).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 548574).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s3 [2487, 2490, 2499, 2524, 2595, 2641] (bankS3_3_ok 548574) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s3; decide +kernel) cov_a3_13_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s4 : Request := ⟨bankS3_4 1095301, 170, 3, 1, 385289, 13⟩
private theorem cov_a3_13_s4 : Cover (Triangular req_a3_13_s4) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1095301).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1095301).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s4 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_4_ok 1095301) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s4; decide +kernel) cov_a3_13_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_13_s5 : Request := ⟨bankS3_5 1727757, 260, 3, 1, 385289, 13⟩
private theorem cov_a3_13_s5 : Cover (Triangular req_a3_13_s5) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_13_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1727757).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1727757).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_13_s5 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_5_ok 1727757) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_13_s5; decide +kernel) cov_a3_13_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_13 : List (P1_7.Bank × ℕ) := [(bankS3_0 53590, 0), (bankS3_1 105941, 10), (bankS3_2 249795, 35), (bankS3_3 548574, 85), (bankS3_4 1095301, 170), (bankS3_5 1727757, 260)]
theorem avoids_a3_13 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 13 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_13, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_13, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_13_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_13_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_14_s0 : Request := ⟨bankS3_0 49267, 0, 3, 1, 385289, 14⟩
private theorem cov_a3_14_s0 : Cover (Triangular req_a3_14_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 49267).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 49267).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 49267) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s0; decide +kernel) cov_a3_14_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s1 : Request := ⟨bankS3_1 97463, 10, 3, 1, 385289, 14⟩
private theorem cov_a3_14_s1 : Cover (Triangular req_a3_14_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 97463).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 97463).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 97463) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s1; decide +kernel) cov_a3_14_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s2 : Request := ⟨bankS3_2 229153, 35, 3, 1, 385289, 14⟩
private theorem cov_a3_14_s2 : Cover (Triangular req_a3_14_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 229153).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 229153).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 229153) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s2; decide +kernel) cov_a3_14_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s3 : Request := ⟨bankS3_3 504047, 85, 3, 1, 385289, 14⟩
private theorem cov_a3_14_s3 : Cover (Triangular req_a3_14_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 504047).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 504047).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 504047) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s3; decide +kernel) cov_a3_14_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s4 : Request := ⟨bankS3_4 1007252, 170, 3, 1, 385289, 14⟩
private theorem cov_a3_14_s4 : Cover (Triangular req_a3_14_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 1007252).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1007252).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 1007252) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s4; decide +kernel) cov_a3_14_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_14_s5 : Request := ⟨bankS3_5 1588758, 260, 3, 1, 385289, 14⟩
private theorem cov_a3_14_s5 : Cover (Triangular req_a3_14_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_14_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1588758).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1588758).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_14_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 1588758) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_14_s5; decide +kernel) cov_a3_14_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_14 : List (P1_7.Bank × ℕ) := [(bankS3_0 49267, 0), (bankS3_1 97463, 10), (bankS3_2 229153, 35), (bankS3_3 504047, 85), (bankS3_4 1007252, 170), (bankS3_5 1588758, 260)]
theorem avoids_a3_14 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 14 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_14, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_14, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_14_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_14_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_15_s0 : Request := ⟨bankS3_0 45810, 0, 3, 1, 385289, 15⟩
private theorem cov_a3_15_s0 : Cover (Triangular req_a3_15_s0) 2641 2487 [2487, 2491, 2503, 2539, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 45810).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 45810).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s0 [2487, 2491, 2503, 2539, 2641] (bankS3_0_ok 45810) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s0; decide +kernel) cov_a3_15_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s1 : Request := ⟨bankS3_1 90691, 10, 3, 1, 385289, 15⟩
private theorem cov_a3_15_s1 : Cover (Triangular req_a3_15_s1) 2641 2487 [2488, 2493, 2508, 2552, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 90691).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 90691).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s1 [2488, 2493, 2508, 2552, 2641] (bankS3_1_ok 90691) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s1; decide +kernel) cov_a3_15_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s2 : Request := ⟨bankS3_2 213257, 35, 3, 1, 385289, 15⟩
private theorem cov_a3_15_s2 : Cover (Triangular req_a3_15_s2) 2641 2487 [2488, 2493, 2508, 2551, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 213257).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 213257).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s2 [2488, 2493, 2508, 2551, 2641] (bankS3_2_ok 213257) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s2; decide +kernel) cov_a3_15_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s3 : Request := ⟨bankS3_3 467796, 85, 3, 1, 385289, 15⟩
private theorem cov_a3_15_s3 : Cover (Triangular req_a3_15_s3) 2641 2487 [2487, 2490, 2499, 2524, 2596, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 467796).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 467796).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s3 [2487, 2490, 2499, 2524, 2596, 2641] (bankS3_3_ok 467796) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s3; decide +kernel) cov_a3_15_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s4 : Request := ⟨bankS3_4 932819, 170, 3, 1, 385289, 15⟩
private theorem cov_a3_15_s4 : Cover (Triangular req_a3_15_s4) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 932819).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 932819).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s4 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_4_ok 932819) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s4; decide +kernel) cov_a3_15_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_15_s5 : Request := ⟨bankS3_5 1469955, 260, 3, 1, 385289, 15⟩
private theorem cov_a3_15_s5 : Cover (Triangular req_a3_15_s5) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_15_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1469955).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1469955).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s5 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_5_ok 1469955) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_15_s5; decide +kernel) cov_a3_15_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_15 : List (P1_7.Bank × ℕ) := [(bankS3_0 45810, 0), (bankS3_1 90691, 10), (bankS3_2 213257, 35), (bankS3_3 467796, 85), (bankS3_4 932819, 170), (bankS3_5 1469955, 260)]
theorem avoids_a3_15 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 15 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_15, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_15, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_15_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_15_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_16_s0 : Request := ⟨bankS3_0 42347, 0, 3, 1, 385289, 16⟩
private theorem cov_a3_16_s0 : Cover (Triangular req_a3_16_s0) 2641 2487 [2488, 2494, 2513, 2570, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 42347).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 42347).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s0 [2488, 2494, 2513, 2570, 2641] (bankS3_0_ok 42347) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s0; decide +kernel) cov_a3_16_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s1 : Request := ⟨bankS3_1 83895, 10, 3, 1, 385289, 16⟩
private theorem cov_a3_16_s1 : Cover (Triangular req_a3_16_s1) 2641 2487 [2488, 2494, 2512, 2564, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 83895).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 83895).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s1 [2488, 2494, 2512, 2564, 2641] (bankS3_1_ok 83895) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s1; decide +kernel) cov_a3_16_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s2 : Request := ⟨bankS3_2 196508, 35, 3, 1, 385289, 16⟩
private theorem cov_a3_16_s2 : Cover (Triangular req_a3_16_s2) 2641 2487 [2488, 2494, 2511, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 196508).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 196508).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s2 [2488, 2494, 2511, 2560, 2641] (bankS3_2_ok 196508) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s2; decide +kernel) cov_a3_16_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s3 : Request := ⟨bankS3_3 430170, 85, 3, 1, 385289, 16⟩
private theorem cov_a3_16_s3 : Cover (Triangular req_a3_16_s3) 2641 2487 [2488, 2493, 2508, 2550, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 430170).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 430170).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s3 [2488, 2493, 2508, 2550, 2641] (bankS3_3_ok 430170) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s3; decide +kernel) cov_a3_16_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s4 : Request := ⟨bankS3_4 855831, 170, 3, 1, 385289, 16⟩
private theorem cov_a3_16_s4 : Cover (Triangular req_a3_16_s4) 2641 2487 [2487, 2490, 2499, 2524, 2595, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 855831).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 855831).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s4 [2487, 2490, 2499, 2524, 2595, 2641] (bankS3_4_ok 855831) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s4; decide +kernel) cov_a3_16_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_16_s5 : Request := ⟨bankS3_5 1345991, 260, 3, 1, 385289, 16⟩
private theorem cov_a3_16_s5 : Cover (Triangular req_a3_16_s5) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_16_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1345991).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1345991).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_16_s5 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_5_ok 1345991) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_16_s5; decide +kernel) cov_a3_16_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_16 : List (P1_7.Bank × ℕ) := [(bankS3_0 42347, 0), (bankS3_1 83895, 10), (bankS3_2 196508, 35), (bankS3_3 430170, 85), (bankS3_4 855831, 170), (bankS3_5 1345991, 260)]
theorem avoids_a3_16 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 16 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_16, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_16, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_16_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_16_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_18_s0 : Request := ⟨bankS3_0 35043, 0, 3, 1, 385289, 18⟩
private theorem cov_a3_18_s0 : Cover (Triangular req_a3_18_s0) 2641 2487 [2489, 2498, 2525, 2606, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 35043).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 35043).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s0 [2489, 2498, 2525, 2606, 2641] (bankS3_0_ok 35043) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s0; decide +kernel) cov_a3_18_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s1 : Request := ⟨bankS3_1 69615, 10, 3, 1, 385289, 18⟩
private theorem cov_a3_18_s1 : Cover (Triangular req_a3_18_s1) 2641 2487 [2489, 2497, 2521, 2591, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 69615).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 69615).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s1 [2489, 2497, 2521, 2591, 2641] (bankS3_1_ok 69615) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s1; decide +kernel) cov_a3_18_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s2 : Request := ⟨bankS3_2 162036, 35, 3, 1, 385289, 18⟩
private theorem cov_a3_18_s2 : Cover (Triangular req_a3_18_s2) 2641 2487 [2488, 2494, 2511, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 162036).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 162036).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s2 [2488, 2494, 2511, 2560, 2641] (bankS3_2_ok 162036) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s2; decide +kernel) cov_a3_18_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s3 : Request := ⟨bankS3_3 353665, 85, 3, 1, 385289, 18⟩
private theorem cov_a3_18_s3 : Cover (Triangular req_a3_18_s3) 2641 2487 [2488, 2493, 2508, 2550, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 353665).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 353665).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s3 [2488, 2493, 2508, 2550, 2641] (bankS3_3_ok 353665) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s3; decide +kernel) cov_a3_18_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s4 : Request := ⟨bankS3_4 701368, 170, 3, 1, 385289, 18⟩
private theorem cov_a3_18_s4 : Cover (Triangular req_a3_18_s4) 2641 2487 [2487, 2490, 2499, 2524, 2595, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 701368).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 701368).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s4 [2487, 2490, 2499, 2524, 2595, 2641] (bankS3_4_ok 701368) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s4; decide +kernel) cov_a3_18_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_18_s5 : Request := ⟨bankS3_5 1100240, 260, 3, 1, 385289, 18⟩
private theorem cov_a3_18_s5 : Cover (Triangular req_a3_18_s5) 2641 2487 [2487, 2490, 2498, 2521, 2586, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_18_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1100240).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1100240).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s5 [2487, 2490, 2498, 2521, 2586, 2641] (bankS3_5_ok 1100240) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_18_s5; decide +kernel) cov_a3_18_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_18 : List (P1_7.Bank × ℕ) := [(bankS3_0 35043, 0), (bankS3_1 69615, 10), (bankS3_2 162036, 35), (bankS3_3 353665, 85), (bankS3_4 701368, 170), (bankS3_5 1100240, 260)]
theorem avoids_a3_18 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 18 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_18, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_18, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_18_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_18_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_20_s0 : Request := ⟨bankS3_0 27890, 0, 3, 1, 385289, 20⟩
private theorem cov_a3_20_s0 : Cover (Triangular req_a3_20_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 27890).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 27890).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 27890) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s0; decide +kernel) cov_a3_20_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s1 : Request := ⟨bankS3_1 55671, 10, 3, 1, 385289, 20⟩
private theorem cov_a3_20_s1 : Cover (Triangular req_a3_20_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 55671).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 55671).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 55671) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s1; decide +kernel) cov_a3_20_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s2 : Request := ⟨bankS3_2 128219, 35, 3, 1, 385289, 20⟩
private theorem cov_a3_20_s2 : Cover (Triangular req_a3_20_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 128219).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 128219).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 128219) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s2; decide +kernel) cov_a3_20_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s3 : Request := ⟨bankS3_3 279115, 85, 3, 1, 385289, 20⟩
private theorem cov_a3_20_s3 : Cover (Triangular req_a3_20_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 279115).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 279115).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 279115) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s3; decide +kernel) cov_a3_20_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s4 : Request := ⟨bankS3_4 551604, 170, 3, 1, 385289, 20⟩
private theorem cov_a3_20_s4 : Cover (Triangular req_a3_20_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 551604).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 551604).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 551604) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s4; decide +kernel) cov_a3_20_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_20_s5 : Request := ⟨bankS3_5 862368, 260, 3, 1, 385289, 20⟩
private theorem cov_a3_20_s5 : Cover (Triangular req_a3_20_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_20_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 862368).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 862368).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_20_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 862368) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_20_s5; decide +kernel) cov_a3_20_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_20 : List (P1_7.Bank × ℕ) := [(bankS3_0 27890, 0), (bankS3_1 55671, 10), (bankS3_2 128219, 35), (bankS3_3 279115, 85), (bankS3_4 551604, 170), (bankS3_5 862368, 260)]
theorem avoids_a3_20 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 20 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_20, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_20, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_20_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_20_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a3_26_s0 : Request := ⟨bankS3_0 14326, 0, 3, 1, 385289, 26⟩
private theorem cov_a3_26_s0 : Cover (Triangular req_a3_26_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 14326).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 14326).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 14326) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s0; decide +kernel) cov_a3_26_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s1 : Request := ⟨bankS3_1 29213, 10, 3, 1, 385289, 26⟩
private theorem cov_a3_26_s1 : Cover (Triangular req_a3_26_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 29213).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 29213).shape 179623 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 29213) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s1; decide +kernel) cov_a3_26_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s2 : Request := ⟨bankS3_2 63107, 35, 3, 1, 385289, 26⟩
private theorem cov_a3_26_s2 : Cover (Triangular req_a3_26_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 63107).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 63107).shape 179623 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 63107) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s2; decide +kernel) cov_a3_26_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s3 : Request := ⟨bankS3_3 132219, 85, 3, 1, 385289, 26⟩
private theorem cov_a3_26_s3 : Cover (Triangular req_a3_26_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 132219).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 132219).shape 179623 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 132219) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s3; decide +kernel) cov_a3_26_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s4 : Request := ⟨bankS3_4 250228, 170, 3, 1, 385289, 26⟩
private theorem cov_a3_26_s4 : Cover (Triangular req_a3_26_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 250228).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 250228).shape 179623 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 250228) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s4; decide +kernel) cov_a3_26_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a3_26_s5 : Request := ⟨bankS3_5 376875, 260, 3, 1, 385289, 26⟩
private theorem cov_a3_26_s5 : Cover (Triangular req_a3_26_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a3_26_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 376875).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 376875).shape 179623 h 260 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_26_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 376875) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a3_26_s5; decide +kernel) cov_a3_26_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a3_26 : List (P1_7.Bank × ℕ) := [(bankS3_0 14326, 0), (bankS3_1 29213, 10), (bankS3_2 63107, 35), (bankS3_3 132219, 85), (bankS3_4 250228, 170), (bankS3_5 376875, 260)]
theorem avoids_a3_26 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 3 ≤ jetDegree G) (hwt : 385289 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 26 ≤ seedDegree G) :
    ∀ st ∈ stages_a3_26, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a3_26, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a3_26_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a3_26_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a4_1_s0 : Request := ⟨bankS3_0 33963, 0, 4, 1, 513719, 1⟩
private theorem cov_a4_1_s0 : Cover (Triangular req_a4_1_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 33963).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 33963).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 33963) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s0; decide +kernel) cov_a4_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s1 : Request := ⟨bankS3_1 87972, 20, 4, 1, 513719, 1⟩
private theorem cov_a4_1_s1 : Cover (Triangular req_a4_1_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 87972).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 87972).shape 179623 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 87972) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s1; decide +kernel) cov_a4_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s2 : Request := ⟨bankS3_2 202800, 60, 4, 1, 513719, 1⟩
private theorem cov_a4_1_s2 : Cover (Triangular req_a4_1_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 202800).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 202800).shape 179623 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 202800) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s2; decide +kernel) cov_a4_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s3 : Request := ⟨bankS3_3 458898, 145, 4, 1, 513719, 1⟩
private theorem cov_a4_1_s3 : Cover (Triangular req_a4_1_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 458898).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 458898).shape 179623 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 458898) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s3; decide +kernel) cov_a4_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s4 : Request := ⟨bankS3_4 757675, 250, 4, 1, 513719, 1⟩
private theorem cov_a4_1_s4 : Cover (Triangular req_a4_1_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 757675).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 757675).shape 179623 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 757675) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s4; decide +kernel) cov_a4_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_1_s5 : Request := ⟨bankS3_5 1076569, 360, 4, 1, 513719, 1⟩
private theorem cov_a4_1_s5 : Cover (Triangular req_a4_1_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_1_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 1076569).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 1076569).shape 179623 h 360 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 1076569) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_1_s5; decide +kernel) cov_a4_1_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a4_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 33963, 0), (bankS3_1 87972, 20), (bankS3_2 202800, 60), (bankS3_3 458898, 145), (bankS3_4 757675, 250), (bankS3_5 1076569, 360)]
theorem avoids_a4_1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) :
    ∀ st ∈ stages_a4_1, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a4_1, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a4_1_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_1_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a4_12_s0 : Request := ⟨bankS3_0 22098, 0, 4, 1, 513719, 12⟩
private theorem cov_a4_12_s0 : Cover (Triangular req_a4_12_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 22098).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 22098).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 22098) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s0; decide +kernel) cov_a4_12_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s1 : Request := ⟨bankS3_1 57000, 20, 4, 1, 513719, 12⟩
private theorem cov_a4_12_s1 : Cover (Triangular req_a4_12_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 57000).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 57000).shape 179623 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 57000) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s1; decide +kernel) cov_a4_12_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s2 : Request := ⟨bankS3_2 131027, 60, 4, 1, 513719, 12⟩
private theorem cov_a4_12_s2 : Cover (Triangular req_a4_12_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 131027).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 131027).shape 179623 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 131027) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s2; decide +kernel) cov_a4_12_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s3 : Request := ⟨bankS3_3 295924, 145, 4, 1, 513719, 12⟩
private theorem cov_a4_12_s3 : Cover (Triangular req_a4_12_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 295924).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 295924).shape 179623 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 295924) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s3; decide +kernel) cov_a4_12_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s4 : Request := ⟨bankS3_4 489319, 250, 4, 1, 513719, 12⟩
private theorem cov_a4_12_s4 : Cover (Triangular req_a4_12_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 489319).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 489319).shape 179623 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 489319) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s4; decide +kernel) cov_a4_12_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a4_12_s5 : Request := ⟨bankS3_5 695480, 360, 4, 1, 513719, 12⟩
private theorem cov_a4_12_s5 : Cover (Triangular req_a4_12_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a4_12_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 695480).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 695480).shape 179623 h 360 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_12_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 695480) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a4_12_s5; decide +kernel) cov_a4_12_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a4_12 : List (P1_7.Bank × ℕ) := [(bankS3_0 22098, 0), (bankS3_1 57000, 20), (bankS3_2 131027, 60), (bankS3_3 295924, 145), (bankS3_4 489319, 250), (bankS3_5 695480, 360)]
theorem avoids_a4_12 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 4 ≤ jetDegree G) (hwt : 513719 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 12 ≤ seedDegree G) :
    ∀ st ∈ stages_a4_12, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a4_12, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a4_12_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a4_12_s5 lo hi Crt word M irr sl us ha hwt hs
private def req_a5_1_s0 : Request := ⟨bankS3_0 20529, 0, 5, 1, 642149, 1⟩
private theorem cov_a5_1_s0 : Cover (Triangular req_a5_1_s0) 2641 2487 [2487, 2490, 2499, 2526, 2607, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s0 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642149 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_0 20529).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 20529).shape 179623 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s0 [2487, 2490, 2499, 2526, 2607, 2641] (bankS3_0_ok 20529) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s0; decide +kernel) cov_a5_1_s0 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s1 : Request := ⟨bankS3_1 48501, 20, 5, 1, 642149, 1⟩
private theorem cov_a5_1_s1 : Cover (Triangular req_a5_1_s1) 2641 2487 [2487, 2489, 2495, 2513, 2565, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642149 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_1 48501).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 48501).shape 179623 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s1 [2487, 2489, 2495, 2513, 2565, 2641] (bankS3_1_ok 48501) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s1; decide +kernel) cov_a5_1_s1 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s2 : Request := ⟨bankS3_2 108805, 65, 5, 1, 642149, 1⟩
private theorem cov_a5_1_s2 : Cover (Triangular req_a5_1_s2) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s2 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642149 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_2 108805).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 108805).shape 179623 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s2 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_2_ok 108805) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s2; decide +kernel) cov_a5_1_s2 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s3 : Request := ⟨bankS3_3 242556, 165, 5, 1, 642149, 1⟩
private theorem cov_a5_1_s3 : Cover (Triangular req_a5_1_s3) 2641 2487 [2487, 2489, 2495, 2512, 2561, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s3 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642149 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_3 242556).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 242556).shape 179623 h 165 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s3 [2487, 2489, 2495, 2512, 2561, 2641] (bankS3_3_ok 242556) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s3; decide +kernel) cov_a5_1_s3 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s4 : Request := ⟨bankS3_4 431439, 300, 5, 1, 642149, 1⟩
private theorem cov_a5_1_s4 : Cover (Triangular req_a5_1_s4) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s4 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642149 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_4 431439).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 431439).shape 179623 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s4 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_4_ok 431439) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s4; decide +kernel) cov_a5_1_s4 lo hi Crt word M irr (by omega) us ha hwt hs
private def req_a5_1_s5 : Request := ⟨bankS3_5 604799, 420, 5, 1, 642149, 1⟩
private theorem cov_a5_1_s5 : Cover (Triangular req_a5_1_s5) 2641 2487 [2487, 2489, 2495, 2512, 2560, 2641] := Opt6972FastCover.triangleCover (by decide +kernel)
theorem avoids_a5_1_s5 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G) (ha : 5 ≤ jetDegree G) (hwt : 642149 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) : ∃ Q ∈ evaluated Crt word (bankS3_5 604799).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 604799).shape 179623 h 420 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s5 [2487, 2489, 2495, 2512, 2560, 2641] (bankS3_5_ok 604799) rfl (by decide) (by decide) (by decide) (by unfold Lower6960.HelperSource.WidthGuard req_a5_1_s5; decide +kernel) cov_a5_1_s5 lo hi Crt word M irr (by omega) us ha hwt hs
def stages_a5_1 : List (P1_7.Bank × ℕ) := [(bankS3_0 20529, 0), (bankS3_1 48501, 20), (bankS3_2 108805, 65), (bankS3_3 242556, 165), (bankS3_4 431439, 300), (bankS3_5 604799, 420)]
theorem avoids_a5_1 {h : ℕ} (lo : 2487 ≤ h) (hi : h ≤ 2641) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : G.natDegree = 1) (us : UsesSeed G)
    (ha : 5 ≤ jetDegree G) (hwt : 642149 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw) (hs : 1 ≤ seedDegree G) :
    ∀ st ∈ stages_a5_1, ∃ Q ∈ evaluated Crt word st.1.shape (Lower6960.HelperSource.cutoffCount st.1.shape 179623 h st.2 - 1), ¬ G ∣ Q := by
  intro st hst
  simp only [stages_a5_1, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_a5_1_s0 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s1 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s2 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s3 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s4 lo hi Crt word M irr sl us ha hwt hs
  · exact avoids_a5_1_s5 lo hi Crt word M irr sl us ha hwt hs

end
end Koala6978.Band2429.RescueSrc
