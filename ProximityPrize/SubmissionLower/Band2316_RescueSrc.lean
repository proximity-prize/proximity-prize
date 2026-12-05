import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band2316_HelperForbid
import ProximityPrize.SubmissionLower.Band2316_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6972.Band2316.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6972.Band2316.HelperForbid (avoiding_of_tri_cover)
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

/-- Heavy non-affine prime predicate (`a = 2 s ≥ 25 | a = 3 s ≥ 16 | a = 4 s ≥ 10 | a = 5 s ≥ 8 | a = 6 s ≥ 5 | a ≥ 7 s ≥ 1`). -/
def IsHeavy (G : Jet) : Prop :=
  (2 ≤ jetDegree G ∧ 25 ≤ seedDegree G) ∨
  (3 ≤ jetDegree G ∧ 16 ≤ seedDegree G) ∨
  (4 ≤ jetDegree G ∧ 10 ≤ seedDegree G) ∨
  (5 ≤ jetDegree G ∧ 8 ≤ seedDegree G) ∨
  (6 ≤ jetDegree G ∧ 5 ≤ seedDegree G) ∨
  (7 ≤ jetDegree G ∧ 1 ≤ seedDegree G)

abbrev bankS2_0 (u : ℕ) : P1_7.Bank := ⟨⟨1600, 2223, 499, u⟩, 126442995712000, 690727003671⟩
theorem bankS2_0_ok (u : ℕ) : P3_7_1.BankOK (bankS2_0 u) :=
  bank_ok 1600 2223 499 u 126442995712000 690727003671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_1 (u : ℕ) : P1_7.Bank := ⟨⟨3600, 5002, 1123, u⟩, 1438175192416256, 17671869262490⟩
theorem bankS2_1_ok (u : ℕ) : P3_7_1.BankOK (bankS2_1 u) :=
  bank_ok 3600 5002 1123 u 1438175192416256 17671869262490 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000, 6947, 1560, u⟩, 3852256296304640, 65730411504809⟩
theorem bankS2_2_ok (u : ℕ) : P3_7_1.BankOK (bankS2_2 u) :=
  bank_ok 5000 6947 1560 u 3852256296304640 65730411504809 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13895, 3120, u⟩, 30803662922055680, 1051303191830487⟩
theorem bankS2_3_ok (u : ℕ) : P3_7_1.BankOK (bankS2_3 u) :=
  bank_ok 10000 13895 3120 u 30803662922055680 1051303191830487 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_4 (u : ℕ) : P1_7.Bank := ⟨⟨15000, 20842, 4680, u⟩, 103946178653061120, 5320752741464819⟩
theorem bankS2_4_ok (u : ℕ) : P3_7_1.BankOK (bankS2_4 u) :=
  bank_ok 15000 20842 4680 u 103946178653061120 5320752741464819 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS2_5 (u : ℕ) : P1_7.Bank := ⟨⟨22000, 30569, 6864, u⟩, 327913853482434560, 24619394807396392⟩
theorem bankS2_5_ok (u : ℕ) : P3_7_1.BankOK (bankS2_5 u) :=
  bank_ok 22000 30569 6864 u 327913853482434560 24619394807396392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_0 (u : ℕ) : P1_7.Bank := ⟨⟨1200, 1669, 366, u⟩, 52501327642624, 215795999824⟩
theorem bankS3_0_ok (u : ℕ) : P3_7_1.BankOK (bankS3_0 u) :=
  bank_ok 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_1 (u : ℕ) : P1_7.Bank := ⟨⟨2500, 3476, 762, u⟩, 473522575769600, 4048449491374⟩
theorem bankS3_1_ok (u : ℕ) : P3_7_1.BankOK (bankS3_1 u) :=
  bank_ok 2500 3476 762 u 473522575769600 4048449491374 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000, 6952, 1525, u⟩, 3786485471641600, 64730258959759⟩
theorem bankS3_2_ok (u : ℕ) : P3_7_1.BankOK (bankS3_2 u) :=
  bank_ok 5000 6952 1525 u 3786485471641600 64730258959759 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000, 13905, 3050, u⟩, 30277552943923200, 1035300083288116⟩
theorem bankS3_3_ok (u : ℕ) : P3_7_1.BankOK (bankS3_3 u) :=
  bank_ok 10000 13905 3050 u 30277552943923200 1035300083288116 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_4 (u : ℕ) : P1_7.Bank := ⟨⟨18000, 25029, 5490, u⟩, 176541548665896960, 10865255917025424⟩
theorem bankS3_4_ok (u : ℕ) : P3_7_1.BankOK (bankS3_4 u) :=
  bank_ok 18000 25029 5490 u 176541548665896960 10865255917025424 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_5 (u : ℕ) : P1_7.Bank := ⟨⟨26000, 36153, 7930, u⟩, 532003293522821120, 47293188339362755⟩
theorem bankS3_5_ok (u : ℕ) : P3_7_1.BankOK (bankS3_5 u) :=
  bank_ok 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_a2_31_s0 : Request := ⟨bankS2_0 15100, 0, 2, 1, 299051, 31⟩
theorem av_a2_31_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299051 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_0 15100).shape (Lower6960.HelperSource.cutoffCount (bankS2_0 15100).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s0 [2350] (bankS2_0_ok 15100) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_31_s1 : Request := ⟨bankS2_1 32259, 10, 2, 1, 299051, 31⟩
theorem av_a2_31_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299051 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_1 32259).shape (Lower6960.HelperSource.cutoffCount (bankS2_1 32259).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s1 [2350] (bankS2_1_ok 32259) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_31_s2 : Request := ⟨bankS2_2 48773, 25, 2, 1, 299051, 31⟩
theorem av_a2_31_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299051 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_2 48773).shape (Lower6960.HelperSource.cutoffCount (bankS2_2 48773).shape 179711 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s2 [2350] (bankS2_2_ok 48773) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_31_s3 : Request := ⟨bankS2_3 100756, 65, 2, 1, 299051, 31⟩
theorem av_a2_31_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299051 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_3 100756).shape (Lower6960.HelperSource.cutoffCount (bankS2_3 100756).shape 179711 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s3 [2350] (bankS2_3_ok 100756) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_31_s4 : Request := ⟨bankS2_4 157255, 110, 2, 1, 299051, 31⟩
theorem av_a2_31_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299051 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_4 157255).shape (Lower6960.HelperSource.cutoffCount (bankS2_4 157255).shape 179711 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s4 [2350] (bankS2_4_ok 157255) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a2_31_s5 : Request := ⟨bankS2_5 239438, 175, 2, 1, 299051, 31⟩
theorem av_a2_31_s5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299051 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_5 239438).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 239438).shape 179711 h 175 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a2_31_s5 [2350] (bankS2_5_ok 239438) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s0 : Request := ⟨bankS3_0 104631, 0, 3, 1, 386162, 1⟩
theorem av_a3_1_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 104631).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 104631).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s0 [2322, 2344, 2350] (bankS3_0_ok 104631) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s1 : Request := ⟨bankS3_1 198072, 10, 3, 1, 386162, 1⟩
theorem av_a3_1_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 198072).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 198072).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s1 [2322, 2342, 2350] (bankS3_1_ok 198072) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s2 : Request := ⟨bankS3_2 456905, 35, 3, 1, 386162, 1⟩
theorem av_a3_1_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 456905).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 456905).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s2 [2321, 2338, 2350] (bankS3_2_ok 456905) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s3 : Request := ⟨bankS3_3 988596, 85, 3, 1, 386162, 1⟩
theorem av_a3_1_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 988596).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 988596).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s3 [2321, 2338, 2350] (bankS3_3_ok 988596) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_1_s4 : Request := ⟨bankS3_4 1589160, 150, 3, 1, 386162, 1⟩
theorem av_a3_1_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1589160).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1589160).shape 179711 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_1_s4 [2321, 2338, 2350] (bankS3_4_ok 1589160) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s0 : Request := ⟨bankS3_0 83446, 0, 3, 1, 386162, 6⟩
theorem av_a3_6_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 83446).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 83446).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s0 [2322, 2344, 2350] (bankS3_0_ok 83446) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s1 : Request := ⟨bankS3_1 158067, 10, 3, 1, 386162, 6⟩
theorem av_a3_6_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 158067).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 158067).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s1 [2322, 2342, 2350] (bankS3_1_ok 158067) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s2 : Request := ⟨bankS3_2 364496, 35, 3, 1, 386162, 6⟩
theorem av_a3_6_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 364496).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 364496).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s2 [2321, 2338, 2350] (bankS3_2_ok 364496) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s3 : Request := ⟨bankS3_3 788661, 85, 3, 1, 386162, 6⟩
theorem av_a3_6_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 788661).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 788661).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s3 [2321, 2338, 2350] (bankS3_3_ok 788661) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_6_s4 : Request := ⟨bankS3_4 1557297, 170, 3, 1, 386162, 6⟩
theorem av_a3_6_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1557297).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1557297).shape 179711 h 170 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_6_s4 [2321, 2338, 2350] (bankS3_4_ok 1557297) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s0 : Request := ⟨bankS3_0 70898, 0, 3, 1, 386162, 9⟩
theorem av_a3_9_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 70898).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 70898).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s0 [2322, 2344, 2350] (bankS3_0_ok 70898) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s1 : Request := ⟨bankS3_1 134402, 10, 3, 1, 386162, 9⟩
theorem av_a3_9_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 134402).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 134402).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s1 [2322, 2342, 2350] (bankS3_1_ok 134402) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s2 : Request := ⟨bankS3_2 309728, 35, 3, 1, 386162, 9⟩
theorem av_a3_9_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 309728).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 309728).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s2 [2321, 2338, 2350] (bankS3_2_ok 309728) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s3 : Request := ⟨bankS3_3 738999, 90, 3, 1, 386162, 9⟩
theorem av_a3_9_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 738999).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 738999).shape 179711 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s3 [2321, 2338, 2350] (bankS3_3_ok 738999) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_9_s4 : Request := ⟨bankS3_4 1595079, 185, 3, 1, 386162, 9⟩
theorem av_a3_9_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1595079).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1595079).shape 179711 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_9_s4 [2321, 2338, 2350] (bankS3_4_ok 1595079) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s0 : Request := ⟨bankS3_0 58565, 0, 3, 1, 386162, 12⟩
theorem av_a3_12_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 58565).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 58565).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s0 [2322, 2344, 2350] (bankS3_0_ok 58565) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s1 : Request := ⟨bankS3_1 111181, 10, 3, 1, 386162, 12⟩
theorem av_a3_12_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 111181).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 111181).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s1 [2322, 2342, 2350] (bankS3_1_ok 111181) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s2 : Request := ⟨bankS3_2 255854, 35, 3, 1, 386162, 12⟩
theorem av_a3_12_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 255854).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 255854).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s2 [2321, 2338, 2350] (bankS3_2_ok 255854) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s3 : Request := ⟨bankS3_3 609710, 90, 3, 1, 386162, 12⟩
theorem av_a3_12_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 609710).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 609710).shape 179711 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s3 [2321, 2338, 2350] (bankS3_3_ok 609710) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_12_s4 : Request := ⟨bankS3_4 1314495, 185, 3, 1, 386162, 12⟩
theorem av_a3_12_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 12 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1314495).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1314495).shape 179711 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_12_s4 [2321, 2338, 2350] (bankS3_4_ok 1314495) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s0 : Request := ⟨bankS3_0 50537, 0, 3, 1, 386162, 15⟩
theorem av_a3_15_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 50537).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 50537).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s0 [2331, 2350] (bankS3_0_ok 50537) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s1 : Request := ⟨bankS3_1 96097, 10, 3, 1, 386162, 15⟩
theorem av_a3_15_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 96097).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 96097).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s1 [2331, 2350] (bankS3_1_ok 96097) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s2 : Request := ⟨bankS3_2 220741, 35, 3, 1, 386162, 15⟩
theorem av_a3_15_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 220741).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 220741).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s2 [2329, 2350] (bankS3_2_ok 220741) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s3 : Request := ⟨bankS3_3 525141, 90, 3, 1, 386162, 15⟩
theorem av_a3_15_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 525141).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 525141).shape 179711 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s3 [2328, 2350] (bankS3_3_ok 525141) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_15_s4 : Request := ⟨bankS3_4 1130394, 185, 3, 1, 386162, 15⟩
theorem av_a3_15_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 1130394).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 1130394).shape 179711 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_15_s4 [2326, 2350] (bankS3_4_ok 1130394) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s0 : Request := ⟨bankS3_0 38994, 0, 3, 1, 386162, 18⟩
theorem av_a3_18_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 38994).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 38994).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s0 [2334, 2350] (bankS3_0_ok 38994) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s1 : Request := ⟨bankS3_1 74483, 10, 3, 1, 386162, 18⟩
theorem av_a3_18_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 74483).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 74483).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s1 [2333, 2350] (bankS3_1_ok 74483) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s2 : Request := ⟨bankS3_2 170157, 35, 3, 1, 386162, 18⟩
theorem av_a3_18_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 170157).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 170157).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s2 [2331, 2350] (bankS3_2_ok 170157) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s3 : Request := ⟨bankS3_3 402573, 90, 3, 1, 386162, 18⟩
theorem av_a3_18_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 402573).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 402573).shape 179711 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s3 [2329, 2350] (bankS3_3_ok 402573) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_18_s4 : Request := ⟨bankS3_4 862153, 185, 3, 1, 386162, 18⟩
theorem av_a3_18_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 18 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 862153).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 862153).shape 179711 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_18_s4 [2328, 2350] (bankS3_4_ok 862153) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s0 : Request := ⟨bankS3_0 35351, 0, 3, 1, 386162, 22⟩
theorem av_a3_22_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 35351).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 35351).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s0 [2350] (bankS3_0_ok 35351) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s1 : Request := ⟨bankS3_1 67688, 10, 3, 1, 386162, 22⟩
theorem av_a3_22_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 67688).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 67688).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s1 [2350] (bankS3_1_ok 67688) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s2 : Request := ⟨bankS3_2 154155, 35, 3, 1, 386162, 22⟩
theorem av_a3_22_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 154155).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 154155).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s2 [2350] (bankS3_2_ok 154155) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s3 : Request := ⟨bankS3_3 363520, 90, 3, 1, 386162, 22⟩
theorem av_a3_22_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 363520).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 363520).shape 179711 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s3 [2350] (bankS3_3_ok 363520) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_22_s4 : Request := ⟨bankS3_4 776130, 185, 3, 1, 386162, 22⟩
theorem av_a3_22_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 22 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 776130).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 776130).shape 179711 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_22_s4 [2350] (bankS3_4_ok 776130) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_25_s0 : Request := ⟨bankS3_0 28544, 0, 3, 1, 386162, 25⟩
theorem av_a3_25_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 28544).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 28544).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_25_s0 [2350] (bankS3_0_ok 28544) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_25_s1 : Request := ⟨bankS3_1 55035, 10, 3, 1, 386162, 25⟩
theorem av_a3_25_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 55035).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 55035).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_25_s1 [2350] (bankS3_1_ok 55035) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_25_s2 : Request := ⟨bankS3_2 124174, 35, 3, 1, 386162, 25⟩
theorem av_a3_25_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 124174).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 124174).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_25_s2 [2350] (bankS3_2_ok 124174) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_25_s3 : Request := ⟨bankS3_3 289796, 90, 3, 1, 386162, 25⟩
theorem av_a3_25_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 289796).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 289796).shape 179711 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_25_s3 [2350] (bankS3_3_ok 289796) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_25_s4 : Request := ⟨bankS3_4 612590, 185, 3, 1, 386162, 25⟩
theorem av_a3_25_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 612590).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 612590).shape 179711 h 185 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_25_s4 [2350] (bankS3_4_ok 612590) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_35_s0 : Request := ⟨bankS3_0 22634, 0, 3, 1, 386162, 35⟩
theorem av_a3_35_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 22634).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 22634).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_35_s0 [2350] (bankS3_0_ok 22634) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_35_s1 : Request := ⟨bankS3_1 44098, 10, 3, 1, 386162, 35⟩
theorem av_a3_35_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 44098).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 44098).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_35_s1 [2350] (bankS3_1_ok 44098) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_35_s2 : Request := ⟨bankS3_2 136347, 45, 3, 1, 386162, 35⟩
theorem av_a3_35_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 136347).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 136347).shape 179711 h 45 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_35_s2 [2350] (bankS3_2_ok 136347) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_35_s3 : Request := ⟨bankS3_3 496775, 120, 3, 1, 386162, 35⟩
theorem av_a3_35_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 496775).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 496775).shape 179711 h 120 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_35_s3 [2350] (bankS3_3_ok 496775) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_35_s4 : Request := ⟨bankS3_4 802052, 220, 3, 1, 386162, 35⟩
theorem av_a3_35_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 802052).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 802052).shape 179711 h 220 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_35_s4 [2350] (bankS3_4_ok 802052) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a3_35_s5 : Request := ⟨bankS3_5 866840, 300, 3, 1, 386162, 35⟩
theorem av_a3_35_s5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386162 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 866840).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 866840).shape 179711 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a3_35_s5 [2350] (bankS3_5_ok 866840) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s0 : Request := ⟨bankS3_0 34237, 0, 4, 1, 514883, 1⟩
theorem av_a4_1_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 34237).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 34237).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s0 [2322, 2344, 2350] (bankS3_0_ok 34237) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s1 : Request := ⟨bankS3_1 87358, 20, 4, 1, 514883, 1⟩
theorem av_a4_1_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 87358).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 87358).shape 179711 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s1 [2322, 2342, 2350] (bankS3_1_ok 87358) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s2 : Request := ⟨bankS3_2 199342, 60, 4, 1, 514883, 1⟩
theorem av_a4_1_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 199342).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 199342).shape 179711 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s2 [2321, 2338, 2350] (bankS3_2_ok 199342) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s3 : Request := ⟨bankS3_3 447149, 145, 4, 1, 514883, 1⟩
theorem av_a4_1_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 447149).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 447149).shape 179711 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s3 [2321, 2338, 2350] (bankS3_3_ok 447149) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_1_s4 : Request := ⟨bankS3_4 737768, 250, 4, 1, 514883, 1⟩
theorem av_a4_1_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 737768).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 737768).shape 179711 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_1_s4 [2321, 2338, 2350] (bankS3_4_ok 737768) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s0 : Request := ⟨bankS3_0 24352, 0, 4, 1, 514883, 10⟩
theorem av_a4_10_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 24352).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 24352).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s0 [2323, 2347, 2350] (bankS3_0_ok 24352) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s1 : Request := ⟨bankS3_1 62002, 20, 4, 1, 514883, 10⟩
theorem av_a4_10_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 62002).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 62002).shape 179711 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s1 [2322, 2342, 2350] (bankS3_1_ok 62002) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s2 : Request := ⟨bankS3_2 141261, 60, 4, 1, 514883, 10⟩
theorem av_a4_10_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 141261).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 141261).shape 179711 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s2 [2321, 2338, 2350] (bankS3_2_ok 141261) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s3 : Request := ⟨bankS3_3 316566, 145, 4, 1, 514883, 10⟩
theorem av_a4_10_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 316566).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 316566).shape 179711 h 145 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s3 [2321, 2338, 2350] (bankS3_3_ok 316566) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s4 : Request := ⟨bankS3_4 584883, 275, 4, 1, 514883, 10⟩
theorem av_a4_10_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 584883).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 584883).shape 179711 h 275 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s4 [2321, 2338, 2350] (bankS3_4_ok 584883) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a4_10_s5 : Request := ⟨bankS3_5 788006, 380, 4, 1, 514883, 10⟩
theorem av_a4_10_s5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514883 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 788006).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 788006).shape 179711 h 380 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a4_10_s5 [2321, 2338, 2350] (bankS3_5_ok 788006) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s0 : Request := ⟨bankS3_0 20627, 0, 5, 1, 643604, 1⟩
theorem av_a5_1_s0 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 20627).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 20627).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s0 [2323, 2347, 2350] (bankS3_0_ok 20627) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s1 : Request := ⟨bankS3_1 48312, 20, 5, 1, 643604, 1⟩
theorem av_a5_1_s1 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 48312).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 48312).shape 179711 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s1 [2322, 2342, 2350] (bankS3_1_ok 48312) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s2 : Request := ⟨bankS3_2 107799, 65, 5, 1, 643604, 1⟩
theorem av_a5_1_s2 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 107799).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 107799).shape 179711 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s2 [2321, 2338, 2350] (bankS3_2_ok 107799) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s3 : Request := ⟨bankS3_3 239229, 165, 5, 1, 643604, 1⟩
theorem av_a5_1_s3 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 239229).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 239229).shape 179711 h 165 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s3 [2321, 2338, 2350] (bankS3_3_ok 239229) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s4 : Request := ⟨bankS3_4 424900, 300, 5, 1, 643604, 1⟩
theorem av_a5_1_s4 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 424900).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 424900).shape 179711 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s4 [2321, 2338, 2350] (bankS3_4_ok 424900) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

private def req_a5_1_s5 : Request := ⟨bankS3_5 595547, 420, 5, 1, 643604, 1⟩
theorem av_a5_1_s5 {h : ℕ} (lo : 2316 ≤ h) (hi : h ≤ 2350) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643604 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 1 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 595547).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 595547).shape 179711 h 420 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_a5_1_s5 [2321, 2338, 2350] (bankS3_5_ok 595547) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel) (_root_.Opt6972FastCover.triangleCover (by decide +kernel))
    lo hi Crt word M irr sl us hd hw hs

end
end Koala6972.Band2316.RescueSrc
