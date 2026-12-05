import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Band2283_HelperForbid2
import ProximityPrize.SubmissionLower.Band2283_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6972.Band2283.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6972.Band2283.Helper5 (helperBank helperCutoff helperReserve helperU bankAt)
open Koala6972.Band2283.HelperForbid (avoiding_of_tri_cover)
open Koala6972.Band2283.HelperForbid2 (IsHeavy IsDeep)
open Koala6972.Band2283.PairBanks (bankP5 bankP5_ok)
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

abbrev bankS2_0 (u : ℕ) : P1_7.Bank := ⟨⟨1600,2223,499,u⟩,126442995712000,690727003671⟩
theorem bankS2_0_ok (u : ℕ) : P3_7_1.BankOK (bankS2_0 u) :=
  bank_ok 1600 2223 499 u 126442995712000 690727003671 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_1 (u : ℕ) : P1_7.Bank := ⟨⟨3600,5002,1123,u⟩,1438175192416256,17671869262490⟩
theorem bankS2_1_ok (u : ℕ) : P3_7_1.BankOK (bankS2_1 u) :=
  bank_ok 3600 5002 1123 u 1438175192416256 17671869262490 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000,6947,1560,u⟩,3852256296304640,65730411504809⟩
theorem bankS2_2_ok (u : ℕ) : P3_7_1.BankOK (bankS2_2 u) :=
  bank_ok 5000 6947 1560 u 3852256296304640 65730411504809 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000,13895,3120,u⟩,30803662922055680,1051303191830487⟩
theorem bankS2_3_ok (u : ℕ) : P3_7_1.BankOK (bankS2_3 u) :=
  bank_ok 10000 13895 3120 u 30803662922055680 1051303191830487 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_4 (u : ℕ) : P1_7.Bank := ⟨⟨15000,20842,4680,u⟩,103946178653061120,5320752741464819⟩
theorem bankS2_4_ok (u : ℕ) : P3_7_1.BankOK (bankS2_4 u) :=
  bank_ok 15000 20842 4680 u 103946178653061120 5320752741464819 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS2_5 (u : ℕ) : P1_7.Bank := ⟨⟨22000,30569,6864,u⟩,327913853482434560,24619394807396392⟩
theorem bankS2_5_ok (u : ℕ) : P3_7_1.BankOK (bankS2_5 u) :=
  bank_ok 22000 30569 6864 u 327913853482434560 24619394807396392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_0 (u : ℕ) : P1_7.Bank := ⟨⟨1200,1669,366,u⟩,52501327642624,215795999824⟩
theorem bankS3_0_ok (u : ℕ) : P3_7_1.BankOK (bankS3_0 u) :=
  bank_ok 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_1 (u : ℕ) : P1_7.Bank := ⟨⟨2500,3476,762,u⟩,473522575769600,4048449491374⟩
theorem bankS3_1_ok (u : ℕ) : P3_7_1.BankOK (bankS3_1 u) :=
  bank_ok 2500 3476 762 u 473522575769600 4048449491374 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_2 (u : ℕ) : P1_7.Bank := ⟨⟨5000,6952,1525,u⟩,3786485471641600,64730258959759⟩
theorem bankS3_2_ok (u : ℕ) : P3_7_1.BankOK (bankS3_2 u) :=
  bank_ok 5000 6952 1525 u 3786485471641600 64730258959759 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_3 (u : ℕ) : P1_7.Bank := ⟨⟨10000,13905,3050,u⟩,30277552943923200,1035300083288116⟩
theorem bankS3_3_ok (u : ℕ) : P3_7_1.BankOK (bankS3_3 u) :=
  bank_ok 10000 13905 3050 u 30277552943923200 1035300083288116 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_4 (u : ℕ) : P1_7.Bank := ⟨⟨18000,25029,5490,u⟩,176541548665896960,10865255917025424⟩
theorem bankS3_4_ok (u : ℕ) : P3_7_1.BankOK (bankS3_4 u) :=
  bank_ok 18000 25029 5490 u 176541548665896960 10865255917025424 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankS3_5 (u : ℕ) : P1_7.Bank := ⟨⟨26000,36153,7930,u⟩,532003293522821120,47293188339362755⟩
theorem bankS3_5_ok (u : ℕ) : P3_7_1.BankOK (bankS3_5 u) :=
  bank_ok 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_av_S2_0_s31 : Request := ⟨bankS2_0 17000, 0, 2, 1, 300330, 31⟩
theorem av_S2_0_s31 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300330 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_0 17000).shape (Lower6960.HelperSource.cutoffCount (bankS2_0 17000).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_0_s31 [2297, 2315] (bankS2_0_ok 17000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_1_s31 : Request := ⟨bankS2_1 34000, 10, 2, 1, 300330, 31⟩
theorem av_S2_1_s31 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300330 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_1 34000).shape (Lower6960.HelperSource.cutoffCount (bankS2_1 34000).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_1_s31 [2287, 2302, 2315] (bankS2_1_ok 34000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_2_s31 : Request := ⟨bankS2_2 52000, 25, 2, 1, 300330, 31⟩
theorem av_S2_2_s31 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300330 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_2 52000).shape (Lower6960.HelperSource.cutoffCount (bankS2_2 52000).shape 179711 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_2_s31 [2285, 2293, 2315] (bankS2_2_ok 52000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_3_s31 : Request := ⟨bankS2_3 113000, 65, 2, 1, 300330, 31⟩
theorem av_S2_3_s31 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300330 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_3 113000).shape (Lower6960.HelperSource.cutoffCount (bankS2_3 113000).shape 179711 h 65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_3_s31 [2290, 2313, 2315] (bankS2_3_ok 113000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_4_s31 : Request := ⟨bankS2_4 171000, 110, 2, 1, 300330, 31⟩
theorem av_S2_4_s31 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300330 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_4 171000).shape (Lower6960.HelperSource.cutoffCount (bankS2_4 171000).shape 179711 h 110 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_4_s31 [2283, 2286, 2294, 2315] (bankS2_4_ok 171000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_5_s31 : Request := ⟨bankS2_5 285000, 180, 2, 1, 304709, 31⟩
theorem av_S2_5_s31 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 304709 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_5 285000).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 285000).shape 179711 h 180 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_5_s31 [2287, 2301, 2315] (bankS2_5_ok 285000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_5_s36 : Request := ⟨bankS2_5 255000, 300, 2, 1, 303359, 36⟩
theorem av_S2_5_s36 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303359 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 36 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_5 255000).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 255000).shape 179711 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_5_s36 [2289, 2309, 2315] (bankS2_5_ok 255000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_5_s42 : Request := ⟨bankS2_5 255000, 440, 2, 1, 301514, 42⟩
theorem av_S2_5_s42 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 301514 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 42 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_5 255000).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 255000).shape 179711 h 440 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_5_s42 [2291, 2315] (bankS2_5_ok 255000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_5_s49 : Request := ⟨bankS2_5 255000, 440, 2, 1, 300330, 49⟩
theorem av_S2_5_s49 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300330 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_5 255000).shape (Lower6960.HelperSource.cutoffCount (bankS2_5 255000).shape 179711 h 440 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_5_s49 [2315] (bankS2_5_ok 255000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a3_s24 : Request := ⟨bankS3_0 30000, 0, 3, 1, 386267, 24⟩
theorem av_S3_0_a3_s24 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 30000).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 30000).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a3_s24 [2283, 2286, 2296, 2315] (bankS3_0_ok 30000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a3_s24 : Request := ⟨bankS3_1 55000, 10, 3, 1, 386267, 24⟩
theorem av_S3_1_a3_s24 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 55000).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 55000).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a3_s24 [2284, 2290, 2307, 2315] (bankS3_1_ok 55000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a3_s24 : Request := ⟨bankS3_2 133000, 35, 3, 1, 386267, 24⟩
theorem av_S3_2_a3_s24 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 133000).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 133000).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a3_s24 [2283, 2286, 2294, 2315] (bankS3_2_ok 133000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a3_s24 : Request := ⟨bankS3_3 303000, 85, 3, 1, 386267, 24⟩
theorem av_S3_3_a3_s24 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 303000).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 303000).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a3_s24 [2283, 2286, 2294, 2315] (bankS3_3_ok 303000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a3_s24 : Request := ⟨bankS3_4 455000, 150, 3, 1, 386267, 24⟩
theorem av_S3_4_a3_s24 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 455000).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 455000).shape 179711 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a3_s24 [2283, 2286, 2294, 2315] (bankS3_4_ok 455000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s24 : Request := ⟨bankS3_5 695000, 225, 3, 1, 386267, 24⟩
theorem av_S3_5_a3_s24 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 695000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 695000).shape 179711 h 225 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s24 [2284, 2290, 2307, 2315] (bankS3_5_ok 695000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a3_s26 : Request := ⟨bankS3_0 22000, 0, 3, 1, 386267, 26⟩
theorem av_S3_0_a3_s26 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 22000).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 22000).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a3_s26 [2288, 2306, 2315] (bankS3_0_ok 22000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a3_s26 : Request := ⟨bankS3_1 41000, 10, 3, 1, 386267, 26⟩
theorem av_S3_1_a3_s26 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 41000).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 41000).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a3_s26 [2286, 2298, 2315] (bankS3_1_ok 41000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a3_s26 : Request := ⟨bankS3_2 93000, 35, 3, 1, 386267, 26⟩
theorem av_S3_2_a3_s26 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 93000).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 93000).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a3_s26 [2284, 2290, 2307, 2315] (bankS3_2_ok 93000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a3_s26 : Request := ⟨bankS3_3 202000, 85, 3, 1, 386267, 26⟩
theorem av_S3_3_a3_s26 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 202000).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 202000).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a3_s26 [2283, 2286, 2295, 2315] (bankS3_3_ok 202000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a3_s26 : Request := ⟨bankS3_4 320000, 150, 3, 1, 386267, 26⟩
theorem av_S3_4_a3_s26 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 320000).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 320000).shape 179711 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a3_s26 [2283, 2286, 2295, 2315] (bankS3_4_ok 320000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s26 : Request := ⟨bankS3_5 600000, 250, 3, 1, 386267, 26⟩
theorem av_S3_5_a3_s26 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 600000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 600000).shape 179711 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s26 [2284, 2290, 2307, 2315] (bankS3_5_ok 600000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a3_s29 : Request := ⟨bankS3_0 22000, 0, 3, 1, 386267, 29⟩
theorem av_S3_0_a3_s29 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 22000).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 22000).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a3_s29 [2315] (bankS3_0_ok 22000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a3_s29 : Request := ⟨bankS3_1 41000, 10, 3, 1, 386267, 29⟩
theorem av_S3_1_a3_s29 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 41000).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 41000).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a3_s29 [2315] (bankS3_1_ok 41000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a3_s29 : Request := ⟨bankS3_2 93000, 35, 3, 1, 386267, 29⟩
theorem av_S3_2_a3_s29 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 93000).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 93000).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a3_s29 [2315] (bankS3_2_ok 93000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a3_s29 : Request := ⟨bankS3_3 202000, 85, 3, 1, 386267, 29⟩
theorem av_S3_3_a3_s29 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 202000).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 202000).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a3_s29 [2315] (bankS3_3_ok 202000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a3_s29 : Request := ⟨bankS3_4 320000, 150, 3, 1, 386267, 29⟩
theorem av_S3_4_a3_s29 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 320000).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 320000).shape 179711 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a3_s29 [2315] (bankS3_4_ok 320000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s29 : Request := ⟨bankS3_5 510000, 300, 3, 1, 386267, 29⟩
theorem av_S3_5_a3_s29 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 510000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 510000).shape 179711 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s29 [2285, 2294, 2315] (bankS3_5_ok 510000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a4_s16 : Request := ⟨bankS3_0 22500, 0, 4, 1, 515023, 16⟩
theorem av_S3_0_a4_s16 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 22500).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 22500).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a4_s16 [2287, 2303, 2315] (bankS3_0_ok 22500) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a4_s16 : Request := ⟨bankS3_1 45000, 10, 4, 1, 515023, 16⟩
theorem av_S3_1_a4_s16 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 45000).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 45000).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a4_s16 [2286, 2298, 2315] (bankS3_1_ok 45000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a4_s16 : Request := ⟨bankS3_2 95000, 35, 4, 1, 515023, 16⟩
theorem av_S3_2_a4_s16 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 95000).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 95000).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a4_s16 [2286, 2298, 2315] (bankS3_2_ok 95000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a4_s16 : Request := ⟨bankS3_3 195000, 85, 4, 1, 515023, 16⟩
theorem av_S3_3_a4_s16 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 195000).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 195000).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a4_s16 [2285, 2294, 2315] (bankS3_3_ok 195000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a4_s16 : Request := ⟨bankS3_4 335000, 150, 4, 1, 515023, 16⟩
theorem av_S3_4_a4_s16 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 335000).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 335000).shape 179711 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a4_s16 [2284, 2289, 2304, 2315] (bankS3_4_ok 335000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a4_s16 : Request := ⟨bankS3_5 995000, 425, 4, 1, 515023, 16⟩
theorem av_S3_5_a4_s16 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 995000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 995000).shape 179711 h 425 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a4_s16 [2287, 2301, 2315] (bankS3_5_ok 995000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a4_s20 : Request := ⟨bankS3_0 22500, 0, 4, 1, 515023, 20⟩
theorem av_S3_0_a4_s20 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 22500).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 22500).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a4_s20 [2315] (bankS3_0_ok 22500) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a4_s20 : Request := ⟨bankS3_1 45000, 10, 4, 1, 515023, 20⟩
theorem av_S3_1_a4_s20 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 45000).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 45000).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a4_s20 [2315] (bankS3_1_ok 45000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a4_s20 : Request := ⟨bankS3_2 95000, 35, 4, 1, 515023, 20⟩
theorem av_S3_2_a4_s20 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 95000).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 95000).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a4_s20 [2315] (bankS3_2_ok 95000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a4_s20 : Request := ⟨bankS3_3 195000, 85, 4, 1, 515023, 20⟩
theorem av_S3_3_a4_s20 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 195000).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 195000).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a4_s20 [2315] (bankS3_3_ok 195000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a4_s20 : Request := ⟨bankS3_4 335000, 150, 4, 1, 515023, 20⟩
theorem av_S3_4_a4_s20 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 335000).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 335000).shape 179711 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a4_s20 [2315] (bankS3_4_ok 335000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a4_s20 : Request := ⟨bankS3_5 855000, 450, 4, 1, 515023, 20⟩
theorem av_S3_5_a4_s20 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 855000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 855000).shape 179711 h 450 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a4_s20 [2283, 2286, 2295, 2315] (bankS3_5_ok 855000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a5_s13 : Request := ⟨bankS3_0 16500, 0, 5, 1, 643779, 13⟩
theorem av_S3_0_a5_s13 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 16500).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 16500).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a5_s13 [2288, 2306, 2315] (bankS3_0_ok 16500) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a5_s13 : Request := ⟨bankS3_1 33500, 10, 5, 1, 643779, 13⟩
theorem av_S3_1_a5_s13 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 33500).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 33500).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a5_s13 [2285, 2294, 2315] (bankS3_1_ok 33500) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a5_s13 : Request := ⟨bankS3_2 69000, 35, 5, 1, 643779, 13⟩
theorem av_S3_2_a5_s13 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 69000).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 69000).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a5_s13 [2284, 2290, 2308, 2315] (bankS3_2_ok 69000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a5_s13 : Request := ⟨bankS3_3 140000, 85, 5, 1, 643779, 13⟩
theorem av_S3_3_a5_s13 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 140000).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 140000).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a5_s13 [2283, 2286, 2295, 2315] (bankS3_3_ok 140000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a5_s13 : Request := ⟨bankS3_4 246000, 150, 5, 1, 643779, 13⟩
theorem av_S3_4_a5_s13 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 246000).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 246000).shape 179711 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a5_s13 [2283, 2286, 2294, 2315] (bankS3_4_ok 246000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a5_s13 : Request := ⟨bankS3_5 810000, 625, 5, 1, 643779, 13⟩
theorem av_S3_5_a5_s13 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 810000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 810000).shape 179711 h 625 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a5_s13 [2286, 2298, 2315] (bankS3_5_ok 810000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a6_s9 : Request := ⟨bankS3_0 14000, 0, 6, 1, 772535, 9⟩
theorem av_S3_0_a6_s9 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772535 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 14000).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 14000).shape 179711 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a6_s9 [2283, 2286, 2295, 2315] (bankS3_0_ok 14000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a6_s9 : Request := ⟨bankS3_1 30500, 10, 6, 1, 772535, 9⟩
theorem av_S3_1_a6_s9 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772535 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_1 30500).shape (Lower6960.HelperSource.cutoffCount (bankS3_1 30500).shape 179711 h 10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a6_s9 [2315] (bankS3_1_ok 30500) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a6_s9 : Request := ⟨bankS3_2 59500, 35, 6, 1, 772535, 9⟩
theorem av_S3_2_a6_s9 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772535 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_2 59500).shape (Lower6960.HelperSource.cutoffCount (bankS3_2 59500).shape 179711 h 35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a6_s9 [2291, 2315] (bankS3_2_ok 59500) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a6_s9 : Request := ⟨bankS3_3 119000, 85, 6, 1, 772535, 9⟩
theorem av_S3_3_a6_s9 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772535 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_3 119000).shape (Lower6960.HelperSource.cutoffCount (bankS3_3 119000).shape 179711 h 85 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a6_s9 [2283, 2286, 2295, 2315] (bankS3_3_ok 119000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a6_s9 : Request := ⟨bankS3_4 211000, 150, 6, 1, 772535, 9⟩
theorem av_S3_4_a6_s9 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772535 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_4 211000).shape (Lower6960.HelperSource.cutoffCount (bankS3_4 211000).shape 179711 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a6_s9 [2284, 2290, 2307, 2315] (bankS3_4_ok 211000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a6_s9 : Request := ⟨bankS3_5 855000, 875, 6, 1, 772535, 9⟩
theorem av_S3_5_a6_s9 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772535 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 855000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 855000).shape 179711 h 875 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a6_s9 [2284, 2290, 2307, 2315] (bankS3_5_ok 855000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

abbrev bankS2_6 (u : ℕ) : P1_7.Bank := ⟨⟨42000,58359,13104,u⟩,2281369779799326720,326984917745178020⟩
theorem bankS2_6_ok (u : ℕ) : P3_7_1.BankOK (bankS2_6 u) :=
  bank_ok 42000 58359 13104 u 2281369779799326720 326984917745178020 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankM16 (u : ℕ) : P1_7.Bank := ⟨⟨16000,22224,4800,u⟩,122443144573747200,6673277099202948⟩
theorem bankM16_ok (u : ℕ) : P3_7_1.BankOK (bankM16 u) :=
  bank_ok 16000 22224 4800 u 122443144573747200 6673277099202948 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_av_S2_6_s31 : Request := ⟨bankS2_6 465000, 300, 2, 1, 304709, 31⟩
theorem av_S2_6_s31 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 304709 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_6 465000).shape (Lower6960.HelperSource.cutoffCount (bankS2_6 465000).shape 179711 h 300 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_6_s31 [2293, 2315] (bankS2_6_ok 465000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_6_s36 : Request := ⟨bankS2_6 382000, 450, 2, 1, 303359, 36⟩
theorem av_S2_6_s36 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303359 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 36 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_6 382000).shape (Lower6960.HelperSource.cutoffCount (bankS2_6 382000).shape 179711 h 450 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_6_s36 [2297, 2315] (bankS2_6_ok 382000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_6_s42 : Request := ⟨bankS2_6 350000, 625, 2, 1, 301514, 42⟩
theorem av_S2_6_s42 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 301514 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 42 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_6 350000).shape (Lower6960.HelperSource.cutoffCount (bankS2_6 350000).shape 179711 h 625 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_6_s42 [2300, 2315] (bankS2_6_ok 350000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_6_s49 : Request := ⟨bankS2_6 335000, 800, 2, 1, 300330, 49⟩
theorem av_S2_6_s49 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300330 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS2_6 335000).shape (Lower6960.HelperSource.cutoffCount (bankS2_6 335000).shape 179711 h 800 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_6_s49 [2305, 2315] (bankS2_6_ok 335000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_M16_a4_s39 : Request := ⟨bankM16 245000, 380, 4, 1, 515023, 39⟩
theorem av_M16_a4_s39 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 39 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankM16 245000).shape (Lower6960.HelperSource.cutoffCount (bankM16 245000).shape 179711 h 380 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_M16_a4_s39 [2288, 2306, 2315] (bankM16_ok 245000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a4_s37 : Request := ⟨bankP5 137000, 220, 4, 1, 515023, 37⟩
theorem av_P5_a4_s37 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 37 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankP5 137000).shape (Lower6960.HelperSource.cutoffCount (bankP5 137000).shape 179711 h 220 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a4_s37 [2299, 2315] (bankP5_ok 137000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a4_s38 : Request := ⟨bankP5 125000, 220, 4, 1, 515023, 38⟩
theorem av_P5_a4_s38 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 38 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankP5 125000).shape (Lower6960.HelperSource.cutoffCount (bankP5 125000).shape 179711 h 220 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a4_s38 [2299, 2315] (bankP5_ok 125000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a4_s44 : Request := ⟨bankP5 107000, 250, 4, 1, 515023, 44⟩
theorem av_P5_a4_s44 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankP5 107000).shape (Lower6960.HelperSource.cutoffCount (bankP5 107000).shape 179711 h 250 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a4_s44 [2299, 2315] (bankP5_ok 107000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s35 : Request := ⟨bankS3_5 430000, 380, 3, 1, 386267, 35⟩
theorem av_S3_5_a3_s35 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 430000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 430000).shape 179711 h 380 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s35 [2315] (bankS3_5_ok 430000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s40 : Request := ⟨bankS3_5 370000, 450, 3, 1, 386267, 40⟩
theorem av_S3_5_a3_s40 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 40 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 370000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 370000).shape 179711 h 450 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s40 [2315] (bankS3_5_ok 370000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a4_s26 : Request := ⟨bankS3_5 445000, 400, 4, 1, 515023, 26⟩
theorem av_S3_5_a4_s26 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 445000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 445000).shape 179711 h 400 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a4_s26 [2290, 2314, 2315] (bankS3_5_ok 445000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a4_s34 : Request := ⟨bankS3_5 350000, 500, 4, 1, 515023, 34⟩
theorem av_S3_5_a4_s34 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515023 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 34 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 350000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 350000).shape 179711 h 500 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a4_s34 [2300, 2315] (bankS3_5_ok 350000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a5_s9 : Request := ⟨bankS3_5 550000, 225, 5, 1, 643779, 9⟩
theorem av_S3_5_a5_s9 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 550000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 550000).shape 179711 h 225 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a5_s9 [2315] (bankS3_5_ok 550000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a6_s7 : Request := ⟨bankS3_5 550000, 225, 6, 1, 772535, 7⟩
theorem av_S3_5_a6_s7 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772535 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 7 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 550000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 550000).shape 179711 h 225 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a6_s7 [2315] (bankS3_5_ok 550000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a7_s6 : Request := ⟨bankS3_5 550000, 225, 7, 1, 901291, 6⟩
theorem av_S3_5_a7_s6 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 7 ≤ jetDegree G) (hw : 901291 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 550000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 550000).shape 179711 h 225 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a7_s6 [2315] (bankS3_5_ok 550000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s43 : Request := ⟨bankS3_5 310000, 575, 3, 1, 386267, 43⟩
theorem av_S3_5_a3_s43 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 310000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 310000).shape 179711 h 575 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s43 [2299, 2315] (bankS3_5_ok 310000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s45 : Request := ⟨bankS3_5 290000, 600, 3, 1, 386267, 45⟩
theorem av_S3_5_a3_s45 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386267 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 45 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 290000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 290000).shape 179711 h 600 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s45 [2299, 2315] (bankS3_5_ok 290000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a5_s25 : Request := ⟨bankP5 330000, 280, 5, 1, 643779, 25⟩
theorem av_P5_a5_s25 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankP5 330000).shape (Lower6960.HelperSource.cutoffCount (bankP5 330000).shape 179711 h 280 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a5_s25 [2299, 2315] (bankP5_ok 330000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a5_s35 : Request := ⟨bankP5 170000, 280, 5, 1, 643779, 35⟩
theorem av_P5_a5_s35 {h : ℕ} (lo : 2283 ≤ h) (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643779 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankP5 170000).shape (Lower6960.HelperSource.cutoffCount (bankP5 170000).shape 179711 h 280 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a5_s35 [2299, 2315] (bankP5_ok 170000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

end
end Koala6972.Band2283.RescueSrc
