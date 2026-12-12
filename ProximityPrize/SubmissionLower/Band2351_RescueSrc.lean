import ProximityPrize.SubmissionLower.Band2351_ZOpt6972FastCover
import ProximityPrize.SubmissionLower.Band2351_HelperForbid2
import ProximityPrize.SubmissionLower.Band2351_PairBanks

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6976.Band2351.RescueSrc
open B2351
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open PhysicalWindow
open Koala6976.Band2351.HelperForbid (avoiding_of_tri_cover)
open Koala6976.Band2351.PairBanks (bankP5 bankP5_ok)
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

abbrev bankS2_0 (u : ℕ) : P1_7.Bank := ⟨⟨1800,2501,560,u⟩,179641112330240,1104028441597⟩
theorem bankS2_0_ok (u : ℕ) : P3_7_1.BankOK (bankS2_0 u) :=
  bank_ok 1800 2501 560 u 179641112330240 1104028441597 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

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

abbrev bankS2_6 (u : ℕ) : P1_7.Bank := ⟨⟨42000,58359,13104,u⟩,2281369779799326720,326984917745178020⟩
theorem bankS2_6_ok (u : ℕ) : P3_7_1.BankOK (bankS2_6 u) :=
  bank_ok 42000 58359 13104 u 2281369779799326720 326984917745178020 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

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

abbrev bankM16 (u : ℕ) : P1_7.Bank := ⟨⟨16000,22224,4800,u⟩,122443144573747200,6673277099202948⟩
theorem bankM16_ok (u : ℕ) : P3_7_1.BankOK (bankM16 u) :=
  bank_ok 16000 22224 4800 u 122443144573747200 6673277099202948 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_6 (u : ℕ) : P1_7.Bank := ⟨⟨42000,58401,12810,u⟩,2242394539474288640,322006037753020460⟩
theorem bankS3_6_ok (u : ℕ) : P3_7_1.BankOK (bankS3_6 u) :=
  bank_ok 42000 58401 12810 u 2242394539474288640 322006037753020460 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def soloBank_0 : P1_7.Bank := bankS2_0 19000
abbrev soloRes_0 : ℕ := 0
private def req_solo_0 : Request := ⟨soloBank_0, soloRes_0, 2, 1, 298785, 31⟩
theorem av_solo_0 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_0.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_0.shape 179662 h soloRes_0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_0 [2381, 2414, 2428] (bankS2_0_ok 19000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_1 : P1_7.Bank := bankS2_1 36000
abbrev soloRes_1 : ℕ := 10
private def req_solo_1 : Request := ⟨soloBank_1, soloRes_1, 2, 1, 298785, 31⟩
theorem av_solo_1 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_1.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_1.shape 179662 h soloRes_1 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_1 [2372, 2377, 2392, 2428] (bankS2_1_ok 36000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_2 : P1_7.Bank := bankS2_2 58000
abbrev soloRes_2 : ℕ := 25
private def req_solo_2 : Request := ⟨soloBank_2, soloRes_2, 2, 1, 298785, 31⟩
theorem av_solo_2 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_2.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_2.shape 179662 h soloRes_2 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_2 [2371, 2373, 2379, 2397, 2428] (bankS2_2_ok 58000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_3 : P1_7.Bank := bankS2_3 128000
abbrev soloRes_3 : ℕ := 65
private def req_solo_3 : Request := ⟨soloBank_3, soloRes_3, 2, 1, 298785, 31⟩
theorem av_solo_3 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_3.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_3.shape 179662 h soloRes_3 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_3 [2371, 2374, 2383, 2409, 2428] (bankS2_3_ok 128000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_4 : P1_7.Bank := bankS2_4 184000
abbrev soloRes_4 : ℕ := 100
private def req_solo_4 : Request := ⟨soloBank_4, soloRes_4, 2, 1, 298785, 31⟩
theorem av_solo_4 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_4.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_4.shape 179662 h soloRes_4 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_4 [2371, 2374, 2383, 2408, 2428] (bankS2_4_ok 184000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_5 : P1_7.Bank := bankS2_6 496000
abbrev soloRes_5 : ℕ := 300
private def req_solo_5 : Request := ⟨soloBank_5, soloRes_5, 2, 1, 304443, 31⟩
theorem av_solo_5 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 304443 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_5.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_5.shape 179662 h soloRes_5 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_5 [2371, 2374, 2382, 2405, 2428] (bankS2_6_ok 496000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_6 : P1_7.Bank := bankS2_6 387000
abbrev soloRes_6 : ℕ := 450
private def req_solo_6 : Request := ⟨soloBank_6, soloRes_6, 2, 1, 303093, 36⟩
theorem av_solo_6 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303093 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 36 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_6.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_6.shape 179662 h soloRes_6 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_6 [2371, 2374, 2383, 2409, 2428] (bankS2_6_ok 387000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_7 : P1_7.Bank := bankS2_6 351000
abbrev soloRes_7 : ℕ := 625
private def req_solo_7 : Request := ⟨soloBank_7, soloRes_7, 2, 1, 301248, 42⟩
theorem av_solo_7 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 301248 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 42 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_7.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_7.shape 179662 h soloRes_7 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_7 [2371, 2374, 2383, 2409, 2428] (bankS2_6_ok 351000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_8 : P1_7.Bank := bankS2_6 333000
abbrev soloRes_8 : ℕ := 800
private def req_solo_8 : Request := ⟨soloBank_8, soloRes_8, 2, 1, 298785, 49⟩
theorem av_solo_8 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 298785 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_8.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_8.shape 179662 h soloRes_8 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_8 [2371, 2374, 2383, 2409, 2428] (bankS2_6_ok 333000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_9 : P1_7.Bank := bankS3_0 38000
abbrev soloRes_9 : ℕ := 0
private def req_solo_9 : Request := ⟨soloBank_9, soloRes_9, 3, 1, 385928, 24⟩
theorem av_solo_9 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_9.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_9.shape 179662 h soloRes_9 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_9 [2372, 2378, 2397, 2428] (bankS3_0_ok 38000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_10 : P1_7.Bank := bankS3_1 67000
abbrev soloRes_10 : ℕ := 10
private def req_solo_10 : Request := ⟨soloBank_10, soloRes_10, 3, 1, 385928, 24⟩
theorem av_solo_10 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_10.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_10.shape 179662 h soloRes_10 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_10 [2371, 2374, 2383, 2410, 2428] (bankS3_1_ok 67000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_11 : P1_7.Bank := bankS3_2 187000
abbrev soloRes_11 : ℕ := 35
private def req_solo_11 : Request := ⟨soloBank_11, soloRes_11, 3, 1, 385928, 24⟩
theorem av_solo_11 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_11.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_11.shape 179662 h soloRes_11 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_11 [2371, 2374, 2382, 2406, 2428] (bankS3_2_ok 187000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_12 : P1_7.Bank := bankS3_3 489000
abbrev soloRes_12 : ℕ := 85
private def req_solo_12 : Request := ⟨soloBank_12, soloRes_12, 3, 1, 385928, 24⟩
theorem av_solo_12 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_12.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_12.shape 179662 h soloRes_12 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_12 [2371, 2373, 2379, 2397, 2428] (bankS3_3_ok 489000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_13 : P1_7.Bank := bankS3_4 627000
abbrev soloRes_13 : ℕ := 150
private def req_solo_13 : Request := ⟨soloBank_13, soloRes_13, 3, 1, 385928, 24⟩
theorem av_solo_13 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_13.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_13.shape 179662 h soloRes_13 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_13 [2371, 2373, 2379, 2397, 2428] (bankS3_4_ok 627000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_14 : P1_7.Bank := bankS3_5 965000
abbrev soloRes_14 : ℕ := 225
private def req_solo_14 : Request := ⟨soloBank_14, soloRes_14, 3, 1, 385928, 24⟩
theorem av_solo_14 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_14.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_14.shape 179662 h soloRes_14 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_14 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 965000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_15 : P1_7.Bank := bankS3_0 25000
abbrev soloRes_15 : ℕ := 0
private def req_solo_15 : Request := ⟨soloBank_15, soloRes_15, 3, 1, 385928, 26⟩
theorem av_solo_15 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_15.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_15.shape 179662 h soloRes_15 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_15 [2373, 2382, 2410, 2428] (bankS3_0_ok 25000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_16 : P1_7.Bank := bankS3_1 47000
abbrev soloRes_16 : ℕ := 10
private def req_solo_16 : Request := ⟨soloBank_16, soloRes_16, 3, 1, 385928, 26⟩
theorem av_solo_16 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_16.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_16.shape 179662 h soloRes_16 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_16 [2372, 2378, 2396, 2428] (bankS3_1_ok 47000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_17 : P1_7.Bank := bankS3_2 115000
abbrev soloRes_17 : ℕ := 35
private def req_solo_17 : Request := ⟨soloBank_17, soloRes_17, 3, 1, 385928, 26⟩
theorem av_solo_17 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_17.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_17.shape 179662 h soloRes_17 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_17 [2371, 2374, 2383, 2409, 2428] (bankS3_2_ok 115000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_18 : P1_7.Bank := bankS3_3 269000
abbrev soloRes_18 : ℕ := 85
private def req_solo_18 : Request := ⟨soloBank_18, soloRes_18, 3, 1, 385928, 26⟩
theorem av_solo_18 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_18.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_18.shape 179662 h soloRes_18 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_18 [2371, 2373, 2379, 2397, 2428] (bankS3_3_ok 269000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_19 : P1_7.Bank := bankS3_4 395000
abbrev soloRes_19 : ℕ := 150
private def req_solo_19 : Request := ⟨soloBank_19, soloRes_19, 3, 1, 385928, 26⟩
theorem av_solo_19 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_19.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_19.shape 179662 h soloRes_19 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_19 [2371, 2374, 2382, 2406, 2428] (bankS3_4_ok 395000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_20 : P1_7.Bank := bankS3_5 903000
abbrev soloRes_20 : ℕ := 250
private def req_solo_20 : Request := ⟨soloBank_20, soloRes_20, 3, 1, 385928, 26⟩
theorem av_solo_20 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_20.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_20.shape 179662 h soloRes_20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_20 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 903000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_21 : P1_7.Bank := bankS3_5 425000
abbrev soloRes_21 : ℕ := 260
private def req_solo_21 : Request := ⟨soloBank_21, soloRes_21, 3, 1, 385928, 29⟩
theorem av_solo_21 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_21.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_21.shape 179662 h soloRes_21 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_21 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 425000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_22 : P1_7.Bank := bankS3_5 322000
abbrev soloRes_22 : ℕ := 380
private def req_solo_22 : Request := ⟨soloBank_22, soloRes_22, 3, 1, 385928, 35⟩
theorem av_solo_22 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_22.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_22.shape 179662 h soloRes_22 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_22 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 322000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_23 : P1_7.Bank := bankS3_5 260000
abbrev soloRes_23 : ℕ := 450
private def req_solo_23 : Request := ⟨soloBank_23, soloRes_23, 3, 1, 385928, 40⟩
theorem av_solo_23 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 40 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_23.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_23.shape 179662 h soloRes_23 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_23 [2371, 2374, 2383, 2409, 2428] (bankS3_5_ok 260000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_24 : P1_7.Bank := bankS3_0 24000
abbrev soloRes_24 : ℕ := 0
private def req_solo_24 : Request := ⟨soloBank_24, soloRes_24, 4, 1, 514571, 16⟩
theorem av_solo_24 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_24.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_24.shape 179662 h soloRes_24 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_24 [2380, 2411, 2428] (bankS3_0_ok 24000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_25 : P1_7.Bank := bankS3_1 48000
abbrev soloRes_25 : ℕ := 10
private def req_solo_25 : Request := ⟨soloBank_25, soloRes_25, 4, 1, 514571, 16⟩
theorem av_solo_25 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_25.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_25.shape 179662 h soloRes_25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_25 [2376, 2394, 2428] (bankS3_1_ok 48000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_26 : P1_7.Bank := bankS3_2 100000
abbrev soloRes_26 : ℕ := 35
private def req_solo_26 : Request := ⟨soloBank_26, soloRes_26, 4, 1, 514571, 16⟩
theorem av_solo_26 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_26.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_26.shape 179662 h soloRes_26 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_26 [2371, 2374, 2383, 2409, 2428] (bankS3_2_ok 100000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_27 : P1_7.Bank := bankS3_3 207000
abbrev soloRes_27 : ℕ := 85
private def req_solo_27 : Request := ⟨soloBank_27, soloRes_27, 4, 1, 514571, 16⟩
theorem av_solo_27 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_27.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_27.shape 179662 h soloRes_27 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_27 [2371, 2374, 2383, 2409, 2428] (bankS3_3_ok 207000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_28 : P1_7.Bank := bankS3_4 357000
abbrev soloRes_28 : ℕ := 150
private def req_solo_28 : Request := ⟨soloBank_28, soloRes_28, 4, 1, 514571, 16⟩
theorem av_solo_28 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_28.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_28.shape 179662 h soloRes_28 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_28 [2371, 2374, 2383, 2409, 2428] (bankS3_4_ok 357000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_29 : P1_7.Bank := bankS3_5 1115000
abbrev soloRes_29 : ℕ := 425
private def req_solo_29 : Request := ⟨soloBank_29, soloRes_29, 4, 1, 514571, 16⟩
theorem av_solo_29 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_29.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_29.shape 179662 h soloRes_29 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_29 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 1115000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_30 : P1_7.Bank := bankS3_5 999000
abbrev soloRes_30 : ℕ := 450
private def req_solo_30 : Request := ⟨soloBank_30, soloRes_30, 4, 1, 514571, 20⟩
theorem av_solo_30 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_30.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_30.shape 179662 h soloRes_30 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_30 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 999000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_31 : P1_7.Bank := bankS3_5 471000
abbrev soloRes_31 : ℕ := 400
private def req_solo_31 : Request := ⟨soloBank_31, soloRes_31, 4, 1, 514571, 26⟩
theorem av_solo_31 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_31.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_31.shape 179662 h soloRes_31 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_31 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 471000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_32 : P1_7.Bank := bankS3_5 351000
abbrev soloRes_32 : ℕ := 500
private def req_solo_32 : Request := ⟨soloBank_32, soloRes_32, 4, 1, 514571, 34⟩
theorem av_solo_32 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 34 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_32.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_32.shape 179662 h soloRes_32 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_32 [2371, 2374, 2383, 2409, 2428] (bankS3_5_ok 351000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_33 : P1_7.Bank := bankP5 138000
abbrev soloRes_33 : ℕ := 220
private def req_solo_33 : Request := ⟨soloBank_33, soloRes_33, 4, 1, 514571, 37⟩
theorem av_solo_33 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 37 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_33.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_33.shape 179662 h soloRes_33 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_33 [2371, 2374, 2382, 2406, 2428] (bankP5_ok 138000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_34 : P1_7.Bank := bankP5 126000
abbrev soloRes_34 : ℕ := 220
private def req_solo_34 : Request := ⟨soloBank_34, soloRes_34, 4, 1, 514571, 38⟩
theorem av_solo_34 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 38 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_34.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_34.shape 179662 h soloRes_34 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_34 [2371, 2374, 2383, 2409, 2428] (bankP5_ok 126000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_35 : P1_7.Bank := bankM16 282000
abbrev soloRes_35 : ℕ := 380
private def req_solo_35 : Request := ⟨soloBank_35, soloRes_35, 4, 1, 514571, 39⟩
theorem av_solo_35 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 39 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_35.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_35.shape 179662 h soloRes_35 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_35 [2371, 2374, 2382, 2406, 2428] (bankM16_ok 282000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_36 : P1_7.Bank := bankP5 108000
abbrev soloRes_36 : ℕ := 250
private def req_solo_36 : Request := ⟨soloBank_36, soloRes_36, 4, 1, 514571, 44⟩
theorem av_solo_36 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_36.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_36.shape 179662 h soloRes_36 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_36 [2371, 2374, 2383, 2409, 2428] (bankP5_ok 108000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_37 : P1_7.Bank := bankS3_0 17000
abbrev soloRes_37 : ℕ := 0
private def req_solo_37 : Request := ⟨soloBank_37, soloRes_37, 5, 1, 643214, 13⟩
theorem av_solo_37 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_37.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_37.shape 179662 h soloRes_37 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_37 [2377, 2399, 2428] (bankS3_0_ok 17000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_38 : P1_7.Bank := bankS3_1 35000
abbrev soloRes_38 : ℕ := 10
private def req_solo_38 : Request := ⟨soloBank_38, soloRes_38, 5, 1, 643214, 13⟩
theorem av_solo_38 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_38.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_38.shape 179662 h soloRes_38 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_38 [2379, 2406, 2428] (bankS3_1_ok 35000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_39 : P1_7.Bank := bankS3_2 72000
abbrev soloRes_39 : ℕ := 35
private def req_solo_39 : Request := ⟨soloBank_39, soloRes_39, 5, 1, 643214, 13⟩
theorem av_solo_39 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_39.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_39.shape 179662 h soloRes_39 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_39 [2376, 2394, 2428] (bankS3_2_ok 72000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_40 : P1_7.Bank := bankS3_3 145000
abbrev soloRes_40 : ℕ := 85
private def req_solo_40 : Request := ⟨soloBank_40, soloRes_40, 5, 1, 643214, 13⟩
theorem av_solo_40 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_40.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_40.shape 179662 h soloRes_40 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_40 [2371, 2373, 2379, 2397, 2428] (bankS3_3_ok 145000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_41 : P1_7.Bank := bankS3_4 256000
abbrev soloRes_41 : ℕ := 150
private def req_solo_41 : Request := ⟨soloBank_41, soloRes_41, 5, 1, 643214, 13⟩
theorem av_solo_41 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_41.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_41.shape 179662 h soloRes_41 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_41 [2372, 2378, 2396, 2428] (bankS3_4_ok 256000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_42 : P1_7.Bank := bankS3_5 869000
abbrev soloRes_42 : ℕ := 625
private def req_solo_42 : Request := ⟨soloBank_42, soloRes_42, 5, 1, 643214, 13⟩
theorem av_solo_42 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_42.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_42.shape 179662 h soloRes_42 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_42 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 869000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_43 : P1_7.Bank := bankS3_5 420000
abbrev soloRes_43 : ℕ := 225
private def req_solo_43 : Request := ⟨soloBank_43, soloRes_43, 5, 1, 643214, 9⟩
theorem av_solo_43 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_43.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_43.shape 179662 h soloRes_43 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_43 [2371, 2374, 2383, 2409, 2428] (bankS3_5_ok 420000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_44 : P1_7.Bank := bankS3_0 15000
abbrev soloRes_44 : ℕ := 0
private def req_solo_44 : Request := ⟨soloBank_44, soloRes_44, 6, 1, 771857, 9⟩
theorem av_solo_44 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_44.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_44.shape 179662 h soloRes_44 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_44 [2407, 2428] (bankS3_0_ok 15000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_45 : P1_7.Bank := bankS3_1 30000
abbrev soloRes_45 : ℕ := 10
private def req_solo_45 : Request := ⟨soloBank_45, soloRes_45, 6, 1, 771857, 9⟩
theorem av_solo_45 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_45.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_45.shape 179662 h soloRes_45 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_45 [2385, 2428] (bankS3_1_ok 30000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_46 : P1_7.Bank := bankS3_2 61000
abbrev soloRes_46 : ℕ := 35
private def req_solo_46 : Request := ⟨soloBank_46, soloRes_46, 6, 1, 771857, 9⟩
theorem av_solo_46 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_46.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_46.shape 179662 h soloRes_46 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_46 [2379, 2406, 2428] (bankS3_2_ok 61000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_47 : P1_7.Bank := bankS3_3 123000
abbrev soloRes_47 : ℕ := 85
private def req_solo_47 : Request := ⟨soloBank_47, soloRes_47, 6, 1, 771857, 9⟩
theorem av_solo_47 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_47.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_47.shape 179662 h soloRes_47 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_47 [2376, 2394, 2428] (bankS3_3_ok 123000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_48 : P1_7.Bank := bankS3_4 217000
abbrev soloRes_48 : ℕ := 150
private def req_solo_48 : Request := ⟨soloBank_48, soloRes_48, 6, 1, 771857, 9⟩
theorem av_solo_48 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_48.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_48.shape 179662 h soloRes_48 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_48 [2373, 2382, 2409, 2428] (bankS3_4_ok 217000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_49 : P1_7.Bank := bankS3_5 918000
abbrev soloRes_49 : ℕ := 875
private def req_solo_49 : Request := ⟨soloBank_49, soloRes_49, 6, 1, 771857, 9⟩
theorem av_solo_49 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_49.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_49.shape 179662 h soloRes_49 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_49 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 918000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_50 : P1_7.Bank := bankS3_5 327000
abbrev soloRes_50 : ℕ := 225
private def req_solo_50 : Request := ⟨soloBank_50, soloRes_50, 6, 1, 771857, 7⟩
theorem av_solo_50 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 7 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_50.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_50.shape 179662 h soloRes_50 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_50 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 327000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_51 : P1_7.Bank := bankS3_5 275000
abbrev soloRes_51 : ℕ := 225
private def req_solo_51 : Request := ⟨soloBank_51, soloRes_51, 7, 1, 900500, 6⟩
theorem av_solo_51 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 7 ≤ jetDegree G) (hw : 900500 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_51.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_51.shape 179662 h soloRes_51 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_51 [2371, 2374, 2383, 2409, 2428] (bankS3_5_ok 275000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_52 : P1_7.Bank := bankS3_5 308000
abbrev soloRes_52 : ℕ := 575
private def req_solo_52 : Request := ⟨soloBank_52, soloRes_52, 3, 1, 385928, 43⟩
theorem av_solo_52 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_52.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_52.shape 179662 h soloRes_52 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_52 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 308000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_53 : P1_7.Bank := bankS3_5 284000
abbrev soloRes_53 : ℕ := 600
private def req_solo_53 : Request := ⟨soloBank_53, soloRes_53, 3, 1, 385928, 45⟩
theorem av_solo_53 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 45 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_53.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_53.shape 179662 h soloRes_53 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_53 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 284000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_54 : P1_7.Bank := bankP5 317000
abbrev soloRes_54 : ℕ := 280
private def req_solo_54 : Request := ⟨soloBank_54, soloRes_54, 5, 1, 643214, 25⟩
theorem av_solo_54 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_54.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_54.shape 179662 h soloRes_54 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_54 [2371, 2374, 2382, 2406, 2428] (bankP5_ok 317000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_55 : P1_7.Bank := bankP5 171000
abbrev soloRes_55 : ℕ := 280
private def req_solo_55 : Request := ⟨soloBank_55, soloRes_55, 5, 1, 643214, 35⟩
theorem av_solo_55 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_55.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_55.shape 179662 h soloRes_55 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_55 [2372, 2377, 2392, 2428] (bankP5_ok 171000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_56 : P1_7.Bank := bankS3_5 884000
abbrev soloRes_56 : ℕ := 175
private def req_solo_56 : Request := ⟨soloBank_56, soloRes_56, 3, 1, 385928, 21⟩
theorem av_solo_56 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 21 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_56.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_56.shape 179662 h soloRes_56 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_56 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 884000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_57 : P1_7.Bank := bankS3_5 759000
abbrev soloRes_57 : ℕ := 300
private def req_solo_57 : Request := ⟨soloBank_57, soloRes_57, 4, 1, 514571, 13⟩
theorem av_solo_57 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_57.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_57.shape 179662 h soloRes_57 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_57 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 759000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_58 : P1_7.Bank := bankS3_5 821000
abbrev soloRes_58 : ℕ := 350
private def req_solo_58 : Request := ⟨soloBank_58, soloRes_58, 4, 1, 514571, 15⟩
theorem av_solo_58 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_58.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_58.shape 179662 h soloRes_58 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_58 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 821000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_59 : P1_7.Bank := bankS3_5 544000
abbrev soloRes_59 : ℕ := 400
private def req_solo_59 : Request := ⟨soloBank_59, soloRes_59, 5, 1, 643214, 10⟩
theorem av_solo_59 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_59.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_59.shape 179662 h soloRes_59 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_59 [2371, 2374, 2383, 2409, 2428] (bankS3_5_ok 544000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_60 : P1_7.Bank := bankS3_5 631000
abbrev soloRes_60 : ℕ := 700
private def req_solo_60 : Request := ⟨soloBank_60, soloRes_60, 6, 1, 771857, 7⟩
theorem av_solo_60 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 771857 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 7 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_60.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_60.shape 179662 h soloRes_60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_60 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 631000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_61 : P1_7.Bank := bankS3_5 943000
abbrev soloRes_61 : ℕ := 110
private def req_solo_61 : Request := ⟨soloBank_61, soloRes_61, 3, 1, 385928, 16⟩
theorem av_solo_61 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_61.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_61.shape 179662 h soloRes_61 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_61 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 943000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_62 : P1_7.Bank := bankS3_4 416000
abbrev soloRes_62 : ℕ := 150
private def req_solo_62 : Request := ⟨soloBank_62, soloRes_62, 4, 1, 514571, 13⟩
theorem av_solo_62 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_62.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_62.shape 179662 h soloRes_62 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_62 [2371, 2374, 2383, 2409, 2428] (bankS3_4_ok 416000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_63 : P1_7.Bank := bankS3_6 792000
abbrev soloRes_63 : ℕ := 450
private def req_solo_63 : Request := ⟨soloBank_63, soloRes_63, 3, 1, 385928, 29⟩
theorem av_solo_63 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_63.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_63.shape 179662 h soloRes_63 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_63 [2371, 2373, 2379, 2397, 2428] (bankS3_6_ok 792000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_64 : P1_7.Bank := bankS3_6 1299000
abbrev soloRes_64 : ℕ := 450
private def req_solo_64 : Request := ⟨soloBank_64, soloRes_64, 4, 1, 514571, 10⟩
theorem av_solo_64 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 10 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_64.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_64.shape 179662 h soloRes_64 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_64 [2371, 2373, 2379, 2397, 2428] (bankS3_6_ok 1299000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_65 : P1_7.Bank := bankS3_6 1398000
abbrev soloRes_65 : ℕ := 550
private def req_solo_65 : Request := ⟨soloBank_65, soloRes_65, 4, 1, 514571, 13⟩
theorem av_solo_65 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_65.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_65.shape 179662 h soloRes_65 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_65 [2371, 2374, 2382, 2406, 2428] (bankS3_6_ok 1398000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_66 : P1_7.Bank := bankS3_6 1427000
abbrev soloRes_66 : ℕ := 600
private def req_solo_66 : Request := ⟨soloBank_66, soloRes_66, 4, 1, 514571, 15⟩
theorem av_solo_66 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 514571 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 15 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_66.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_66.shape 179662 h soloRes_66 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_66 [2371, 2373, 2379, 2397, 2428] (bankS3_6_ok 1427000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_67 : P1_7.Bank := bankS3_6 1292000
abbrev soloRes_67 : ℕ := 350
private def req_solo_67 : Request := ⟨soloBank_67, soloRes_67, 3, 1, 385928, 24⟩
theorem av_solo_67 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_67.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_67.shape 179662 h soloRes_67 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_67 [2371, 2373, 2379, 2397, 2428] (bankS3_6_ok 1292000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_68 : P1_7.Bank := bankS3_6 1259000
abbrev soloRes_68 : ℕ := 400
private def req_solo_68 : Request := ⟨soloBank_68, soloRes_68, 3, 1, 385928, 26⟩
theorem av_solo_68 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_68.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_68.shape 179662 h soloRes_68 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_68 [2371, 2373, 2379, 2397, 2428] (bankS3_6_ok 1259000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_69 : P1_7.Bank := bankM16 589000
abbrev soloRes_69 : ℕ := 450
private def req_solo_69 : Request := ⟨soloBank_69, soloRes_69, 5, 1, 643214, 25⟩
theorem av_solo_69 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643214 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_69.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_69.shape 179662 h soloRes_69 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_69 [2371, 2373, 2379, 2397, 2428] (bankM16_ok 589000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_70 : P1_7.Bank := bankM16 179000
abbrev soloRes_70 : ℕ := 350
private def req_solo_70 : Request := ⟨soloBank_70, soloRes_70, 3, 1, 385928, 45⟩
theorem av_solo_70 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 45 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_70.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_70.shape 179662 h soloRes_70 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_70 [2371, 2374, 2383, 2409, 2428] (bankM16_ok 179000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_71 : P1_7.Bank := bankS3_5 627000
abbrev soloRes_71 : ℕ := 190
private def req_solo_71 : Request := ⟨soloBank_71, soloRes_71, 3, 1, 385928, 24⟩
theorem av_solo_71 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_71.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_71.shape 179662 h soloRes_71 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_71 [2371, 2374, 2382, 2406, 2428] (bankS3_5_ok 627000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_72 : P1_7.Bank := bankS3_5 627000
abbrev soloRes_72 : ℕ := 210
private def req_solo_72 : Request := ⟨soloBank_72, soloRes_72, 3, 1, 385928, 25⟩
theorem av_solo_72 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_72.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_72.shape 179662 h soloRes_72 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_72 [2371, 2373, 2379, 2397, 2428] (bankS3_5_ok 627000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_73 : P1_7.Bank := bankS3_2 106000
abbrev soloRes_73 : ℕ := 25
private def req_solo_73 : Request := ⟨soloBank_73, soloRes_73, 3, 1, 385928, 24⟩
theorem av_solo_73 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_73.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_73.shape 179662 h soloRes_73 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_73 [2371, 2374, 2383, 2409, 2428] (bankS3_2_ok 106000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_74 : P1_7.Bank := bankS3_3 210000
abbrev soloRes_74 : ℕ := 60
private def req_solo_74 : Request := ⟨soloBank_74, soloRes_74, 3, 1, 385928, 24⟩
theorem av_solo_74 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_74.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_74.shape 179662 h soloRes_74 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_74 [2371, 2374, 2382, 2406, 2428] (bankS3_3_ok 210000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_75 : P1_7.Bank := bankS3_4 393000
abbrev soloRes_75 : ℕ := 120
private def req_solo_75 : Request := ⟨soloBank_75, soloRes_75, 3, 1, 385928, 24⟩
theorem av_solo_75 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_75.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_75.shape 179662 h soloRes_75 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_75 [2371, 2373, 2379, 2397, 2428] (bankS3_4_ok 393000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

def soloBank_76 : P1_7.Bank := bankS3_6 864000
abbrev soloRes_76 : ℕ := 280
private def req_solo_76 : Request := ⟨soloBank_76, soloRes_76, 3, 1, 385928, 24⟩
theorem av_solo_76 {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385928 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word soloBank_76.shape (_root_.Lower6960.HelperSource.cutoffCount soloBank_76.shape 179662 h soloRes_76 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_solo_76 [2371, 2374, 2382, 2406, 2428] (bankS3_6_ok 864000) rfl (by decide) (by decide) (by decide)
    (by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.B2351.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

end
end Koala6976.Band2351.RescueSrc
