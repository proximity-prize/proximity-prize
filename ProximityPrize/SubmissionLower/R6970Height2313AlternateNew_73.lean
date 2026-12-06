import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.R6970Height2313PairBounds_73
import ProximityPrize.SubmissionLower.Z6969Pack0589_73

section ZMerged_R6970Height2313AlternateRanks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Research6969.AlternateBanks

private theorem bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ := by
  let shape : K1_14.Shape := ⟨m,b,j,u⟩
  have actual := P1_7_1_2.six_nodeRows shape jm mb
  change 6*P1_7_1.nodeRows shape = 262144*P1_7_1_2.sixPerNode (m-2*j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows shape = N; omega, pole, small⟩







private theorem pole_4000_891 :
    P1_7_1.groupedPoleMoment 4000 891 ≤ 7185760147881 :=
  _root_.PoleAffine6970.certified 4000 891 7185760147881 (by decide) (by decide +kernel)

private theorem pole_4018_894 :
    P1_7_1.groupedPoleMoment 4018 894 ≤ 7309497647653 :=
  _root_.PoleAffine6970.certified 4018 894 7309497647653 (by decide) (by decide +kernel)

private theorem pole_4024_896 :
    P1_7_1.groupedPoleMoment 4024 896 ≤ 7357477638067 :=
  _root_.PoleAffine6970.certified 4024 896 7357477638067 (by decide) (by decide +kernel)


private theorem pole_4042_899 :
    P1_7_1.groupedPoleMoment 4042 899 ≤ 7483419204340 :=
  _root_.PoleAffine6970.certified 4042 899 7483419204340 (by decide) (by decide +kernel)

private theorem pole_4044_897 :
    P1_7_1.groupedPoleMoment 4044 897 ≤ 7482385097044 :=
  _root_.PoleAffine6970.certified 4044 897 7482385097044 (by decide) (by decide +kernel)





private theorem pole_4096_897 :
    P1_7_1.groupedPoleMoment 4096 897 ≤ 7796619583454 :=
  _root_.PoleAffine6970.certified 4096 897 7796619583454 (by decide) (by decide +kernel)

private theorem pole_4119_900 :
    P1_7_1.groupedPoleMoment 4119 900 ≤ 7959103188672 :=
  _root_.PoleAffine6970.certified 4119 900 7959103188672 (by decide) (by decide +kernel)






private theorem pole_4183_900 :
    P1_7_1.groupedPoleMoment 4183 900 ≤ 8364002353312 :=
  _root_.PoleAffine6970.certified 4183 900 8364002353312 (by decide) (by decide +kernel)

private theorem pole_4184_899 :
    P1_7_1.groupedPoleMoment 4184 899 ≤ 8363177779690 :=
  _root_.PoleAffine6970.certified 4184 899 8363177779690 (by decide) (by decide +kernel)

private theorem pole_4184_900 :
    P1_7_1.groupedPoleMoment 4184 900 ≤ 8370437628682 :=
  _root_.PoleAffine6970.certified 4184 900 8370437628682 (by decide) (by decide +kernel)








theorem bank_2895_4018_894 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2895,4018,894,u⟩,742441122529280,7309497647653⟩ :=
  bank_checked 2895 4018 894 u 742441122529280 7309497647653
    (by decide) (by decide) (by decide) (by decide) pole_4018_894

theorem bank_2894_4018_894 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2894,4018,894,u⟩,741866775511040,7309497647653⟩ :=
  bank_checked 2894 4018 894 u 741866775511040 7309497647653
    (by decide) (by decide) (by decide) (by decide) pole_4018_894

theorem bank_2898_4024_896 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2898,4024,896,u⟩,745427748782080,7357477638067⟩ :=
  bank_checked 2898 4024 896 u 745427748782080 7357477638067
    (by decide) (by decide) (by decide) (by decide) pole_4024_896


theorem bank_2882_4000_891 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2882,4000,891,u⟩,733122598010880,7185760147881⟩ :=
  bank_checked 2882 4000 891 u 733122598010880 7185760147881
    (by decide) (by decide) (by decide) (by decide) pole_4000_891

theorem bank_2899_4024_896 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2899,4024,896,u⟩,746004084686848,7357477638067⟩ :=
  bank_checked 2899 4024 896 u 746004084686848 7357477638067
    (by decide) (by decide) (by decide) (by decide) pole_4024_896

theorem bank_2941_4096_897 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2941,4096,897,u⟩,771075984588800,7796619583454⟩ :=
  bank_checked 2941 4096 897 u 771075984588800 7796619583454
    (by decide) (by decide) (by decide) (by decide) pole_4096_897




theorem bank_2913_4044_897 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2913,4044,897,u⟩,754736031072256,7482385097044⟩ :=
  bank_checked 2913 4044 897 u 754736031072256 7482385097044
    (by decide) (by decide) (by decide) (by decide) pole_4044_897


theorem bank_2965_4119_900 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2965,4119,900,u⟩,787225901793280,7959103188672⟩ :=
  bank_checked 2965 4119 900 u 787225901793280 7959103188672
    (by decide) (by decide) (by decide) (by decide) pole_4119_900

theorem bank_3001_4184_899 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨3001,4184,899,u⟩,808082866176000,8363177779690⟩ :=
  bank_checked 3001 4184 899 u 808082866176000 8363177779690
    (by decide) (by decide) (by decide) (by decide) pole_4184_899

theorem bank_2912_4042_899 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2912,4042,899,u⟩,755431047168000,7483419204340⟩ :=
  bank_checked 2912 4042 899 u 755431047168000 7483419204340
    (by decide) (by decide) (by decide) (by decide) pole_4042_899








theorem bank_2999_4184_900 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2999,4184,900,u⟩,807563191910400,8370437628682⟩ :=
  bank_checked 2999 4184 900 u 807563191910400 8370437628682
    (by decide) (by decide) (by decide) (by decide) pole_4184_900

theorem bank_3003_4183_900 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨3003,4183,900,u⟩,809973764849664,8364002353312⟩ :=
  bank_checked 3003 4183 900 u 809973764849664 8364002353312
    (by decide) (by decide) (by decide) (by decide) pole_4183_900

end Research6970.Height2313.Research6969.AlternateBanks

end ZMerged_R6970Height2313AlternateRanks

section ZMerged_R6970Height2313AlternateNew
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2313.Research6969.AlternateBanks
open _root_.Research6969 _root_.Research6969.PhysicalWindow





























def src26001 : Request := ⟨⟨⟨2895,4018,894,33432⟩,742441122529280,7309497647653⟩,62,3,1,385787,37⟩

private theorem fit26001 : TerminalWitness.Fits src26001 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2895_4018_894 33432, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26001At0 : (Triangular src26001) 2372 2372 :=
  triangular_of_fast src26001 2372 2372 (by decide +kernel)
private theorem part26001At1 : (Triangular src26001) 2373 2373 :=
  triangular_of_fast src26001 2373 2373 (by decide +kernel)
private theorem part26001At2 : (Triangular src26001) 2374 2377 :=
  triangular_of_fast src26001 2374 2377 (by decide +kernel)
private theorem cover26001 : Cover (Triangular src26001) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26001At0, le_rfl, by decide, part26001At1, by decide, le_rfl, part26001At2, rfl⟩
def test26001 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26001, .triangle, fit26001, [2372, 2373, 2377], cover26001⟩

def src26002 : Request := ⟨⟨⟨2894,4018,894,48919⟩,741866775511040,7309497647653⟩,32,3,1,385787,25⟩

private theorem fit26002 : TerminalWitness.Fits src26002 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2894_4018_894 48919, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26002At0 : (Triangular src26002) 2372 2372 :=
  triangular_of_fast src26002 2372 2372 (by decide +kernel)
private theorem part26002At1 : (Triangular src26002) 2373 2373 :=
  triangular_of_fast src26002 2373 2373 (by decide +kernel)
private theorem part26002At2 : (Triangular src26002) 2374 2377 :=
  triangular_of_fast src26002 2374 2377 (by decide +kernel)
private theorem cover26002 : Cover (Triangular src26002) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26002At0, le_rfl, by decide, part26002At1, by decide, le_rfl, part26002At2, rfl⟩
def test26002 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26002, .triangle, fit26002, [2372, 2373, 2377], cover26002⟩

def src26004 : Request := ⟨⟨⟨2895,4018,894,33573⟩,742441122529280,7309497647653⟩,68,3,1,385787,39⟩

private theorem fit26004 : TerminalWitness.Fits src26004 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2895_4018_894 33573, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26004At0 : (Triangular src26004) 2372 2372 :=
  triangular_of_fast src26004 2372 2372 (by decide +kernel)
private theorem part26004At1 : (Triangular src26004) 2373 2373 :=
  triangular_of_fast src26004 2373 2373 (by decide +kernel)
private theorem part26004At2 : (Triangular src26004) 2374 2377 :=
  triangular_of_fast src26004 2374 2377 (by decide +kernel)
private theorem cover26004 : Cover (Triangular src26004) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26004At0, le_rfl, by decide, part26004At1, by decide, le_rfl, part26004At2, rfl⟩
def test26004 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26004, .triangle, fit26004, [2372, 2373, 2377], cover26004⟩













def src26026 : Request := ⟨⟨⟨2882,4000,891,33780⟩,733122598010880,7185760147881⟩,56,3,1,385787,35⟩

private theorem fit26026 : TerminalWitness.Fits src26026 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2882_4000_891 33780, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26026At0 : (Triangular src26026) 2372 2372 :=
  triangular_of_fast src26026 2372 2372 (by decide +kernel)
private theorem part26026At1 : (Triangular src26026) 2373 2373 :=
  triangular_of_fast src26026 2373 2373 (by decide +kernel)
private theorem part26026At2 : (Triangular src26026) 2374 2377 :=
  triangular_of_fast src26026 2374 2377 (by decide +kernel)
private theorem cover26026 : Cover (Triangular src26026) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26026At0, le_rfl, by decide, part26026At1, by decide, le_rfl, part26026At2, rfl⟩
def test26026 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26026, .triangle, fit26026, [2372, 2373, 2377], cover26026⟩

def src26027 : Request := ⟨⟨⟨2899,4024,896,33342⟩,746004084686848,7357477638067⟩,59,3,1,385787,36⟩

private theorem fit26027 : TerminalWitness.Fits src26027 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2899_4024_896 33342, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26027At0 : (Triangular src26027) 2372 2372 :=
  triangular_of_fast src26027 2372 2372 (by decide +kernel)
private theorem part26027At1 : (Triangular src26027) 2373 2373 :=
  triangular_of_fast src26027 2373 2373 (by decide +kernel)
private theorem part26027At2 : (Triangular src26027) 2374 2377 :=
  triangular_of_fast src26027 2374 2377 (by decide +kernel)
private theorem cover26027 : Cover (Triangular src26027) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26027At0, le_rfl, by decide, part26027At1, by decide, le_rfl, part26027At2, rfl⟩
def test26027 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26027, .triangle, fit26027, [2372, 2373, 2377], cover26027⟩

def src26028 : Request := ⟨⟨⟨2899,4024,896,33277⟩,746004084686848,7357477638067⟩,65,3,1,385787,38⟩

private theorem fit26028 : TerminalWitness.Fits src26028 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2899_4024_896 33277, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26028At0 : (Triangular src26028) 2372 2372 :=
  triangular_of_fast src26028 2372 2372 (by decide +kernel)
private theorem part26028At1 : (Triangular src26028) 2373 2373 :=
  triangular_of_fast src26028 2373 2373 (by decide +kernel)
private theorem part26028At2 : (Triangular src26028) 2374 2377 :=
  triangular_of_fast src26028 2374 2377 (by decide +kernel)
private theorem cover26028 : Cover (Triangular src26028) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26028At0, le_rfl, by decide, part26028At1, by decide, le_rfl, part26028At2, rfl⟩
def test26028 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26028, .triangle, fit26028, [2372, 2373, 2377], cover26028⟩

def src26031 : Request := ⟨⟨⟨2941,4096,897,63612⟩,771075984588800,7796619583454⟩,17,2,1,304030,24⟩

private theorem fit26031 : TerminalWitness.Fits src26031 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2941_4096_897 63612, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26031At0 : (Triangular src26031) 2372 2372 :=
  triangular_of_fast src26031 2372 2372 (by decide +kernel)
private theorem part26031At1 : (Triangular src26031) 2373 2373 :=
  triangular_of_fast src26031 2373 2373 (by decide +kernel)
private theorem part26031At2 : (Triangular src26031) 2374 2377 :=
  triangular_of_fast src26031 2374 2377 (by decide +kernel)
private theorem cover26031 : Cover (Triangular src26031) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26031At0, le_rfl, by decide, part26031At1, by decide, le_rfl, part26031At2, rfl⟩
def test26031 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26031, .triangle, fit26031, [2372, 2373, 2377], cover26031⟩

def src26063 : Request := ⟨⟨⟨2898,4024,896,46304⟩,745427748782080,7357477638067⟩,34,3,1,386081,26⟩

private theorem fit26063 : TerminalWitness.Fits src26063 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2898_4024_896 46304, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26063At0 : (Triangular src26063) 2372 2372 :=
  triangular_of_fast src26063 2372 2372 (by decide +kernel)
private theorem part26063At1 : (Triangular src26063) 2373 2373 :=
  triangular_of_fast src26063 2373 2373 (by decide +kernel)
private theorem part26063At2 : (Triangular src26063) 2374 2377 :=
  triangular_of_fast src26063 2374 2377 (by decide +kernel)
private theorem cover26063 : Cover (Triangular src26063) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26063At0, le_rfl, by decide, part26063At1, by decide, le_rfl, part26063At2, rfl⟩
def test26063 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26063, .triangle, fit26063, [2372, 2373, 2377], cover26063⟩

def src26064 : Request := ⟨⟨⟨2898,4024,896,38413⟩,745427748782080,7357477638067⟩,43,3,1,386081,30⟩

private theorem fit26064 : TerminalWitness.Fits src26064 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2898_4024_896 38413, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26064At0 : (Triangular src26064) 2372 2372 :=
  triangular_of_fast src26064 2372 2372 (by decide +kernel)
private theorem part26064At1 : (Triangular src26064) 2373 2373 :=
  triangular_of_fast src26064 2373 2373 (by decide +kernel)
private theorem part26064At2 : (Triangular src26064) 2374 2377 :=
  triangular_of_fast src26064 2374 2377 (by decide +kernel)
private theorem cover26064 : Cover (Triangular src26064) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26064At0, le_rfl, by decide, part26064At1, by decide, le_rfl, part26064At2, rfl⟩
def test26064 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26064, .triangle, fit26064, [2372, 2373, 2377], cover26064⟩





























def src26216 : Request := ⟨⟨⟨2913,4044,897,32470⟩,754736031072256,7482385097044⟩,70,3,1,386081,40⟩

private theorem fit26216 : TerminalWitness.Fits src26216 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2913_4044_897 32470, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26216At0 : (Triangular src26216) 2372 2372 :=
  triangular_of_fast src26216 2372 2372 (by decide +kernel)
private theorem part26216At1 : (Triangular src26216) 2373 2373 :=
  triangular_of_fast src26216 2373 2373 (by decide +kernel)
private theorem part26216At2 : (Triangular src26216) 2374 2377 :=
  triangular_of_fast src26216 2374 2377 (by decide +kernel)
private theorem cover26216 : Cover (Triangular src26216) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26216At0, le_rfl, by decide, part26216At1, by decide, le_rfl, part26216At2, rfl⟩
def test26216 : _root_.Research6970.Height2313.Research6969.MeasuredBound.Test := ⟨src26216, .triangle, fit26216, [2372, 2373, 2377], cover26216⟩




def src26219 : Request := ⟨⟨⟨2965,4119,900,521027⟩,787225901793280,7959103188672⟩,25,3,1,386081,10⟩

private theorem fit26219 : TerminalWitness.Fits src26219 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2965_4119_900 521027, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26219At0 : (Rectangle src26219 15809) 2372 2372 :=
  rectangle_of_fast src26219 15809 2372 2372 (by decide +kernel)
private theorem part26219At1 : (Rectangle src26219 15809) 2373 2373 :=
  rectangle_of_fast src26219 15809 2373 2373 (by decide +kernel)
private theorem part26219At2 : (Rectangle src26219 15809) 2374 2377 :=
  rectangle_of_fast src26219 15809 2374 2377 (by decide +kernel)
private theorem cover26219 : Cover (Rectangle src26219 15809) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26219At0, le_rfl, by decide, part26219At1, by decide, le_rfl, part26219At2, rfl⟩
def test26219 : _root_.Research6970.Height2313.Research6969.AxisTests.Test := ⟨src26219, 15809, fit26219, by decide, [2372, 2373, 2377], cover26219⟩

def src26221 : Request := ⟨⟨⟨3001,4184,899,530698⟩,808082866176000,8363177779690⟩,19,3,1,386081,0⟩

private theorem fit26221 : TerminalWitness.Fits src26221 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_3001_4184_899 530698, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26221At0 : (Rectangle src26221 53637) 2372 2372 :=
  rectangle_of_fast src26221 53637 2372 2372 (by decide +kernel)
private theorem part26221At1 : (Rectangle src26221 53637) 2373 2373 :=
  rectangle_of_fast src26221 53637 2373 2373 (by decide +kernel)
private theorem part26221At2 : (Rectangle src26221 53637) 2374 2377 :=
  rectangle_of_fast src26221 53637 2374 2377 (by decide +kernel)
private theorem cover26221 : Cover (Rectangle src26221 53637) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26221At0, le_rfl, by decide, part26221At1, by decide, le_rfl, part26221At2, rfl⟩
def test26221 : _root_.Research6970.Height2313.Research6969.AxisTests.Test := ⟨src26221, 53637, fit26221, by decide, [2372, 2373, 2377], cover26221⟩

def src26225 : Request := ⟨⟨⟨2912,4042,899,510590⟩,755431047168000,7483419204340⟩,26,3,1,386081,11⟩

private theorem fit26225 : TerminalWitness.Fits src26225 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2912_4042_899 510590, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26225At0 : (Rectangle src26225 10098) 2372 2372 :=
  rectangle_of_fast src26225 10098 2372 2372 (by decide +kernel)
private theorem part26225At1 : (Rectangle src26225 10098) 2373 2373 :=
  rectangle_of_fast src26225 10098 2373 2373 (by decide +kernel)
private theorem part26225At2 : (Rectangle src26225 10098) 2374 2377 :=
  rectangle_of_fast src26225 10098 2374 2377 (by decide +kernel)
private theorem cover26225 : Cover (Rectangle src26225 10098) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26225At0, le_rfl, by decide, part26225At1, by decide, le_rfl, part26225At2, rfl⟩
def test26225 : _root_.Research6970.Height2313.Research6969.AxisTests.Test := ⟨src26225, 10098, fit26225, by decide, [2372, 2373, 2377], cover26225⟩

































def src26257 : Request := ⟨⟨⟨2999,4184,900,525606⟩,807563191910400,8370437628682⟩,20,3,1,386081,2⟩

private theorem fit26257 : TerminalWitness.Fits src26257 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_2999_4184_900 525606, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26257At0 : (Rectangle src26257 47477) 2372 2372 :=
  rectangle_of_fast src26257 47477 2372 2372 (by decide +kernel)
private theorem part26257At1 : (Rectangle src26257 47477) 2373 2373 :=
  rectangle_of_fast src26257 47477 2373 2373 (by decide +kernel)
private theorem part26257At2 : (Rectangle src26257 47477) 2374 2377 :=
  rectangle_of_fast src26257 47477 2374 2377 (by decide +kernel)
private theorem cover26257 : Cover (Rectangle src26257 47477) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26257At0, le_rfl, by decide, part26257At1, by decide, le_rfl, part26257At2, rfl⟩
def test26257 : _root_.Research6970.Height2313.Research6969.AxisTests.Test := ⟨src26257, 47477, fit26257, by decide, [2372, 2373, 2377], cover26257⟩

def src26266 : Request := ⟨⟨⟨3003,4183,900,525819⟩,809973764849664,8364002353312⟩,20,3,1,386081,1⟩

private theorem fit26266 : TerminalWitness.Fits src26266 2372 2377 SpreadCatalogue.shape := by
  refine ⟨bank_3003_4183_900 525819, ?_, by decide, by decide, by decide, by decide, by decide, ?_⟩
  · unfold Research6966.TerminalBanks.inside
    decide
  · unfold Lower6960.HelperSource.WidthGuard
    decide


private theorem part26266At0 : (Rectangle src26266 51631) 2372 2372 :=
  rectangle_of_fast src26266 51631 2372 2372 (by decide +kernel)
private theorem part26266At1 : (Rectangle src26266 51631) 2373 2373 :=
  rectangle_of_fast src26266 51631 2373 2373 (by decide +kernel)
private theorem part26266At2 : (Rectangle src26266 51631) 2374 2377 :=
  rectangle_of_fast src26266 51631 2374 2377 (by decide +kernel)
private theorem cover26266 : Cover (Rectangle src26266 51631) 2377 2372 [2372, 2373, 2377] :=
  ⟨le_rfl, by decide, part26266At0, le_rfl, by decide, part26266At1, by decide, le_rfl, part26266At2, rfl⟩
def test26266 : _root_.Research6970.Height2313.Research6969.AxisTests.Test := ⟨src26266, 51631, fit26266, by decide, [2372, 2373, 2377], cover26266⟩

end Research6970.Height2313.Research6969.AlternateBanks

end ZMerged_R6970Height2313AlternateNew
