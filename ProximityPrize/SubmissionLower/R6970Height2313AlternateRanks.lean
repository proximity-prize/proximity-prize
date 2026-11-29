import ProximityPrize.SubmissionLower.Z6970PoleFormulaBound
import ProximityPrize.SubmissionLower.Z6969FastTri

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
