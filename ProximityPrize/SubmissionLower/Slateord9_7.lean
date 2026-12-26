-- Walk11
import ProximityPrize.SubmissionLower.HingeGross
set_option linter.all false
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv
def road12_11 : List Step := [
    ⟨4853,1835,4125,47,1982632,16955349365374⟩,
    ⟨4784,1835,4098,45,2212474,16898742872997⟩,
    ⟨4736,1835,4087,44,2356918,16912644472021⟩,
    ⟨4736,1835,4121,44,2488478,17260642927111⟩,
    ⟨4621,1835,4050,43,2608303,16668910018076⟩,
    ⟨4485,1835,3960,42,2717439,15906462431753⟩,
    ⟨4470,1835,3981,42,2861500,16113598040135⟩,
    ⟨4336,1835,3896,41,2992709,15420137662104⟩,
    ⟨4244,1835,3838,40,3112215,15012837666447⟩,
    ⟨4229,1835,3860,40,3269963,15222948339813⟩,
    ⟨4078,1835,3762,39,3413640,14435736062819⟩,
    ⟨3971,1835,3700,38,3603294,14014354677160⟩,
    ⟨3787,1835,3581,37,3776030,13068513424510⟩,
    ⟨3475,1835,3348,35,4004042,11331391214012⟩,
    ⟨3120,1835,3070,33,4102786,9349930277314⟩]
theorem road12_11_paid : walk 132038 11 12 1452594 road12_11=true := by decide +kernel
theorem pair_first6x6_6_5 : Contact.JointCertificate 132038 6 6 13440000000000000 5 6 8538000000000000 :=
  walked (x:=⟨4853,1835,4125,47,1982632,16955349365374⟩) (xs:=road12_11.tail) road12_11_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x7_6_4 : Contact.JointCertificate 132038 7 6 13440000000000000 4 6 7596000000000000 :=
  walked (x:=⟨4853,1835,4125,47,1982632,16955349365374⟩) (xs:=road12_11.tail) road12_11_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x8_6_3 : Contact.JointCertificate 132038 8 6 13440000000000000 3 6 7056000000000000 :=
  walked (x:=⟨4853,1835,4125,47,1982632,16955349365374⟩) (xs:=road12_11.tail) road12_11_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x9_6_2 : Contact.JointCertificate 132038 9 6 13440000000000000 2 6 6384000000000000 :=
  walked (x:=⟨4853,1835,4125,47,1982632,16955349365374⟩) (xs:=road12_11.tail) road12_11_paid (by decide +kernel) (by decide +kernel)
theorem pair_first7x4_5_7 : Contact.JointCertificate 132038 4 7 15680000000000000 7 5 5630000000000000 :=
  walked (x:=⟨4853,1835,4125,47,1982632,16955349365374⟩) (xs:=road12_11.tail) road12_11_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x8more_6_3 : Contact.JointCertificate 132038 8 6 141000000000000000 3 6 6180000000000000 :=
  walked (x:=⟨4853,1835,4125,47,1982632,16955349365374⟩) (xs:=road12_11.tail) road12_11_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x9more_6_2 : Contact.JointCertificate 132038 9 6 151000000000000000 2 6 5952000000000000 :=
  walked (x:=⟨4853,1835,4125,47,1982632,16955349365374⟩) (xs:=road12_11.tail) road12_11_paid (by decide +kernel) (by decide +kernel)
def road12_12 : List Step := [
    ⟨4538,1762,3884,44,2123952,13826244379009⟩,
    ⟨4605,1762,3977,43,2357811,14768055338125⟩,
    ⟨4472,1762,3901,42,2504781,14189825505259⟩,
    ⟨4363,1762,3836,41,2638641,13730442567651⟩,
    ⟨4395,1762,3889,41,2760560,14204646135941⟩,
    ⟨4279,1762,3812,40,2871604,13647283078841⟩,
    ⟨4159,1762,3729,39,2972743,13056309616466⟩,
    ⟨4209,1762,3793,39,3106247,13618931574580⟩,
    ⟨3975,1762,3629,38,3227842,12333914429881⟩,
    ⟨4103,1762,3755,38,3388348,13428656823810⟩,
    ⟨3964,1762,3664,37,3534536,12785126963154⟩,
    ⟨3838,1762,3586,36,3727505,12272617977187⟩,
    ⟨3684,1762,3497,35,3982223,11677773527510⟩,
    ⟨3279,1762,3206,33,4281168,9645932309178⟩]
theorem road12_12_paid : walk 132038 12 12 1584648 road12_12=true := by decide +kernel
theorem pair_first6x6_6_6 : Contact.JointCertificate 132038 6 6 13440000000000000 6 6 8538000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x7_6_5 : Contact.JointCertificate 132038 7 6 13440000000000000 5 6 7596000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x8_6_4 : Contact.JointCertificate 132038 8 6 13440000000000000 4 6 7056000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x9_6_3 : Contact.JointCertificate 132038 9 6 13440000000000000 3 6 6384000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x10_6_2 : Contact.JointCertificate 132038 10 6 13440000000000000 2 6 6180000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first7x4_5_8 : Contact.JointCertificate 132038 4 7 15680000000000000 8 5 5630000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first7x5_5_7 : Contact.JointCertificate 132038 5 7 15680000000000000 7 5 5450000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x8more_6_4 : Contact.JointCertificate 132038 8 6 141000000000000000 4 6 6180000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x9more_6_3 : Contact.JointCertificate 132038 9 6 151000000000000000 3 6 5952000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x10more_6_2 : Contact.JointCertificate 132038 10 6 154000000000000000 2 6 5718000000000000 :=
  walked (x:=⟨4538,1762,3884,44,2123952,13826244379009⟩) (xs:=road12_12.tail) road12_12_paid (by decide +kernel) (by decide +kernel)
def road12_13 : List Step := [
    ⟨4649,1758,4012,44,2265272,14922383790385⟩,
    ⟨4530,1758,3926,42,2429407,14357331275602⟩,
    ⟨4412,1758,3858,41,2578901,13868862251426⟩,
    ⟨4396,1758,3879,41,2715061,14054600250265⟩,
    ⟨4306,1758,3824,40,2839075,13696064206017⟩,
    ⟨4309,1758,3853,40,2952027,13953060464524⟩,
    ⟨4203,1758,3780,39,3054904,13445333616375⟩,
    ⟨4278,1758,3863,39,3190701,14188411813117⟩,
    ⟨4130,1758,3762,38,3314385,13434559117727⟩,
    ⟨4106,1758,3777,38,3477648,13562889960776⟩,
    ⟨3813,1758,3551,36,3626348,11924585052689⟩,
    ⟨3830,1758,3600,36,3822632,12334061581092⟩,
    ⟨3357,1758,3228,33,4081727,9792581623826⟩,
    ⟨2996,1758,2971,31,4423733,8173891752648⟩,
    ⟨2771,1758,2057,0,4459550,7161400646774⟩]
theorem road12_13_paid : walk 132038 13 12 1716702 road12_13=true := by decide +kernel
theorem pair_first6x7_6_6 : Contact.JointCertificate 132038 7 6 13440000000000000 6 6 7596000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x8_6_5 : Contact.JointCertificate 132038 8 6 13440000000000000 5 6 7056000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x9_6_4 : Contact.JointCertificate 132038 9 6 13440000000000000 4 6 6384000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x10_6_3 : Contact.JointCertificate 132038 10 6 13440000000000000 3 6 6180000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
theorem pair_first6x11_6_2 : Contact.JointCertificate 132038 11 6 13440000000000000 2 6 5706000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
theorem pair_first7x3_5_10 : Contact.JointCertificate 132038 3 7 15680000000000000 10 5 7745000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
theorem pair_first7x4_5_9 : Contact.JointCertificate 132038 4 7 15680000000000000 9 5 5630000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
theorem pair_first7x5_5_8 : Contact.JointCertificate 132038 5 7 15680000000000000 8 5 5450000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
theorem pair_first7x6_5_7 : Contact.JointCertificate 132038 6 7 15680000000000000 7 5 5450000000000000 :=
  walked (x:=⟨4649,1758,4012,44,2265272,14922383790385⟩) (xs:=road12_13.tail) road12_13_paid (by decide +kernel) (by decide +kernel)
end Aster71.Biv
end
