import ProximityPrize.SubmissionLower.PeakLane
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem peak850_52000_2350 : AxisSums850 52000 17068 2350 34292317470564150 36491551867827167760 54296351649866314014840 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem peak850_52000_3072 : AxisSums850 52000 17068 3072 41280721147058688 55354705391570623488 105514706719223767918080 :=
  peak850_52000_2350.append 722 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_3250 : AxisSums850 52000 17068 3250 42791094215151750 60128562782221753950 120607491948931889360550 :=
  part850_52000_3200.append 50 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_3339 : AxisSums850 52000 17068 3339 43516595123877960 62518943520433999944 128483798347884395886696 :=
  peak850_52000_3250.append 89 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_3439 : AxisSums850 52000 17068 3439 44308684302793110 65203528040142889104 137583173759187976370136 :=
  part850_52000_3431.append 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_3524 : AxisSums850 52000 17068 3524 44963083045203066 67482022705128649368 145516862181566723411124 :=
  part850_52000_3479.append 45 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_3610 : AxisSums850 52000 17068 3610 45607825967057190 69782019006774516426 153722053689243456858534 :=
  part850_52000_3582.append 28 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_3900 : AxisSums850 52000 17068 3900 47657006308378350 77473126867040742240 182603139271389451190160 :=
  part850_52000_3760.append 140 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_4376 : AxisSums850 52000 17068 4376 50625197227572228 89738176086665377128 233340276749435748984564 :=
  part850_52000_4062.append 314 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_6258 : AxisSums850 52000 17068 6258 58347893075124870 129901062672957865086 444411211893564847471974 :=
  part850_52000_5773.append 485 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem peak850_52000_7259 : AxisSums850 52000 17068 7259 60444634513440240 143979126070817009016 539106731614210108957344 :=
  part850_52000_6518.append 741 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Iris71.Geo.Radial.Quintic.Catalog
end
