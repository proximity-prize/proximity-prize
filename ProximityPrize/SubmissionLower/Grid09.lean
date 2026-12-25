import ProximityPrize.SubmissionLower.Arc037
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box12_5 : Contact.GridCertificate 132001 5 12 (Raw.primary.price 12) :=
  grid_sound (xs:=[
    ⟨1350,500,1097,13,1439903,86842871532⟩,
    ⟨1198,444,994,11,1834329,57308298178⟩,
    ⟨1350,500,1137,12,2135185,96839462923⟩,
    ⟨1271,471,1084,11,2395441,79124986355⟩,
    ⟨1311,531,1144,12,2656431,110001554677⟩,
    ⟨1235,500,1089,11,2914493,89633093078⟩,
    ⟨1406,675,1276,14,3032834,215242699684⟩]) (by decide +kernel)
end Aster71.Biv
end
