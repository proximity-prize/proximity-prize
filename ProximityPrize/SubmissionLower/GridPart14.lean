import ProximityPrize.SubmissionLower.Arc037
set_option Elab.async true
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box11_12 : Contact.GridCertificate 132005 12 11 (Raw.primary.price 11) :=
  grid_sound (xs:=[
    ⟨1217,451,1039,12,2008800,60478101925⟩,
    ⟨1665,617,1431,16,2234026,217999951052⟩,
    ⟨1373,556,1204,14,2400196,122298922278⟩,
    ⟨1523,617,1341,15,2579879,189958943595⟩,
    ⟨1523,617,1356,15,2744333,195225707928⟩,
    ⟨1615,685,1454,16,2928073,277032587358⟩,
    ⟨1023,451,930,10,3139566,49140740680⟩,
    ⟨1137,501,1046,11,3389038,77706274885⟩,
    ⟨976,501,924,10,3703428,59611634762⟩,
    ⟨1420,761,1386,15,4103683,311698517822⟩]) (by decide +kernel)
end Aster71.Biv
end
